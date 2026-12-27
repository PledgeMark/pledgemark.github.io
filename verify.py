#!/usr/bin/env python3
"""Pledgemark verifier. One file, Python 3.9+, standard library only. It trusts nothing in the export.

    python verifier.py export.json                 # full check, reads the anchors from the chain
    python verifier.py export.json --offline       # hashes, signatures and Merkle proofs only
    python verifier.py export.json --rpc URL       # use your own Solana RPC
    python verifier.py export.json --json          # machine-readable result
    python verifier.py log/*.json                  # several files are checked as one record

For every item it recomputes, from the record itself:
  commit   the SHA-256 of the canonical record; that the memo text carries that hash; that the
           transaction exists on-chain, succeeded, was signed by the stated address and carries
           exactly that memo. It reports the block time: the rule existed no later than that.
  record   the SHA-256 of the canonical log record; the operator's ed25519 signature; the hash
           chain to the previous record when both are present; the Merkle proof up to its batch root.
  anchor   that the memo text carries the root; the root itself when the export holds the whole
           batch; and the on-chain transaction, as for a commit.
  operator that the operator key signed its acceptance of each anchor address, and that the anchor
           address posted a memo naming that key (when the export carries an operator section).
  withheld an item the operator publishes as a hash only (no text). It checks what can be checked
           without the text: that the memo on-chain carries that hash (a commit), or that the
           operator signed that hash and it sits under an anchored root (a log record). It reports
           such an item as COMMITTED, TEXT WITHHELD. It never calls it verified: nobody can read it.

Exit status: 0 = everything checked passed, 1 = at least one failure, 2 = could not run.

    python verifier.py export.json --chain-scan    # the other way round: every note the anchor address posted
                                                   # to the chain, against what the export lists
With --chain-scan the exit status is 0 = everything on the chain is listed, 1 = something is on the chain but
not on the site (or disagrees with it), 2 = could not run, 3 = cannot tell (something could not be read).
The format is specified in docs/CANONICAL.md. This file shares no code with the rest of Pledgemark.
"""

import argparse
import hashlib
import json
import re
import sys
import time
import urllib.request

MEMO_PROGRAM = "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr"
DEFAULT_RPC = {
    "solana:devnet": "https://api.devnet.solana.com",
    "solana:testnet": "https://api.testnet.solana.com",
    "solana:mainnet": "https://api.mainnet-beta.solana.com",
}
SAFE_INT = 2**53 - 1

# ---------------------------------------------------------------- canonical JSON


def canonical(o):
    """RFC 8785 JSON, with no non-integer numbers allowed (they travel as strings)."""
    if o is None:
        return "null"
    if o is True:
        return "true"
    if o is False:
        return "false"
    if isinstance(o, int):
        if abs(o) > SAFE_INT:
            raise ValueError("integer outside the safe range")
        return str(o)
    if isinstance(o, str):
        return json.dumps(o, ensure_ascii=False)
    if isinstance(o, list):
        return "[" + ",".join(canonical(x) for x in o) + "]"
    if isinstance(o, dict):
        keys = sorted(o, key=lambda k: k.encode("utf-16-be"))
        return "{" + ",".join(json.dumps(k, ensure_ascii=False) + ":" + canonical(o[k]) for k in keys) + "}"
    raise ValueError("a %s is not allowed in a canonical record" % type(o).__name__)


def record_hash(record):
    return hashlib.sha256(canonical(record).encode("utf-8")).hexdigest()


# ---------------------------------------------------------------- Merkle (RFC 6962 / 9162)


def _h(b):
    return hashlib.sha256(b).digest()


def merkle_root(leaves):
    if not leaves:
        return _h(b"")
    level = [_h(b"\x00" + x) for x in leaves]

    def sub(hs):
        if len(hs) == 1:
            return hs[0]
        k = 1
        while k * 2 < len(hs):
            k *= 2
        return _h(b"\x01" + sub(hs[:k]) + sub(hs[k:]))

    return sub(level)


def merkle_verify(leaf, index, size, path, root):
    if not 0 <= index < size:
        return False
    fn, sn, r = index, size - 1, _h(b"\x00" + leaf)
    for p in path:
        if sn == 0:
            return False
        if fn & 1 or fn == sn:
            r = _h(b"\x01" + p + r)
            if not fn & 1:
                while fn and not fn & 1:
                    fn >>= 1
                    sn >>= 1
        else:
            r = _h(b"\x01" + r + p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == root


# ---------------------------------------------------------------- ed25519 (RFC 8032), verify only

_P = 2**255 - 19
_L = 2**252 + 27742317777372353535851937790883648493
_D = -121665 * pow(121666, _P - 2, _P) % _P
_SQRT_M1 = pow(2, (_P - 1) // 4, _P)


def _recover_x(y, sign):
    if y >= _P:
        return None
    x2 = (y * y - 1) * pow(_D * y * y + 1, _P - 2, _P) % _P
    if x2 == 0:
        return None if sign else 0
    x = pow(x2, (_P + 3) // 8, _P)
    if (x * x - x2) % _P != 0:
        x = x * _SQRT_M1 % _P
    if (x * x - x2) % _P != 0:
        return None
    if (x & 1) != sign:
        x = _P - x
    return x


_GY = 4 * pow(5, _P - 2, _P) % _P
_GX = _recover_x(_GY, 0)
_G = (_GX, _GY, 1, _GX * _GY % _P)


def _add(a, b):
    A = (a[1] - a[0]) * (b[1] - b[0]) % _P
    B = (a[1] + a[0]) * (b[1] + b[0]) % _P
    C = 2 * a[3] * b[3] * _D % _P
    D = 2 * a[2] * b[2] % _P
    E, F, G, H = B - A, D - C, D + C, B + A
    return (E * F % _P, G * H % _P, F * G % _P, E * H % _P)


def _mul2(s, h, a_pt):
    """s*G + h*a_pt in one pass (Shamir's trick): one doubling per bit instead of two."""
    both = _add(_G, a_pt)
    q = (0, 1, 1, 0)
    for i in range(max(s.bit_length(), h.bit_length()) - 1, -1, -1):
        q = _add(q, q)
        bs, bh = (s >> i) & 1, (h >> i) & 1
        if bs and bh:
            q = _add(q, both)
        elif bs:
            q = _add(q, _G)
        elif bh:
            q = _add(q, a_pt)
    return q


def _decompress(s):
    if len(s) != 32:
        return None
    y = int.from_bytes(s, "little")
    sign = y >> 255
    y &= (1 << 255) - 1
    x = _recover_x(y, sign)
    return None if x is None else (x, y, 1, x * y % _P)


def ed25519_verify(public, message, signature):
    if len(public) != 32 or len(signature) != 64:
        return False
    A = _decompress(public)
    R = _decompress(signature[:32])
    if A is None or R is None:
        return False
    s = int.from_bytes(signature[32:], "little")
    if s >= _L:
        return False
    h = int.from_bytes(hashlib.sha512(signature[:32] + public + message).digest(), "little") % _L
    # s*G == R + h*A  <=>  s*G + h*(-A) == R
    neg_a = (_P - A[0], A[1], 1, (_P - A[0]) * A[1] % _P)
    left = _mul2(s, h, neg_a)
    return (left[0] * R[2] - R[0] * left[2]) % _P == 0 and (left[1] * R[2] - R[1] * left[2]) % _P == 0


def _library_verify():
    """A compiled ed25519 check, if the `cryptography` package happens to be installed. Optional: the
    pure-Python one above gives the same answers, only slower (it matters from ~10,000 records up)."""
    try:
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
    except Exception:
        return None

    def check(public, message, signature):
        try:
            Ed25519PublicKey.from_public_bytes(public).verify(signature, message)
            return True
        except Exception:
            return False

    return check


_B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58decode(s):
    n = 0
    for ch in s:
        n = n * 58 + _B58.index(ch)
    body = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\x00" * (len(s) - len(s.lstrip("1"))) + body


# ---------------------------------------------------------------- reading the chain


def solana_fetch(rpc_url, tx, tries=7):
    """Returns {"memos": [...], "signers": [...], "block_time": int|None, "ok": bool} or None."""
    body = json.dumps(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "getTransaction",
            "params": [tx, {"encoding": "jsonParsed", "commitment": "confirmed", "maxSupportedTransactionVersion": 0}],
        }
    ).encode()
    last = None
    for i in range(tries):
        try:
            req = urllib.request.Request(
                rpc_url, data=body, headers={"Content-Type": "application/json", "User-Agent": "pledgemark-verifier/1"}
            )
            with urllib.request.urlopen(req, timeout=30) as resp:
                out = json.loads(resp.read())
            if "error" in out:
                raise RuntimeError(str(out["error"].get("message", out["error"])))
            res = out.get("result")
            if res is None:
                return None
            msg = res["transaction"]["message"]
            return {
                "memos": [
                    ix["parsed"]
                    for ix in msg.get("instructions", [])
                    if ix.get("programId") == MEMO_PROGRAM and isinstance(ix.get("parsed"), str)
                ],
                "signers": [k["pubkey"] for k in msg.get("accountKeys", []) if k.get("signer")],
                "block_time": res.get("blockTime"),
                "ok": (res.get("meta") or {}).get("err") is None,
            }
        except Exception as e:  # rate limits and network errors: wait longer each time (1 s ... 32 s)
            last = e
            if i + 1 < tries:
                time.sleep(min(2**i, 32))
    raise RuntimeError("RPC failed: %s" % last)


def make_fetcher(rpc_override=None):
    def fetch(chain, tx):
        if chain.startswith("dryrun:"):
            raise LookupError("a dry run was never posted to any chain")
        if not chain.startswith("solana:"):
            raise LookupError("this verifier cannot read chain %r yet" % chain)
        url = rpc_override or DEFAULT_RPC.get(chain)
        if not url:
            raise LookupError("no RPC known for %r: pass --rpc" % chain)
        return solana_fetch(url, tx)

    return fetch


# ---------------------------------------------------------------- the checks

PASS, FAIL, SKIP = "PASS", "FAIL", "SKIP"
WITHHELD = "WITHHELD"  # the item's hash is published, its text is not: committed, never "verified"
WITHHELD_TEXT = "COMMITTED, TEXT WITHHELD"


class Report:
    def __init__(self):
        self.items = []  # {"item", "check", "status", "detail"}
        self.published = 0  # commits and log records whose text is in the export

    def add(self, item, check, ok, detail=""):
        status = SKIP if ok is None else (PASS if ok else FAIL)
        self.items.append({"item": item, "check": check, "status": status, "detail": detail})
        return ok

    def withhold(self, item, check, detail):
        self.items.append({"item": item, "check": check, "status": WITHHELD, "detail": detail})

    def count(self, status):
        return sum(1 for i in self.items if i["status"] == status)

    @property
    def ok(self):
        return self.count(FAIL) == 0 and self.count(PASS) > 0

    def item_status(self, item):
        """FAIL if any check on the item failed; SKIP if one was skipped; WITHHELD if its text is not
        published (and everything that could be checked without it passed); else PASS."""
        mine = [i["status"] for i in self.items if i["item"] == item]
        if FAIL in mine or not mine:
            return FAIL
        if SKIP in mine:
            return SKIP
        return WITHHELD if WITHHELD in mine else PASS

    @property
    def verdict(self):
        """One line for the whole export. A record of nothing but withheld items is not "verified"."""
        if not self.ok:
            return "NOT VERIFIED"
        return WITHHELD_TEXT if self.count(WITHHELD) and not self.published else "VERIFIED"

    def as_dict(self):
        return {
            "ok": self.ok,
            "verdict": self.verdict,
            "passed": self.count(PASS),
            "failed": self.count(FAIL),
            "skipped": self.count(SKIP),
            "withheld": self.count(WITHHELD),
            "items": self.items,
        }


def _utc(t):
    return time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime(t)) if t else "unknown time"


def _check_receipts(rep, item, memo, receipts, fetch):
    """The text must be on at least one chain; every receipt this verifier can read must hold."""
    if fetch is None:
        rep.add(item, "on-chain", None, "offline: not checked")
        return
    if not receipts:
        rep.add(item, "on-chain", False, "no transaction: this was never posted")
        return
    for r in receipts:
        label = "on-chain %s" % r.get("chain")
        try:
            got = fetch(r["chain"], r["tx"])
        except LookupError as e:
            rep.add(item, label, None, str(e))
            continue
        except Exception as e:
            rep.add(item, label, False, "could not read the chain: %s" % e)
            continue
        if got is None:
            rep.add(item, label, False, "transaction %s not found" % r["tx"])
        elif not got["ok"]:
            rep.add(item, label, False, "transaction %s failed on-chain" % r["tx"])
        elif memo not in got["memos"]:
            rep.add(item, label, False, "transaction %s does not carry this memo" % r["tx"])
        elif r.get("address") not in got["signers"]:
            rep.add(item, label, False, "transaction %s was not signed by %s" % (r["tx"], r.get("address")))
        else:
            rep.add(item, label, True, "%s at %s" % (r["tx"], _utc(got["block_time"])))


def _is_hash(h):
    return isinstance(h, str) and len(h) == 64 and all(ch in "0123456789abcdef" for ch in h)


def _seq(r):
    """A log record's place in the log. A withheld record states it beside its hash."""
    return r.get("seq") if r.get("withheld") else (r.get("record") or {}).get("seq")


def _rec_item(r):
    if r.get("withheld"):
        return "withheld record (seq %s)" % r.get("seq")
    rec = r.get("record") or {}
    return "%s:%s rev %s (seq %s)" % (rec.get("kind"), rec.get("source_id"), rec.get("rev"), rec.get("seq"))


def _leaf(r):
    """The hash a record enters its batch's Merkle tree with. For a withheld record that is the
    published hash: the tree then proves it is the one that was anchored."""
    if r.get("withheld"):
        if not _is_hash(r.get("hash")):
            raise ValueError("a withheld record without a hash")
        return r["hash"]
    return record_hash(r["record"])


def verify_export(export, fetch=None, sig_verify=None):
    """Check every item of an export. `fetch(chain, tx)` reads a transaction; None = offline.
    `sig_verify(public, message, signature)` replaces the built-in pure-Python ed25519 check."""
    sig_verify = sig_verify or ed25519_verify
    rep = Report()
    if export.get("sworn_export") != 1:
        rep.add("export", "format", False, "not a version 1 Pledgemark export")
        return rep

    # ---- operator identity: the signing key and the anchor address vouch for each other
    op = export.get("operator")
    if op:
        for a in op.get("anchors", []):
            item = "operator:%s" % a.get("address")
            rep.add(item, "key", op.get("pubkey") == export.get("operator_pubkey"), "the key that signs the log")
            want = "sworn:1:operator:%s:%s" % (op.get("pubkey"), a.get("sig"))
            try:
                msg = ("sworn:1:operator:%s:%s" % (op.get("pubkey"), a.get("address"))).encode()
                sig_ok = sig_verify(b58decode(op.get("pubkey") or ""), msg, bytes.fromhex(a.get("sig") or ""))
            except Exception:
                sig_ok = False
            rep.add(item, "signature", sig_ok and a.get("memo") == want, "the operator key accepts this address")
            mine = [r for r in a.get("receipts", []) if r.get("address") == a.get("address")]
            _check_receipts(rep, item, want, mine, fetch)

    # ---- commits
    for c in export.get("commits", []):
        item = "commit:%s" % c.get("experiment_id")
        if c.get("withheld"):
            # No text to hash. What can be checked: the memo names this id and this hash, and that
            # memo is on-chain from the stated address. The text can be shown later and must then hash to it.
            h = c.get("hash")
            want = "sworn:1:commit:%s:%s:%s" % (c.get("kind"), c.get("experiment_id"), h)
            rep.add(item, "memo", _is_hash(h) and c.get("memo") == want, "memo names this id and hash")
            _check_receipts(rep, item, want, c.get("receipts", []), fetch)
            rep.withhold(item, "text", "%s: the hash is committed, the text it covers is not published" % WITHHELD_TEXT)
            continue
        rep.published += 1
        try:
            h = record_hash(c["record"])
        except Exception as e:
            rep.add(item, "hash", False, "record is not canonical: %s" % e)
            continue
        rep.add(item, "hash", h == c.get("hash"), "sha256 %s" % h)
        rec_id = c["record"].get("experiment", {}).get("id")
        want = "sworn:1:commit:%s:%s:%s" % (c.get("kind"), rec_id, h)
        rep.add(item, "memo", c.get("memo") == want and rec_id == c.get("experiment_id"), "memo names this id and hash")
        _check_receipts(rep, item, want, c.get("receipts", []), fetch)

    # ---- anchors
    anchors = {}
    recs = export.get("records", [])
    by_batch = {}
    for r in recs:
        if r.get("anchor"):
            by_batch.setdefault(r["anchor"]["batch"], []).append(r)
    for a in export.get("anchors", []):
        item = "anchor:%s" % a.get("batch")
        anchors[a.get("batch")] = a
        want = "sworn:1:anchor:%s:%s-%s:%s" % (a.get("batch"), a.get("first_seq"), a.get("last_seq"), a.get("root"))
        size_ok = a.get("size") == a.get("last_seq", 0) - a.get("first_seq", 0) + 1
        rep.add(item, "memo", a.get("memo") == want and size_ok, "memo names this batch, range and root")
        members = by_batch.get(a.get("batch"), [])
        if len(members) == a.get("size"):
            try:
                leaves = [bytes.fromhex(_leaf(m)) for m in sorted(members, key=lambda m: m["anchor"]["index"])]
                root = merkle_root(leaves).hex()
                rep.add(item, "root", root == a.get("root"), "recomputed from all %d records" % len(leaves))
            except Exception as e:
                rep.add(item, "root", False, "could not recompute: %s" % e)
        _check_receipts(rep, item, want, a.get("receipts", []), fetch)
    ordered = sorted(anchors.values(), key=lambda a: a.get("batch", 0))
    for prev, cur in zip(ordered, ordered[1:]):
        if cur.get("batch") == prev.get("batch") + 1:
            rep.add(
                "anchor:%s" % cur.get("batch"),
                "continuity",
                cur.get("first_seq") == prev.get("last_seq") + 1,
                "starts where batch %s ended" % prev.get("batch"),
            )

    # ---- log records
    try:
        pub = b58decode(export.get("operator_pubkey") or "")
    except Exception:
        pub = b""
    hashes = {}
    for r in recs:
        item, seq = _rec_item(r), _seq(r)
        if r.get("withheld"):
            # No body to hash. The operator's signature is over the hash, and the Merkle proof starts
            # from it, so both are still checked; so is the next record's link back to this hash.
            h = r.get("hash")
            if not rep.add(item, "hash", _is_hash(h), "published hash %s" % h):
                continue
            rep.withhold(
                item, "body", "%s: signed and anchored by its hash, the record is not published" % WITHHELD_TEXT
            )
        else:
            rep.published += 1
            try:
                h = record_hash(r.get("record", {}))
            except Exception as e:
                rep.add(item, "hash", False, "record is not canonical: %s" % e)
                continue
            rep.add(item, "hash", h == r.get("hash"), "sha256 %s" % h)
        hashes[seq] = h
        try:
            sig_ok = sig_verify(pub, ("sworn:1:log:%s" % h).encode(), bytes.fromhex(r.get("sig") or ""))
        except Exception:
            sig_ok = False
        rep.add(item, "signature", sig_ok, "operator %s" % export.get("operator_pubkey"))
        a = r.get("anchor")
        if not a:
            rep.add(item, "anchored", None, "pending: logged and signed, not yet in an anchored batch")
            continue
        batch = anchors.get(a.get("batch"))
        if not batch:
            rep.add(item, "anchored", False, "batch %s is missing from the export" % a.get("batch"))
            continue
        try:
            in_range = batch["first_seq"] + a["index"] == seq
            proof_ok = in_range and merkle_verify(
                bytes.fromhex(h),
                a["index"],
                batch["size"],
                [bytes.fromhex(p) for p in a["proof"]],
                bytes.fromhex(batch["root"]),
            )
        except Exception:
            proof_ok = False
        rep.add(item, "anchored", proof_ok, "Merkle proof to batch %s root" % a.get("batch"))
    for r in recs:
        if r.get("withheld"):
            continue  # its own `prev` is in the body that is not published
        rec = r.get("record", {})
        seq = rec.get("seq")
        if isinstance(seq, int) and seq - 1 in hashes and seq in hashes:
            rep.add(_rec_item(r), "chain", rec.get("prev") == hashes[seq - 1], "links to the record before it")
    # ---- a full export must hold the whole log: nothing dropped from the middle or the front
    if (export.get("scope") or {}).get("type") == "all" and recs:
        seqs = sorted(_seq(r) or 0 for r in recs)
        rep.add("log", "complete", seqs == list(range(1, len(seqs) + 1)), "entries 1 to %d, none missing" % len(seqs))
        for a in ordered:
            n = len(by_batch.get(a.get("batch"), []))
            if n != a.get("size"):
                rep.add(
                    "anchor:%s" % a.get("batch"), "complete", False, "%d of %s records present" % (n, a.get("size"))
                )
    if not (export.get("commits") or recs or export.get("anchors")):
        rep.add("export", "content", False, "the export holds nothing to verify")
    return rep


def merge_exports(parts):
    """Several export files as one: the union of their commits, records and anchors. Segments of the
    full log (scope "segment") join back into scope "all", so the completeness check applies."""
    if len(parts) == 1:
        return parts[0]
    out = dict(parts[0])
    commits, records, anchors = {}, {}, {}
    for p in parts:
        if p.get("sworn_export") != 1 or p.get("operator_pubkey") != out.get("operator_pubkey"):
            out["sworn_export"] = None  # mixed or foreign files: fail the format check
        for c in p.get("commits", []):
            commits.setdefault(json.dumps(c, sort_keys=True), c)
        for r in p.get("records", []):
            records.setdefault(json.dumps(r, sort_keys=True), r)
        for a in p.get("anchors", []):
            anchors.setdefault(json.dumps(a, sort_keys=True), a)
    out["commits"] = list(commits.values())
    out["records"] = sorted(records.values(), key=lambda r: _seq(r) or 0)
    out["anchors"] = sorted(anchors.values(), key=lambda a: a.get("batch") or 0)
    kinds = set((p.get("scope") or {}).get("type") for p in parts)
    out["scope"] = {"type": "all" if kinds <= {"segment", "all"} else "merged", "id": None}
    return out


# ---------------------------------------------------------------- everything the anchor address posted
#
# `verify_export` looks up only what the site lists, so a registration or batch that was posted to the chain
# and then left off the site is never looked at. `chain_scan` reads the other way round: every memo the
# anchor address posted, compared with the export. It sends nothing and signs nothing.
#
# Rules this part keeps:
#   * What is checked (the address, where its history starts) comes from the checker or the command line,
#     never from the export under review. The export may only add reasons to say "cannot tell".
#   * Anything that cannot be read (a listing page, a transaction, a memo, the export) gives CANNOT TELL.
#     It is never a fault and never "fine"; what was read before the problem is kept and used.
#   * A scan counts as complete only when it reached the start of the history AND that start is confirmed:
#     the first transaction of the address is among those read (or a saved history says it spans it).

DEFAULT_ANCHOR_ADDRESS = "3Ke4FcTYe5bSHgFHa6k6hypTwmp4EM41NBnV3c8z9kCE"  # Pledgemark's mainnet anchor address
# Where the history of an address starts, pinned here so a node that hides or has pruned older history cannot
# pass as complete: (signature of its first transaction, that transaction's block time).
PINNED_START = {
    DEFAULT_ANCHOR_ADDRESS: (
        "3UzDvH719pdLZv584PMa9Nw262e7j5TuYXHo3o4NzF6bw28Nw62NtbxH7vbsHhPaCTPALFakkqxjdyTWyWwY1cvb",
        1796920937,
    ),
}
MEMO_PROGRAM_V1 = "Memo1UhkJRfHyvLMcVucJwxXeuD728EqVDDwQDxFMNo"
SIGNATURE_PAGE = 1000  # the most getSignaturesForAddress returns in one answer
MAX_PAGES = 5000  # a runaway guard: five million signatures
# The site is rebuilt and pushed at most once an hour, and right after each anchor; with the five-minute tick
# and GitHub Pages' own delay a post can be unlisted for about 65 minutes without anything being wrong.
# 4500 s (75 minutes) covers that. A shorter value (the test format's 3600 s) can false-alarm.
GRACE_COMMIT = 4500
GRACE_BATCH = 4500
COMPLETE_SCOPES = ("all", "index")  # export scopes that list every registration and every batch

LISTED = "LISTED"
NOT_ON_SITE = "ON CHAIN BUT NOT ON SITE"
CONFLICT = "CONFLICT"
CANNOT_TELL = "CANNOT TELL"
SEEN_PARTIAL = "SEEN, SCAN INCOMPLETE"  # on both, but the scan was not whole, so not "LISTED"
RECENT = "RECENT"  # on the chain, not yet on the site, and inside the grace period: not a fault

BLIND_SPOT = (
    "What this cannot see: a registration that was accepted, given no receipt, and never written to the "
    "chain. Nobody outside can see that, and a clean result here does not say it did not happen."
)

_COMMIT_RE = re.compile(r"sworn:1:commit:(reg|backfill):(.+):([0-9a-f]{64})", re.DOTALL)
_ANCHOR_RE = re.compile(r"sworn:1:anchor:([0-9]{1,15}):([0-9]{1,15})-([0-9]{1,15}):([0-9a-f]{64})")


class ChainReadError(Exception):
    """The chain could not be read (RPC error, rate limit, pruned history, missing file)."""


def _rpc(rpc_url, method, params, tries=7):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    last = None
    for i in range(tries):
        try:
            req = urllib.request.Request(
                rpc_url, data=body, headers={"Content-Type": "application/json", "User-Agent": "pledgemark-verifier/1"}
            )
            with urllib.request.urlopen(req, timeout=30) as resp:
                out = json.loads(resp.read())
            if not isinstance(out, dict) or out.get("jsonrpc") != "2.0" or out.get("id") != 1:
                raise RuntimeError("the answer is not a JSON-RPC 2.0 reply to this request")
            if "error" in out:
                err = out["error"]
                if not (isinstance(err, dict) and _is_int(err.get("code")) and isinstance(err.get("message"), str)):
                    raise RuntimeError("the node sent a malformed error: %.80r" % (err,))
                raise RuntimeError(err["message"])
            if "result" not in out:
                raise RuntimeError("the answer has neither a result nor an error")
            return out["result"]
        except Exception as e:  # rate limits and network errors: wait longer each time (1 s ... 32 s)
            last = e
            if i + 1 < tries:
                time.sleep(min(2**i, 32))
    raise ChainReadError("RPC failed: %s" % last)


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def parse_transaction(res, signature=None):
    """A getTransaction (jsonParsed) answer -> {"memos", "signers", "block_time", "ok", "unreadable": [why]}.

    Memos are read from the top-level instructions AND from the inner (CPI) instructions. Anything that
    stops the transaction being read in full (no metadata, no inner-instruction list, a memo instruction the
    node did not decode, ANY field of an unexpected type) is listed in `unreadable`, and then nothing from
    the transaction is trusted: the caller says "cannot tell" for it instead of counting it as fine."""
    out = {"memos": [], "signers": [], "block_time": None, "ok": False, "unreadable": []}

    def bad(why):
        out["memos"], out["signers"], out["ok"] = [], [], False
        out["unreadable"].append(why)
        return out

    if not isinstance(res, dict) or not isinstance(res.get("transaction"), dict):
        return bad("the answer is not a transaction")
    if signature is not None:
        sigs = res["transaction"].get("signatures")
        if not isinstance(sigs, list) or not sigs or sigs[0] != signature:
            return bad("the node answered with a different transaction than the one asked for")
    bt = res.get("blockTime")
    if bt is not None and not _is_int(bt):
        return bad("the block time is not a number")
    out["block_time"] = bt
    msg, meta = res["transaction"].get("message"), res.get("meta")
    if not isinstance(msg, dict) or not isinstance(msg.get("accountKeys"), list):
        return bad("the message has no account list")
    signers = []
    for k in msg["accountKeys"]:
        if not isinstance(k, dict) or not isinstance(k.get("pubkey"), str) or not isinstance(k.get("signer"), bool):
            return bad("an account entry is malformed")
        if k["signer"]:
            signers.append(k["pubkey"])
    if not isinstance(meta, dict):
        return bad("the node returned no metadata, so success and inner instructions are unknown")
    if "err" not in meta:
        return bad("the metadata does not say whether the transaction failed")
    out["signers"], out["ok"] = signers, meta["err"] is None
    if not out["ok"]:
        return out  # a failed transaction posts nothing, whatever it carried
    instructions = msg.get("instructions")
    if not isinstance(instructions, list):
        return bad("the message has no instruction list")
    instructions = list(instructions)
    inner = meta.get("innerInstructions")
    if not isinstance(inner, list):
        return bad("the node did not report inner (CPI) instructions")
    for group in inner:
        if (
            not isinstance(group, dict)
            or not _is_int(group.get("index"))
            or not isinstance(group.get("instructions"), list)
        ):
            return bad("an inner-instruction group is malformed")
        instructions.extend(group["instructions"])
    memos = []
    for ix in instructions:
        if not isinstance(ix, dict) or not isinstance(ix.get("programId"), str):
            return bad("an instruction is malformed")
        if ix["programId"] in (MEMO_PROGRAM, MEMO_PROGRAM_V1):
            if not isinstance(ix.get("parsed"), str):
                return bad("a memo instruction the node did not decode into text")
            memos.append(ix["parsed"])
    out["memos"] = memos
    return out


class RpcChain:
    """Reads the history of one address from a Solana RPC."""

    def __init__(self, rpc_url, address, tries=7, null_retries=3, pause=2.0):
        self.rpc_url, self.address, self.tries = rpc_url, address, tries
        self.null_retries, self.pause = null_retries, pause

    def page(self, before, until, limit):
        opts = {"limit": limit, "commitment": "confirmed"}
        if before:
            opts["before"] = before
        if until:
            opts["until"] = until
        res = _rpc(self.rpc_url, "getSignaturesForAddress", [self.address, opts], self.tries)
        if not isinstance(res, list):
            raise ChainReadError("getSignaturesForAddress gave no list")
        out = []
        for r in res:
            ok = isinstance(r, dict) and isinstance(r.get("signature"), str) and r["signature"] and "err" in r
            ok = ok and (r.get("blockTime") is None or _is_int(r["blockTime"]))
            ok = ok and (r.get("slot") is None or _is_int(r["slot"]))
            ok = ok and (r.get("err") is None or isinstance(r["err"], (dict, str)))  # not `false`, not a number
            if not ok:
                raise ChainReadError("getSignaturesForAddress gave a malformed entry: %.80r" % (r,))
            out.append(
                {"signature": r["signature"], "err": r["err"], "block_time": r.get("blockTime"), "slot": r.get("slot")}
            )
        return out

    def tx(self, signature):
        # A public node sometimes answers "no such transaction" for one that is listed (a lagging node behind
        # a load balancer). Ask again a few times before calling it missing.
        params = [signature, {"encoding": "jsonParsed", "commitment": "confirmed", "maxSupportedTransactionVersion": 0}]
        for i in range(1 + self.null_retries):
            res = _rpc(self.rpc_url, "getTransaction", params, self.tries)
            if res is not None:
                return parse_transaction(res, signature)
            if i < self.null_retries:
                time.sleep(self.pause)
        return None


def _is_num(x):
    return isinstance(x, (int, float)) and not isinstance(x, bool)


class FileChain:
    """The same reads from a saved history: {"address", "covers_from", "covers_to", "transactions": [...]}, as
    kept by someone who copied it. Used when the chain itself is unreachable. `covers_*` is what it claims to
    hold; the checker demands that claim span the whole history, that the file is vouched for by someone
    independent (a hash or a count) and that it is this address's (see `chain_check`). Every field is
    type-checked: a wrong type is "cannot tell" for that transaction, never read as success."""

    def __init__(self, doc):
        if not isinstance(doc, dict) or not isinstance(doc.get("transactions"), list):
            raise ChainReadError("the saved chain history is not in the expected form")
        self.address = doc.get("address")
        raw = (doc.get("covers_from"), doc.get("covers_to"))
        self.covers_from, self.covers_to = (x if _is_num(x) else None for x in raw)
        self.coverage_malformed = any(x is not None and not _is_num(x) for x in raw)
        txs = [t for t in doc["transactions"] if isinstance(t, dict) and isinstance(t.get("tx"), str)]
        self.malformed = len(doc["transactions"]) - len(txs)
        # newest first, like the RPC; equal times keep the file's order

        def newest_first(i):
            return (-(txs[i]["block_time"] if _is_num(txs[i].get("block_time")) else 0), i)

        self._txs = [txs[i] for i in sorted(range(len(txs)), key=newest_first)]
        self._pos = {t["tx"]: n for n, t in enumerate(self._txs)}
        self.duplicates = len(self._txs) - len(self._pos)  # the same signature given more than once
        self.count = len(self._pos)  # DISTINCT transactions

    def page(self, before, until, limit):
        start = 0
        if before:
            if before not in self._pos:
                raise ChainReadError("unknown signature %s" % before)
            start = self._pos[before] + 1
        out = []
        for t in self._txs[start:]:
            if until and t["tx"] == until:
                break
            out.append(
                {
                    "signature": t["tx"],
                    "err": {"failed": True} if t.get("ok") is False else None,
                    "block_time": t["block_time"] if _is_num(t.get("block_time")) else None,
                    "slot": None,
                }
            )
            if len(out) >= limit:
                break
        return out

    def tx(self, signature):
        t = self._txs[self._pos[signature]]
        why = []
        if not isinstance(t.get("ok"), bool):
            why.append("its success flag is not true or false (%.20r)" % (t.get("ok"),))
        memos, signers = t.get("memos", []), t.get("signers")
        if not isinstance(memos, list) or not all(isinstance(m, str) for m in memos):
            why.append("its memo list is not a list of text")
        if not isinstance(signers, list) or not all(isinstance(x, str) for x in signers):
            why.append("its signer list is not a list of addresses")
        if t.get("block_time") is not None and not _is_num(t.get("block_time")):
            why.append("its block time is not a number")
        if why:  # nothing is salvaged from a transaction of a wrong shape
            return {"memos": [], "signers": [], "block_time": None, "ok": False, "unreadable": why}
        return {"memos": memos, "signers": signers, "block_time": t.get("block_time"), "ok": t["ok"], "unreadable": []}


class Scan:
    """What was read from the chain. `problems` is every reason the picture may be incomplete."""

    def __init__(self):
        self.txs = []  # {"signature", "block_time", "ok", "signers", "memos"} that were read
        self.signatures = 0  # listed by the node, failed ones included
        self.pages = 0
        self.reached_start = False  # the node said there is nothing older
        self.oldest = None  # block time of the oldest signature seen
        self.listed = set()  # every signature the node listed
        self.times = {}  # signature -> block time as listed (None when unknown)
        self.problems = []  # strings: why the scan may be incomplete


def chain_scan(
    source, address, page_size=SIGNATURE_PAGE, until=None, max_pages=MAX_PAGES, progress=None, listing_only=False
):
    """Read every transaction that mentions `address`, newest to oldest, a page at a time with `before`.
    A failed read is recorded in `problems`, never skipped quietly, and never throws away what was read
    before it: the pages already listed are still read and used. The listing ends on an empty page.

    Continuity: the listing must be in order (times and slots never rise going back), a page must not
    overlap an earlier one, and for every seam between two pages the node must agree that nothing lies
    between the last signature of the newer page and the first of the older one (asked with `before` and
    `until`). A skipped range, a pruned stretch in the middle or a page served out of order is "cannot tell"."""
    scan, before = Scan(), None
    listed, seams, prev = [], [], None
    while True:
        if scan.pages >= max_pages:
            scan.problems.append("stopped after %d pages without reaching the start of the history" % max_pages)
            break
        try:
            page = source.page(before, until, page_size)
        except Exception as e:
            scan.problems.append(
                "could not list the history older than the %d signatures read so far: %s" % (scan.signatures, e)
            )
            break
        scan.pages += 1
        if not page:
            scan.reached_start = True
            break
        if not all(isinstance(p, dict) and isinstance(p.get("signature"), str) and p["signature"] for p in page):
            scan.problems.append(
                "the listing has a malformed row (not an object with a signature), so it cannot be trusted"
            )
            break
        sigs_here = [p["signature"] for p in page]
        if len(set(sigs_here)) != len(sigs_here):
            scan.problems.append("a page lists the same signature more than once, so it cannot be counted or trusted")
            page = list({p["signature"]: p for p in page}.values())
        for p in page:
            err = p.get("err")
            if err is not None and not isinstance(err, (dict, str)):
                scan.problems.append("the listing has a malformed row for %s (err is %.30r)" % (p["signature"], err))
        fresh = [p for p in page if p["signature"] not in scan.listed]
        if not fresh:
            scan.problems.append("the node repeated a page of signatures, so paging could not go further back")
            break
        if len(fresh) != len(page):
            scan.problems.append("a page of signatures overlaps an earlier one, so the paging cursor is not consistent")
        if before is not None:
            seams.append((before, page[0]["signature"]))
        for p in fresh:
            if prev is not None:
                t0, t1, s0, s1 = prev.get("block_time"), p.get("block_time"), prev.get("slot"), p.get("slot")
                if (t0 is not None and t1 is not None and t1 > t0) or (s0 is not None and s1 is not None and s1 > s0):
                    scan.problems.append(
                        "the listing is out of order at %s (an older transaction is dated later)" % p["signature"]
                    )
            prev = p
            scan.listed.add(p["signature"])
            scan.times[p["signature"]] = p.get("block_time")
            listed.append(p)
            t = p.get("block_time")
            if t is not None and (scan.oldest is None or t < scan.oldest):
                scan.oldest = t
        scan.signatures = len(listed)
        before = page[-1]["signature"]
        if progress:
            progress("page %d: %d signatures so far" % (scan.pages, scan.signatures))
    for newer, older in seams:
        try:
            between = source.page(newer, older, page_size)
        except Exception as e:
            scan.problems.append("could not check that no transaction lies between %s and %s: %s" % (newer, older, e))
            continue
        if between:
            scan.problems.append(
                "a gap in the listing: %d transaction(s) lie between %s and %s but were not listed"
                % (len(between), newer, older)
            )
    if until and scan.reached_start:
        scan.reached_start = False
        scan.problems.append("history was read only back to a chosen signature, not to its start")
    if listing_only:
        return scan
    for p in listed:
        if p.get("err") is not None:
            continue  # a failed transaction posts nothing
        try:
            got = source.tx(p["signature"])
        except Exception as e:
            scan.problems.append("transaction %s could not be read: %s" % (p["signature"], e))
            continue
        if got is None:
            scan.problems.append("transaction %s is listed but the node no longer has it (pruned?)" % p["signature"])
            continue
        for why in got.get("unreadable", []):
            scan.problems.append("transaction %s could not be read in full: %s" % (p["signature"], why))
        scan.txs.append(
            {
                "signature": p["signature"],
                "block_time": got.get("block_time") if got.get("block_time") is not None else p.get("block_time"),
                "ok": bool(got.get("ok")),
                "signers": got.get("signers", []),
                "memos": got.get("memos", []),
            }
        )
        if progress and len(scan.txs) % 50 == 0:
            progress("read %d transactions" % len(scan.txs))
    return scan


def _parse_commit(memo):
    """sworn:1:commit:<reg|backfill>:<id>:<64 hex>  ->  (kind, id, hash) or None. The id may hold colons."""
    m = _COMMIT_RE.fullmatch(memo)
    return (m.group(1), m.group(2), m.group(3)) if m else None


def _parse_anchor(memo):
    """sworn:1:anchor:<batch>:<first>-<last>:<root>  ->  (batch, first, last, root) or None. ASCII digits only."""
    m = _ANCHOR_RE.fullmatch(memo)
    if not m:
        return None
    batch, first, last = int(m.group(1)), int(m.group(2)), int(m.group(3))
    return (batch, first, last, m.group(4)) if batch >= 1 and first <= last else None  # batches are numbered from 1


def counting_memos(scan, address, as_of=None):
    """{memo text: earliest block time} for memos that count: the transaction succeeded and `address` is one
    of its signers. A memo from any other signer only mentions the address; it means nothing, however much it
    looks like ours. A retry of the same text keeps the earliest time.
    With `as_of`, only memos with a KNOWN time at or before it are returned: a later post is not history yet
    (see `memos_after`) and one with no block time cannot be placed in the past (see `memos_undated`)."""
    return _counting(scan, address, as_of, "before")


def memos_after(scan, address, as_of):
    """The memos that count but were posted after `as_of`, as {memo text: earliest time}."""
    return _counting(scan, address, as_of, "after")


def memos_undated(scan, address):
    """The memos that count but whose transaction has no block time: they say nothing about the past."""
    return _counting(scan, address, 0, "undated")


def _counting(scan, address, as_of, which):
    out = {}
    for t in scan.txs:
        if not t["ok"] or address not in t["signers"]:
            continue
        bt = t["block_time"]
        kind = "undated" if bt is None else ("after" if as_of is not None and bt > as_of else "before")
        if as_of is None and which == "before":
            kind = "before"
        if kind != which:
            continue
        for m in t["memos"]:
            if m not in out or (bt is not None and (out[m] is None or bt < out[m])):
                out[m] = bt
    return out


def validate_export(export):
    """Reasons the export cannot be compared with the chain ([] when it can). A missing list would read as
    'the site lists nothing' and call every post unlisted, so a malformed export is never treated as empty."""
    if not isinstance(export, dict):
        return ["the export is not a JSON object"]
    if export.get("sworn_export") != 1:
        return ["the file is not a version 1 Pledgemark export"]
    scope = export.get("scope")
    stype = scope.get("type") if isinstance(scope, dict) else None
    if stype not in COMPLETE_SCOPES:
        return [
            "the export covers only part of the site (scope %r), so it cannot show what the site leaves out" % stype
        ]
    bad = []
    commits, anchors = export.get("commits"), export.get("anchors")
    if not isinstance(commits, list):
        bad.append("the export has no list of registrations")
    else:
        for n, c in enumerate(commits):
            if not (isinstance(c, dict) and isinstance(c.get("experiment_id"), str) and c["experiment_id"]):
                bad.append("registration entry %d is malformed" % n)
                break
    if not isinstance(anchors, list):
        bad.append("the export has no list of batches")
    else:
        for n, a in enumerate(anchors):
            if not (isinstance(a, dict) and _is_int(a.get("batch"))):
                bad.append("batch entry %d is malformed" % n)
                break
    return bad


def _export_registrations(export):
    """({id: set of usable hashes}, {ids the site lists but gives no usable fingerprint for}). A visible text
    counts by its recomputed hash too. An entry with no usable hash (a withheld one with its hash missing, say)
    is never an omission: that item is 'cannot tell'."""
    out, unusable = {}, set()
    for c in export["commits"]:
        eid = c["experiment_id"]
        hs = out.setdefault(eid, set())
        before = len(hs)
        if _is_hash(c.get("hash")):
            hs.add(c["hash"])
        if not c.get("withheld") and isinstance(c.get("record"), dict):
            try:
                hs.add(record_hash(c["record"]))
            except Exception:
                hs.add("unhashable-record")  # a text that cannot be hashed never matches the chain
        if len(hs) == before:
            unusable.add(eid)
    return out, {e for e in unusable if not any(_is_hash(h) for h in out[e])}


def _export_batches(export):
    """({batch: set of (first, last, root)}, {batches the site lists with unusable details})."""
    out, unusable = {}, set()
    for a in export["anchors"]:
        if (
            _is_int(a.get("batch"))
            and a["batch"] >= 1  # the sequence starts at batch 1: a batch 0 or below is not a usable entry
            and _is_int(a.get("first_seq"))
            and _is_int(a.get("last_seq"))
            and _is_hash(a.get("root"))
        ):
            out.setdefault(a["batch"], set()).add((a["first_seq"], a["last_seq"], a["root"]))
        else:
            unusable.add(a["batch"])
    return out, {b for b in unusable if b not in out}


def _export_anchors(export):
    ops = export.get("operator")
    anchors = ops.get("anchors") if isinstance(ops, dict) else None
    return [a for a in anchors or [] if isinstance(a, dict)]


def _export_addresses(export):
    ops = export.get("operator")
    anchors = ops.get("anchors") if isinstance(ops, dict) else None
    return sorted({a["address"] for a in anchors or [] if isinstance(a, dict) and isinstance(a.get("address"), str)})


def min_t(times):
    known = [t for t in times if t is not None]
    return min(known) if known else None


def _span(seconds):
    s = int(max(seconds, 0))
    if s < 120:
        return "%d seconds" % s
    if s < 7200:
        return "%d minutes" % (s // 60)
    if s < 172800:
        return "%d hours" % (s // 3600)
    return "%d days" % (s // 86400)


def _is_operator_memo(memo):
    """A valid protocol note that is neither a registration nor a batch: sworn:1:operator:<pubkey>:<signature> or
    sworn:1:empty:<slot>."""
    parts = memo.split(":")
    if len(parts) == 4 and parts[:3] == ["sworn", "1", "empty"]:  # an "empty" slot answer (FORMAT.md rule 8)
        return bool(re.fullmatch(r"[0-9]+", parts[3]))
    return len(parts) == 5 and parts[:3] == ["sworn", "1", "operator"] and all(parts[3:])


def _classify(memos):
    """Split memo texts into registrations {id: {hash: time}}, batches {n: {(first, last, root): time}}, the
    count of unrelated memos and the malformed look-alikes. A reg and a backfill of one text keep the earliest."""
    regs, batches, other, malformed = {}, {}, 0, []
    for m, t in memos.items():
        c, a = _parse_commit(m), _parse_anchor(m)
        if c:
            seen = regs.setdefault(c[1], {})
            seen[c[2]] = min_t([seen[c[2]], t]) if c[2] in seen else t
        elif a:
            seen = batches.setdefault(a[0], {})
            key = (a[1], a[2], a[3])
            seen[key] = min_t([seen[key], t]) if key in seen else t
        elif _is_operator_memo(m):
            other += 1
        elif m.startswith("sworn:"):  # any form of our prefix, truncated included, that is not a valid note
            malformed.append(m)
        else:
            other += 1
    return regs, batches, other, malformed


def _check_batch_sequence(add, items, batches, undated, later, site_listed):
    """Batches are numbered 1, 2, 3 and cover the log without a gap or an overlap: batch n+1 starts at the
    sequence number after the last of batch n, and batch 1 starts at 1. A listing that is missing the note of
    a batch in the middle shows up here as a named missing batch (or a range that does not join up). It is
    "cannot tell", never "fine": the chain listing may be incomplete, or the operator may have broken the
    rule, and from here nobody can say which."""
    ranges = {b: next(iter(r)) for b, r in batches.items() if len(r) == 1}  # (first, last, root) per batch
    if not ranges and not batches:
        return
    have = set(batches) | set(undated) | set(later)
    top = max(batches) if batches else 0

    def mark(item, why):
        for i in [i for i in items if i["item"] == item]:
            if i["verdict"] in (NOT_ON_SITE, CONFLICT):
                return  # a proven fault stays
        items[:] = [i for i in items if i["item"] != item]
        add(item, CANNOT_TELL, why)

    for b in range(1, top + 1):
        if b not in have:
            known = [i for i in items if i["item"] == "batch:%d" % b]
            if not known or b not in site_listed:
                mark(
                    "batch:%d" % b,
                    "no note for batch %d was found although batch %d exists: the chain listing may be "
                    "missing it, or the numbering is broken" % (b, top),
                )
    present = sorted(ranges)
    if present and present[0] == 1 and ranges[1][0] != 1:
        mark("batch:1", "the first batch starts at sequence %d, not 1" % ranges[1][0])
    for prev, cur in zip(present, present[1:]):
        if cur == prev + 1 and ranges[cur][0] != ranges[prev][1] + 1:
            mark(
                "batch:%d" % cur,
                "starts at sequence %d but batch %d ended at %d (a gap or an overlap)"
                % (ranges[cur][0], prev, ranges[prev][1]),
            )


def compare_with_site(export, scan, address, now, grace_commit=GRACE_COMMIT, grace_batch=GRACE_BATCH):
    """Every registration and batch the address posted up to `now` (the as-of time), against what the export
    lists. `export` has passed `validate_export`. Posts after `now` are not history yet: they are reported in
    "after_as_of" and never create a fault or a conflict. Returns {"items", "other_memos", "after_as_of"};
    memos that look like ours but are malformed are added to `scan.problems`."""
    on_chain_regs, on_chain_batches, other, malformed = _classify(counting_memos(scan, address, now))
    late_regs, late_batches, _, bad_late = _classify(memos_after(scan, address, now))
    und_regs, und_batches, _, bad_und = _classify(memos_undated(scan, address))
    malformed = sorted(set(malformed) | set(bad_late) | set(bad_und))  # dated or not, before or after as-of
    items = []

    def age(t):
        return "%s ago" % _span(now - t) if t is not None else "at an unknown time"

    def add(item, verdict, detail):
        items.append({"item": item, "verdict": verdict, "detail": detail})

    def judge(item, chain, site, grace, what):
        if len(set(chain) | site) > 1:
            return None
        t = min_t(chain.values())
        if site:
            add(item, LISTED, "on chain %s and listed on the site" % _utc(t))
        elif t is None:
            add(
                item, CANNOT_TELL, "on chain, not listed, and its time is unknown, so the grace period cannot be judged"
            )
        elif now - t <= grace:
            add(item, RECENT, "on chain, posted %s: the site is allowed %s to list it" % (age(t), _span(grace)))
        else:
            add(item, NOT_ON_SITE, "%s on the chain %s (%s) and not listed on the site" % (what, _utc(t), age(t)))
        return True

    unusable_msg = "the site lists it but gives no usable fingerprint for it, so it cannot be compared"
    unseen_msg = "the site lists it but the scan did not see it on the chain (the history read may be incomplete)"
    site_regs, bad_regs = _export_registrations(export)
    for eid in sorted(on_chain_regs):
        chain, site = on_chain_regs[eid], site_regs.get(eid, set())
        item = "registration:%s" % eid
        if eid in bad_regs:
            add(item, CANNOT_TELL, unusable_msg)
        elif judge(item, chain, site, grace_commit, "posted") is None:
            parts = ["on chain %s (%s)" % (h[:12], _utc(t)) for h, t in sorted(chain.items())]
            parts += ["on site %s" % h[:12] for h in sorted(site - set(chain))]
            n = len(set(chain) | site)
            add(item, CONFLICT, "one ID with %d different fingerprints: %s" % (n, "; ".join(parts)))
    for eid in sorted(set(site_regs) - set(on_chain_regs) - set(late_regs) - set(und_regs)):
        add("registration:%s" % eid, CANNOT_TELL, unusable_msg if eid in bad_regs else unseen_msg)

    site_batches, bad_batches = _export_batches(export)
    for b in sorted(on_chain_batches):
        chain, site = on_chain_batches[b], site_batches.get(b, set())
        item = "batch:%d" % b
        if b in bad_batches:
            add(item, CANNOT_TELL, unusable_msg)
        elif judge(item, chain, site, grace_batch, "anchored") is None:
            n = len(set(chain) | site)
            add(
                item,
                CONFLICT,
                "batch %d appears with %d different ranges or roots between the chain and the site" % (b, n),
            )
    all_site_batches = set(site_batches) | bad_batches
    for b in sorted(all_site_batches - set(on_chain_batches) - set(late_batches) - set(und_batches)):
        add("batch:%d" % b, CANNOT_TELL, unusable_msg if b in bad_batches else unseen_msg)
    # A post whose transaction has no block time says nothing about the past: whatever it concerns is "cannot
    # tell" for the as-of window, unless a dated post already proves a fault.
    msg = "posted by a transaction with no block time, so it cannot be placed before or after the time judged"
    for item in ["registration:%s" % e for e in sorted(und_regs)] + ["batch:%d" % b for b in sorted(und_batches)]:
        have = [i for i in items if i["item"] == item]
        if any(i["verdict"] in (NOT_ON_SITE, CONFLICT) for i in have):
            continue
        items[:] = [i for i in items if i["item"] != item]
        add(item, CANNOT_TELL, msg)
    for m in malformed:
        add(
            "memo:%s" % m[:60],
            CANNOT_TELL,
            "a note from the anchor address looks like a Pledgemark note but does not parse (%d characters), so "
            "what it concerns cannot be told" % len(m),
        )
    _check_batch_sequence(add, items, on_chain_batches, und_batches, late_batches, set(site_batches) | bad_batches)
    after = ["registration:%s" % e for e in sorted(late_regs) if e not in on_chain_regs]
    after += ["batch:%d" % b for b in sorted(late_batches) if b not in on_chain_batches]
    return {"items": items, "other_memos": other, "after_as_of": after}


TIP_SLACK = 600  # seconds: the newest signatures may not have reached every node yet


def _compare_sources(scan, cross, address, now, page_size, primary_label):
    """Read the listing from each other endpoint and compare the SET of signatures with the first one's. A
    difference (other than the newest few minutes, which a node may not have yet) is "cannot tell", named.
    Returns what to say about the sources: {"agreeing": [labels], "failed_optional": [labels]}."""
    out = {"agreeing": [], "failed_optional": [], "lag": [], "lag_times": {}}
    for label, src, required in cross:
        sub = chain_scan(src, address, page_size=page_size, listing_only=True)
        if sub.problems or not sub.reached_start:
            if required:
                scan.problems.append(
                    "%s could not be read in full, so agreement is not established: %s"
                    % (label, "; ".join(sub.problems) or "its listing did not reach the start")
                )
            else:
                out["failed_optional"].append(label)
            continue
        all_a, all_b = scan.listed - sub.listed, sub.listed - scan.listed
        only_a = sorted(sig for sig in all_a if not _is_tip(scan.times.get(sig), now))
        only_b = sorted(sig for sig in all_b if not _is_tip(sub.times.get(sig), now))
        # only a signature younger than the lag window that ONE endpoint has and the other lacks is forgiven,
        # and it is still named
        for sig in sorted(all_a - set(only_a)):
            out["lag"].append((sig, primary_label or "the first endpoint"))
            out["lag_times"][sig] = scan.times.get(sig)
        for sig in sorted(all_b - set(only_b)):
            out["lag"].append((sig, label))
            out["lag_times"][sig] = sub.times.get(sig)
        if only_a or only_b:
            scan.problems.append(
                "the RPC endpoints disagree about which transactions the address has: %d only at %s (e.g. %s), %d only at %s (e.g. %s)"
                % (
                    len(only_a),
                    primary_label or "the first endpoint",
                    ", ".join(only_a[:3]) or "-",
                    len(only_b),
                    label,
                    ", ".join(only_b[:3]) or "-",
                )
            )
        else:
            out["agreeing"].append(label)  # (any forgiven recent signature is in out["lag"] and is worded there)
    return out


def _provisional_for_disputed(items, export, scan, address, now, lag, kw):
    """The verdict must not depend on which endpoint was asked first. A signature in dispute (recent, on one
    endpoint only) is not evidence yet. Judge again without it: a fault that holds without it keeps its
    verdict; a fault that exists only with it is provisional ("unresolved") and cannot tell."""
    disputed = {sig for sig, _ in lag}
    rest = Scan()
    rest.__dict__.update(scan.__dict__)
    rest.txs = [t for t in scan.txs if t.get("signature") not in disputed]
    solid = {i["item"]: i for i in compare_with_site(export, rest, address, now, **kw)["items"]}
    named = ", ".join(sorted(disputed))
    out = []
    for i in items:
        if i["verdict"] in (NOT_ON_SITE, CONFLICT):
            base = solid.get(i["item"])
            if base and base["verdict"] in (NOT_ON_SITE, CONFLICT):
                # the fault is proven without the disputed signature: keep that verdict and detail, and note the
                # disputed one as extra, unresolved information
                if base["verdict"] != i["verdict"] or base["detail"] != i["detail"]:
                    base = dict(
                        base,
                        detail="%s (a recent signature %s, seen on one endpoint only, also bears on this and is "
                        "unresolved)" % (base["detail"], named),
                    )
                i = base
            else:
                i = dict(
                    i,
                    verdict=CANNOT_TELL,
                    detail="unresolved, depends on recent signature %s (seen on one endpoint only; run again after "
                    "the lag window): %s" % (named, i["detail"]),
                )
        out.append(i)
    return out


def _is_tip(t, now):
    return t is not None and t > now - TIP_SLACK


def _completeness_note(saved, agreement, primary_label):
    if saved:
        return (
            "completeness relies on the saved file and on whoever vouched for it (a checksum helps only if it "
            "identifies a trusted complete capture; a count only if it is a trusted count of distinct transactions)"
        )
    if agreement["agreeing"]:
        n = 1 + len(agreement["agreeing"])
        names = ", ".join([primary_label or "first"] + agreement["agreeing"])
        caveat = (
            "that rules out one node hiding an older transaction, but not endpoints that share a source or were "
            "all wrong the same way"
        )
        lag = agreement.get("lag") or []
        if lag:
            return "%d RPC endpoints (%s) agree except %d recent signature(s): %s; %s" % (
                n,
                names,
                len(lag),
                "; ".join("%s (seen on %s only, within the lag window)" % (sig, who) for sig, who in lag),
                caveat,
            )
        return "%d RPC endpoints returned the same signatures (%s); %s" % (n, names, caveat)
    note = (
        "completeness relies on this one RPC node; a node that hides a transaction cannot be detected from one source"
    )
    if agreement["failed_optional"]:
        note += " (the second endpoint %s could not be read)" % ", ".join(agreement["failed_optional"])
    return note


def chain_check(export, source, address, now, **kw):
    """Run the whole check. `export` may be None when it could not be read (`export_problems` says why).
    Returns a report dict: status is LISTED_ALL | NOT_ON_SITE | CANNOT_TELL, exit_code is 0 | 1 | 3.

    `start_signature`: the first transaction of the address (pinned or given); the scan counts as complete only
    if it was read. `covers`: for a saved history, the (from, to) span it must claim. At least one of the two
    is needed; without either nothing confirms the start of the history and the answer is CANNOT TELL."""
    progress = kw.pop("progress", None)
    page_size = kw.pop("page_size", SIGNATURE_PAGE)
    until = kw.pop("until", None)
    covers = kw.pop("covers", None)
    start_signature = kw.pop("start_signature", None)
    export_problems = list(kw.pop("export_problems", []))
    address_source = kw.pop("address_source", "given by the caller")
    integrity = kw.pop("integrity", None)  # for a saved history: who or what vouches that it is complete
    expect_count = kw.pop("expect_count", None)  # for a saved history: how many transactions it must hold
    cluster = kw.pop("cluster", "solana:mainnet")
    extra_problems = list(kw.pop("source_problems", []))
    count_source = kw.pop("count_source", "the count was supplied by the caller")
    cross = list(kw.pop("cross_sources", []))  # [(label, source, required)] other nodes to compare the listing with
    primary_label = kw.pop("primary_label", None)
    scan = chain_scan(source, address, page_size=page_size, until=until, progress=progress)
    scan.problems.extend(extra_problems)
    agreement = _compare_sources(scan, cross, address, now, page_size, primary_label)
    if agreement["lag"]:
        # An unresolved recent signature means the scan is not settled: not a clean result, whatever else matched.
        wait = max([(agreement["lag_times"].get(sig) or now) + TIP_SLACK - now for sig, _ in agreement["lag"]] + [0])
        scan.problems.append(
            "not settled: %d recent signature(s) seen on one endpoint only, within the lag window: %s; wait about "
            "%d minute(s) and run again, which settles it once the endpoints agree"
            % (
                len(agreement["lag"]),
                "; ".join("%s (seen on %s only)" % (sig, who) for sig, who in agreement["lag"]),
                max(1, -(-wait // 60)),
            )
        )
    saved = hasattr(source, "covers_from")  # a saved history (a file somebody kept), not the node itself
    # ---- is this the whole history? the node saying "nothing older" is not enough
    foreign = saved and getattr(source, "address", None) != address
    if foreign:
        scan.problems.append(
            "the saved history is for %s, not for %s"
            % (getattr(source, "address", None) or "no stated address", address)
        )
    if getattr(source, "malformed", 0):
        scan.problems.append("%d entries of the saved history are malformed" % source.malformed)
    start_note, checks = "", []
    if saved:
        # A saved list that is missing entries can still be consistent from end to end, so being consistent
        # proves nothing: somebody independent has to vouch for it (its hash from whoever saved it, or the
        # number of transactions it must hold).
        if getattr(source, "coverage_malformed", False):
            scan.problems.append("the saved history's coverage is not made of numbers")
        if getattr(source, "duplicates", 0):
            scan.problems.append(
                "the saved history gives %d signature(s) more than once; a count of entries can hide a missing one "
                "behind a repeat" % source.duplicates
            )
            checks.append(False)
        count = len(scan.listed)  # DISTINCT signatures actually read, never the number of rows
        if expect_count is not None and count != expect_count:
            scan.problems.append(
                "the saved history holds %s distinct transactions but %s were expected (%s)"
                % (count, expect_count, count_source)
            )
            checks.append(False)
        elif expect_count is None and not integrity:
            scan.problems.append(
                "nothing independent shows the saved history is not missing entries (give the hash of the file "
                "from whoever saved it with --chain-file-sha256, or --expect-count)"
            )
            checks.append(False)
        else:
            start_note = (
                ("%s; " % integrity)
                if integrity
                else ("%s distinct transactions as expected (%s); " % (expect_count, count_source))
            )
        lo, hi = getattr(source, "covers_from", None), getattr(source, "covers_to", None)
        start_note += "saved history claims to cover %s to %s" % (lo, hi)
        if covers is None:
            scan.problems.append(
                "the saved history claims to cover %s to %s but no history start was given (--history-start), "
                "so whether that is the whole span cannot be judged" % (lo, hi)
            )
            checks.append(False)
        else:
            spans = lo is not None and hi is not None and lo <= covers[0] and hi >= covers[1]
            if not spans:
                scan.problems.append(
                    "the saved history covers %s to %s, not the whole span %s to %s" % (lo, hi, covers[0], covers[1])
                )
            checks.append(spans)
    if start_signature:
        start_note = (start_note + "; " if start_note else "") + "first transaction %s..." % start_signature[:16]
        has_first = scan.reached_start and start_signature in scan.listed
        if scan.reached_start and not has_first:
            scan.problems.append(
                "the history read does not include the address's first transaction %s, so older history is "
                "missing (pruned, or a node that stopped early)" % start_signature
            )
        checks.append(has_first)
    if not checks:
        scan.problems.append(
            "nothing confirms where this address's history starts (no pinned or given first transaction), so "
            "an incomplete history could not be told from a complete one"
        )
    complete = scan.reached_start and bool(checks) and all(checks)
    if not complete and not scan.problems:
        scan.problems.append("the start of the history was not reached")
    # ---- the comparison
    items, other, cannot, after = [], 0, [], []
    if export is not None:
        for other_address in _export_addresses(export):
            if other_address != address:
                scan.problems.append(
                    "the export names another anchor address (%s) that was not scanned; run again with "
                    "--anchor-address %s" % (other_address, other_address)
                )
        cmp = compare_with_site(export, scan, address, now, **kw)
        items, other, after = cmp["items"], cmp["other_memos"], cmp["after_as_of"]
        if agreement["lag"]:
            items = _provisional_for_disputed(items, export, scan, address, now, agreement["lag"], kw)
    else:
        cannot.extend(export_problems or ["the site's export could not be read"])
        cannot.append("there is nothing to compare the chain with")
        other = len(counting_memos(scan, address, now))
    foreign_export = False
    if export is not None:
        named = _export_addresses(export)
        chains = {a["chain"] for a in _export_anchors(export) if isinstance(a.get("chain"), str)}
        foreign_export = bool(named and address not in named) or any(c != cluster for c in chains)
        if foreign_export:
            scan.problems.append(
                "this export is not for this address and cluster (it names %s on %s; this scan is %s on %s)"
                % (", ".join(named) or "no address", ", ".join(sorted(chains)) or "no cluster", address, cluster)
            )
    cannot.extend(scan.problems)
    fully_read = complete and not scan.problems
    # A saved history is only somebody's copy: a fault drawn from it needs the whole span, no read problem
    # and the right address. Otherwise what it shows is only "cannot tell". (A live node's answer is its own
    # evidence: a memo it shows is real whatever else is missing.)
    if (saved and not fully_read) or foreign_export:
        why = (
            "the export is not for this address"
            if foreign_export
            else "the saved history is incomplete or not this address's"
        )
        for i in items:
            if i["verdict"] in (NOT_ON_SITE, CONFLICT):
                i["detail"] = "(%s, so this is not proof) %s" % (why, i["detail"])
                i["verdict"] = CANNOT_TELL
    if not fully_read:
        for i in items:
            if i["verdict"] == LISTED:
                i["verdict"] = SEEN_PARTIAL
    faults = [i for i in items if i["verdict"] in (NOT_ON_SITE, CONFLICT)]
    unknown = [i for i in items if i["verdict"] == CANNOT_TELL]
    if faults:
        status, code = "NOT_ON_SITE", 1
    elif cannot or unknown or not complete:
        status, code = "CANNOT_TELL", 3
    else:
        status, code = "LISTED_ALL", 0
    return {
        "status": status,
        "exit_code": code,
        "address": address,
        "address_source": address_source,
        "as_of": now,
        "complete": fully_read and export is not None,
        "start_check": start_note or "none",
        "completeness_note": _completeness_note(saved, agreement, primary_label),
        "endpoint_lag": [{"signature": sig, "seen_only_on": who} for sig, who in agreement.get("lag", [])],
        "items": items,
        "after_as_of": after,
        "cannot_tell": cannot,
        "scan": {
            "signatures": scan.signatures,
            "pages": scan.pages,
            "transactions_read": len(scan.txs),
            "reached_start": scan.reached_start,
            "start_confirmed": complete,
            "oldest": scan.oldest,
            "counting_memos": len(counting_memos(scan, address, now)),
            "other_memos": other,
        },
        "blind_spot": BLIND_SPOT,
    }


def summary_text(rep):
    """What a visitor reads: plain sentences, the verdict per item, and what was not seen."""
    s = rep["scan"]
    lines = []
    n = {
        v: sum(1 for i in rep["items"] if i["verdict"] == v)
        for v in (LISTED, SEEN_PARTIAL, NOT_ON_SITE, CONFLICT, RECENT, CANNOT_TELL)
    }
    lines.append(
        "Checked every note the anchor address %s posted to the chain, against what the site lists." % rep["address"]
    )
    lines.append("Address used: %s (%s)." % (rep["address"], rep.get("address_source", "")))
    lines.append(
        "Read %d transactions in %d page(s)%s. %d registrations and batches were compared."
        % (
            s["transactions_read"],
            s["pages"],
            "; the oldest is from %s" % _utc(s["oldest"]) if s["oldest"] else "",
            len(rep["items"]),
        )
    )
    lines.append(
        "Start of the history: %s (%s)."
        % ("reached and confirmed" if s["start_confirmed"] else "NOT confirmed", rep.get("start_check", ""))
    )
    lines.append("Completeness: %s." % rep.get("completeness_note", "unknown"))
    lines.append("")
    for i in rep["items"]:
        if i["verdict"] not in (LISTED, SEEN_PARTIAL):
            lines.append("%-26s %-34s %s" % (i["verdict"], i["item"], i["detail"]))
    if n[LISTED]:
        lines.append("%-26s %d item(s), all on the site" % (LISTED, n[LISTED]))
    if n[SEEN_PARTIAL]:
        lines.append(
            "%-26s %d item(s) seen on both the chain and the site, but the scan is incomplete, so this is not "
            "a full check" % (SEEN_PARTIAL, n[SEEN_PARTIAL])
        )
    if rep.get("after_as_of"):
        lines.append(
            "Ignored %d item(s) posted after the time judged (%s): %s"
            % (len(rep["after_as_of"]), _utc(rep.get("as_of")), ", ".join(rep["after_as_of"][:5]))
        )
    for c in rep["cannot_tell"]:
        lines.append("%-26s %s" % (CANNOT_TELL, c))
    lines.append("")
    if rep["status"] == "NOT_ON_SITE":
        bad = n[NOT_ON_SITE] + n[CONFLICT]
        lines.append(
            "RESULT: %d item(s) are on the chain but not on the site, or disagree with it. The chain is the "
            "public record: ask the operator why." % bad
        )
        if rep["cannot_tell"]:
            lines.append("Parts of the chain could also not be read (above), so there may be more.")
    elif rep["status"] == "CANNOT_TELL":
        lines.append(
            "RESULT: cannot tell. Nothing on the chain was found to be missing from the site, but the chain "
            "or the site could not be read completely (above). This is not a clean result."
        )
    else:
        lines.append(
            "RESULT: everything the address posted is listed on the site (%d item(s) inside the grace period are "
            "not yet due)." % n[RECENT]
        )
    lines.append(rep["blind_spot"])
    return "\n".join(lines)


def read_export(location):
    """An export from a file or an http(s) URL. Raises ChainReadError when it cannot be read."""
    try:
        if location.startswith(("http://", "https://")):
            req = urllib.request.Request(location, headers={"User-Agent": "pledgemark-verifier/1"})
            with urllib.request.urlopen(req, timeout=60) as resp:
                return json.loads(resp.read())
        with open(location, encoding="utf-8") as f:
            return json.load(f)
    except Exception as e:
        raise ChainReadError("cannot read %s: %s" % (location, e)) from e


def _load_export(locations):
    """(merged export or None, reasons it cannot be used)."""
    parts = []
    for loc in locations:
        try:
            parts.append(read_export(loc))
        except ChainReadError as e:
            return None, [str(e)]
    for n, p in enumerate(parts):
        if not isinstance(p, dict) or p.get("sworn_export") != 1:
            return None, ["%s is not a version 1 Pledgemark export" % locations[n]]
        for key in ("commits", "records", "anchors"):
            if key in p and not isinstance(p[key], list):
                return None, ["%s: %r is not a list" % (locations[n], key)]
    scopes = [(p.get("scope") or {}).get("type") if isinstance(p.get("scope") or {}, dict) else None for p in parts]
    whole = [parts[i] for i in range(len(parts)) if scopes[i] in COMPLETE_SCOPES]  # (no zip(strict): Python 3.9)
    if not whole:
        return None, validate_export(parts[0]) if len(parts) == 1 else [
            "none of the files lists every registration and batch (scopes: %s)" % ", ".join(map(str, scopes))
        ]
    for p in whole:  # the file that claims to list everything must carry its own lists, none made up here
        problems = validate_export(p)
        if problems:
            return None, problems
    try:
        export = merge_exports(parts)
        export["scope"] = {"type": "all", "id": None}  # one part lists every registration and batch
    except Exception as e:
        return None, ["the export files could not be combined: %s" % e]
    problems = validate_export(export)
    return (None, problems) if problems else (export, [])


def run_chain_check(args):
    """The `--chain-scan` command. Exit 0 = all listed, 1 = on chain but not on site, 2 = could not run,
    3 = cannot tell. The address is the pinned mainnet one or --anchor-address, never the export's."""
    address = args.anchor_address or DEFAULT_ANCHOR_ADDRESS
    address_source = "given with --anchor-address" if args.anchor_address else "pinned in this checker"
    if args.anchor_address == DEFAULT_ANCHOR_ADDRESS:
        address_source = "pinned in this checker, also given with --anchor-address"
    pin = PINNED_START.get(address)
    start_signature = args.start_signature or (pin[0] if pin else None)
    start_time = args.history_start if args.history_start is not None else (pin[1] if pin else None)
    export, export_problems = _load_export(args.export)
    now = args.as_of if args.as_of is not None else int(time.time())
    kw = dict(
        grace_commit=args.grace_commit,
        grace_batch=args.grace_batch,
        page_size=args.page_size,
        progress=None if args.json else (lambda m: print(m, file=sys.stderr)),
        start_signature=start_signature,
        export_problems=export_problems,
        address_source=address_source,
        cluster=args.cluster,
    )
    try:
        if args.chain_file:
            with open(args.chain_file, "rb") as f:
                raw = f.read()
            source = FileChain(json.loads(raw.decode("utf-8")))
            # a saved history must claim the whole span: from the start of the address to the time judged.
            # Pinned or not, a file with no known start has coverage nobody can judge: chain_check says so.
            if start_time is not None:
                kw["covers"] = (start_time, now)
            digest = hashlib.sha256(raw).hexdigest()
            if args.chain_file_sha256:
                if digest == args.chain_file_sha256.lower():
                    kw["integrity"] = "file hash %s... matches the one given" % digest[:12]
                else:
                    kw["source_problems"] = [
                        "the saved history's hash is %s, not the %s given" % (digest, args.chain_file_sha256)
                    ]
            if args.expect_count is not None:
                kw["expect_count"] = args.expect_count
                kw["count_source"] = (
                    "the count given with --expect-count by whoever ran this check; it is only as good as where they got it"
                )
        else:
            urls = args.rpc or [DEFAULT_RPC["solana:mainnet"]]
            if len(set(urls)) != len(urls):
                print("the same RPC endpoint was given twice: that is one source, not two", file=sys.stderr)
                return 2
            source = RpcChain(urls[0], address)
            kw["primary_label"] = urls[0]
            kw["cross_sources"] = [(u, RpcChain(u, address), True) for u in urls[1:]]
        rep = chain_check(export, source, address, now, **kw)
    except Exception as e:
        print("cannot run the chain scan: %s" % e, file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(rep, indent=2))
    else:
        print(summary_text(rep))
    return rep["exit_code"]


# ---------------------------------------------------------------- command line


def main(argv=None):
    ap = argparse.ArgumentParser(description="Verify a Pledgemark record export.")
    ap.add_argument("export", nargs="+", help="path to an export .json (several files are checked as one record)")
    ap.add_argument("--offline", action="store_true", help="skip the on-chain checks")
    ap.add_argument(
        "--rpc",
        action="append",
        help="Solana RPC URL to read transactions from. Give it more than once with --chain-scan to compare the "
        "listing of several independent endpoints: they must agree on the set of signatures. With one endpoint, "
        "completeness relies on that one node.",
    )
    ap.add_argument("--pure", action="store_true", help="use only the built-in signature check, even if slower")
    ap.add_argument("--json", action="store_true", help="print the full result as JSON")
    ap.add_argument(
        "--chain-scan",
        action="store_true",
        help="read EVERY note the anchor address posted and report any registration or batch the export does not list",
    )
    ap.add_argument(
        "--anchor-address",
        help="with --chain-scan: the address to read (default: the mainnet one pinned in this file; never taken from the export)",
    )
    ap.add_argument(
        "--chain-file", help="with --chain-scan: a saved chain history (transactions.json) instead of an RPC"
    )
    ap.add_argument(
        "--chain-file-sha256",
        help="with --chain-file: the SHA-256 of the file. It helps only if it identifies a trusted COMPLETE capture "
        "made by someone independent; a hash of a file that was already missing entries proves nothing",
    )
    ap.add_argument(
        "--expect-count",
        type=int,
        help="with --chain-file: how many DISTINCT transactions the saved history must hold. It helps only if the "
        "count is trusted (say where it came from); repeated signatures are rejected, not counted",
    )
    ap.add_argument("--cluster", default="solana:mainnet", help="with --chain-scan: the cluster the export must be for")
    ap.add_argument(
        "--start-signature",
        help="with --chain-scan: the first transaction of the address (default: pinned for mainnet)",
    )
    ap.add_argument(
        "--history-start", type=int, help="with --chain-scan --chain-file: when the address's history starts (Unix s)"
    )
    ap.add_argument("--as-of", type=int, help="with --chain-scan: the time to judge at, Unix seconds (default: now)")
    ap.add_argument("--grace-commit", type=int, default=GRACE_COMMIT, help="seconds a new registration may be unlisted")
    ap.add_argument("--grace-batch", type=int, default=GRACE_BATCH, help="seconds a new batch may be unlisted")
    ap.add_argument("--page-size", type=int, default=SIGNATURE_PAGE, help="signatures per RPC page (max 1000)")
    ap.add_argument("-q", "--quiet", action="store_true", help="only print failures and the summary")
    args = ap.parse_args(argv)
    if args.chain_scan:
        return run_chain_check(args)
    parts = []
    for path in args.export:
        try:
            with open(path, encoding="utf-8") as f:
                parts.append(json.load(f))
        except Exception as e:
            print("cannot read %s: %s" % (path, e), file=sys.stderr)
            return 2
    export = merge_exports(parts)
    rep = verify_export(
        export,
        None if args.offline else make_fetcher(args.rpc[0] if args.rpc else None),
        None if args.pure else _library_verify(),
    )
    if args.json:
        print(json.dumps(rep.as_dict(), indent=2))
    else:
        for i in rep.items:
            if args.quiet and i["status"] != FAIL:
                continue
            print("%-8s  %-34s %-22s %s" % (i["status"], i["item"], i["check"], i["detail"]))
        print(
            "\n%s: %d checks passed, %d failed, %d skipped"
            % (rep.verdict, rep.count(PASS), rep.count(FAIL), rep.count(SKIP))
        )
        if rep.count(WITHHELD):
            print(
                "%d item(s) %s: their hashes are on-chain or signed and anchored, their text is not "
                "published, so it was not checked and is not verified." % (rep.count(WITHHELD), WITHHELD_TEXT)
            )
    return 0 if rep.ok else 1


if __name__ == "__main__":
    sys.exit(main())
