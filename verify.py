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
The format is specified in docs/CANONICAL.md. This file shares no code with the rest of Pledgemark.
"""

import argparse
import hashlib
import json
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


# ---------------------------------------------------------------- command line


def main(argv=None):
    ap = argparse.ArgumentParser(description="Verify a Pledgemark record export.")
    ap.add_argument("export", nargs="+", help="path to an export .json (several files are checked as one record)")
    ap.add_argument("--offline", action="store_true", help="skip the on-chain checks")
    ap.add_argument("--rpc", help="Solana RPC URL to read transactions from")
    ap.add_argument("--pure", action="store_true", help="use only the built-in signature check, even if slower")
    ap.add_argument("--json", action="store_true", help="print the full result as JSON")
    ap.add_argument("-q", "--quiet", action="store_true", help="only print failures and the summary")
    args = ap.parse_args(argv)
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
        export, None if args.offline else make_fetcher(args.rpc), None if args.pure else _library_verify()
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
