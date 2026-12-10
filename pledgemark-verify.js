/* Pledgemark in-browser verifier. One file, no dependencies, no build step. Read it: it is what decides
 * whether a page says VERIFIED.
 *
 * It recomputes, in your browser, from the record files the page links to:
 *   - every hash (SHA-256 of the canonical JSON, WebCrypto)
 *   - every operator signature (ed25519: WebCrypto where the browser has it, plain BigInt otherwise)
 *   - every Merkle proof up to its batch root (RFC 6962 / RFC 9162)
 *   - the memo, signer, success and block time of each transaction, read from a public Solana RPC
 *     (or your own: see the box at the bottom of every page)
 *
 * An item the operator publishes as a hash only (no text) is checked as far as a hash can be: the
 * memo on-chain carries it, or the operator signed it and it sits under an anchored root. Such an
 * item is shown as COMMITTED, TEXT WITHHELD. It is never called verified: nobody can read it.
 *
 * It shares no code with the Python verifier (verify.py); the two are checked against each other
 * in Pledgemark's tests. The format is in CANONICAL.md.
 */
(function (root) {
  "use strict";

  var MEMO_PROGRAM = "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr";
  var DEFAULT_RPC = {
    "solana:devnet": ["https://api.devnet.solana.com"],
    "solana:testnet": ["https://api.testnet.solana.com"],
    // The mainnet-beta public endpoint refuses browsers (HTTP 403), so it is the fallback.
    "solana:mainnet": ["https://solana-rpc.publicnode.com", "https://api.mainnet-beta.solana.com"],
  };
  // Milliseconds between lookups. The public devnet and testnet endpoints allow about ten
  // getTransaction calls per ten seconds (measured); asking faster only earns HTTP 429.
  var RPC_GAP = { "solana:devnet": 1100, "solana:testnet": 1100 };
  var PASS = "PASS", FAIL = "FAIL", SKIP = "SKIP";
  var WITHHELD = "WITHHELD", WITHHELD_TEXT = "COMMITTED, TEXT WITHHELD";
  var subtle = root.crypto && root.crypto.subtle;
  var enc = new TextEncoder();

  // ------------------------------------------------------------------ bytes

  function hex(bytes) {
    var s = "";
    for (var i = 0; i < bytes.length; i++) s += (bytes[i] < 16 ? "0" : "") + bytes[i].toString(16);
    return s;
  }

  function unhex(s) {
    if (typeof s !== "string" || s.length % 2 || /[^0-9a-f]/.test(s)) throw new Error("not lowercase hex");
    var out = new Uint8Array(s.length / 2);
    for (var i = 0; i < out.length; i++) out[i] = parseInt(s.substr(i * 2, 2), 16);
    return out;
  }

  function concat() {
    var n = 0, i;
    for (i = 0; i < arguments.length; i++) n += arguments[i].length;
    var out = new Uint8Array(n), at = 0;
    for (i = 0; i < arguments.length; i++) { out.set(arguments[i], at); at += arguments[i].length; }
    return out;
  }

  var B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  function b58decode(s) {
    var n = 0n, i;
    for (i = 0; i < s.length; i++) {
      var d = B58.indexOf(s[i]);
      if (d < 0) throw new Error("not base58");
      n = n * 58n + BigInt(d);
    }
    var body = [];
    while (n > 0n) { body.unshift(Number(n & 255n)); n >>= 8n; }
    for (i = 0; i < s.length && s[i] === "1"; i++) body.unshift(0);
    return new Uint8Array(body);
  }

  // ------------------------------------------------------------------ canonical JSON (CANONICAL.md 1)

  function canonical(o) {
    if (o === null) return "null";
    if (o === true) return "true";
    if (o === false) return "false";
    if (typeof o === "number") {
      if (!Number.isInteger(o) || Math.abs(o) > Number.MAX_SAFE_INTEGER) {
        throw new Error("a number that is not a safe integer is not allowed in a canonical record");
      }
      return String(o);
    }
    if (typeof o === "string") return JSON.stringify(o);
    if (Array.isArray(o)) return "[" + o.map(canonical).join(",") + "]";
    if (typeof o === "object") {
      // Array.prototype.sort compares UTF-16 code units, which is the order RFC 8785 asks for.
      return "{" + Object.keys(o).sort().map(function (k) {
        return JSON.stringify(k) + ":" + canonical(o[k]);
      }).join(",") + "}";
    }
    throw new Error("a " + typeof o + " is not allowed in a canonical record");
  }

  async function sha256(bytes) {
    return new Uint8Array(await subtle.digest("SHA-256", bytes));
  }

  async function recordHash(record) {
    return hex(await sha256(enc.encode(canonical(record))));
  }

  // ------------------------------------------------------------------ Merkle (RFC 6962 / 9162)

  var LEAF = new Uint8Array([0]), NODE = new Uint8Array([1]);

  async function merkleRoot(leaves) {
    if (!leaves.length) return sha256(new Uint8Array(0));
    var level = [];
    for (var i = 0; i < leaves.length; i++) level.push(await sha256(concat(LEAF, leaves[i])));
    async function sub(lo, hi) {
      if (hi - lo === 1) return level[lo];
      var k = 1;
      while (k * 2 < hi - lo) k *= 2;
      return sha256(concat(NODE, await sub(lo, lo + k), await sub(lo + k, hi)));
    }
    return sub(0, level.length);
  }

  async function merkleVerify(leaf, index, size, path, rootBytes) {
    if (!Number.isInteger(index) || !Number.isInteger(size) || index < 0 || index >= size) return false;
    var fn = index, sn = size - 1, r = await sha256(concat(LEAF, leaf));
    for (var i = 0; i < path.length; i++) {
      if (sn === 0) return false;
      if (fn % 2 === 1 || fn === sn) {
        r = await sha256(concat(NODE, path[i], r));
        if (fn % 2 === 0) {
          while (fn !== 0 && fn % 2 === 0) { fn = Math.floor(fn / 2); sn = Math.floor(sn / 2); }
        }
      } else {
        r = await sha256(concat(NODE, r, path[i]));
      }
      fn = Math.floor(fn / 2);
      sn = Math.floor(sn / 2);
    }
    return sn === 0 && hex(r) === hex(rootBytes);
  }

  // ------------------------------------------------------------------ ed25519 (RFC 8032), verify only

  var P = 2n ** 255n - 19n;
  var L = 2n ** 252n + 27742317777372353535851937790883648493n;
  function mod(a) { a %= P; return a < 0n ? a + P : a; }
  function powP(b, e) {
    var r = 1n;
    b = mod(b);
    while (e > 0n) { if (e & 1n) r = (r * b) % P; b = (b * b) % P; e >>= 1n; }
    return r;
  }
  var D = mod(-121665n * powP(121666n, P - 2n));
  var SQRT_M1 = powP(2n, (P - 1n) / 4n);

  function recoverX(y, sign) {
    if (y >= P) return null;
    var x2 = mod((y * y - 1n) * powP(D * y * y + 1n, P - 2n));
    if (x2 === 0n) return sign ? null : 0n;
    var x = powP(x2, (P + 3n) / 8n);
    if (mod(x * x - x2) !== 0n) x = mod(x * SQRT_M1);
    if (mod(x * x - x2) !== 0n) return null;
    if ((x & 1n) !== BigInt(sign)) x = P - x;
    return x;
  }

  var GY = mod(4n * powP(5n, P - 2n));
  var GX = recoverX(GY, 0);
  var G = [GX, GY, 1n, mod(GX * GY)];

  function add(a, b) {
    var A = mod((a[1] - a[0]) * (b[1] - b[0]));
    var B = mod((a[1] + a[0]) * (b[1] + b[0]));
    var C = mod(2n * a[3] * b[3] * D);
    var Dd = mod(2n * a[2] * b[2]);
    var E = B - A, F = Dd - C, Gg = Dd + C, H = B + A;
    return [mod(E * F), mod(Gg * H), mod(F * Gg), mod(E * H)];
  }

  function mul2(s, h, pt) { // s*G + h*pt, one doubling per bit
    var both = add(G, pt), q = [0n, 1n, 1n, 0n];
    var bits = Math.max(s.toString(2).length, h.toString(2).length);
    for (var i = bits - 1; i >= 0; i--) {
      q = add(q, q);
      var bs = (s >> BigInt(i)) & 1n, bh = (h >> BigInt(i)) & 1n;
      if (bs && bh) q = add(q, both);
      else if (bs) q = add(q, G);
      else if (bh) q = add(q, pt);
    }
    return q;
  }

  function leInt(bytes) {
    var n = 0n;
    for (var i = bytes.length - 1; i >= 0; i--) n = (n << 8n) | BigInt(bytes[i]);
    return n;
  }

  function decompress(bytes) {
    if (bytes.length !== 32) return null;
    var y = leInt(bytes);
    var sign = Number(y >> 255n);
    y &= (1n << 255n) - 1n;
    var x = recoverX(y, sign);
    return x === null ? null : [x, y, 1n, mod(x * y)];
  }

  async function ed25519VerifyPure(pub, msg, sig) {
    if (pub.length !== 32 || sig.length !== 64) return false;
    var A = decompress(pub), R = decompress(sig.subarray(0, 32));
    if (!A || !R) return false;
    var s = leInt(sig.subarray(32));
    if (s >= L) return false;
    var digest = new Uint8Array(await subtle.digest("SHA-512", concat(sig.subarray(0, 32), pub, msg)));
    var h = leInt(digest) % L;
    var negA = [P - A[0], A[1], 1n, mod((P - A[0]) * A[1])]; // s*G == R + h*A  <=>  s*G + h*(-A) == R
    var left = mul2(s, h, negA);
    return mod(left[0] * R[2] - R[0] * left[2]) === 0n && mod(left[1] * R[2] - R[1] * left[2]) === 0n;
  }

  var nativeKeys = {}, nativeOk = null; // null = not tried yet

  async function ed25519Verify(pub, msg, sig, forcePure) {
    if (forcePure || nativeOk === false) return ed25519VerifyPure(pub, msg, sig);
    try {
      var id = hex(pub);
      if (!nativeKeys[id]) nativeKeys[id] = await subtle.importKey("raw", pub, { name: "Ed25519" }, false, ["verify"]);
      var ok = await subtle.verify({ name: "Ed25519" }, nativeKeys[id], sig, msg);
      nativeOk = true;
      return ok;
    } catch (e) {
      if (nativeOk === null) nativeOk = false; // this browser has no Ed25519 in WebCrypto
      return ed25519VerifyPure(pub, msg, sig);
    }
  }

  // ------------------------------------------------------------------ reading the chain

  function sleep(ms) { return new Promise(function (r) { setTimeout(r, ms); }); }

  function parseTx(res) {
    var msg = res.transaction.message;
    return {
      memos: (msg.instructions || []).filter(function (ix) {
        return ix.programId === MEMO_PROGRAM && typeof ix.parsed === "string";
      }).map(function (ix) { return ix.parsed; }),
      signers: (msg.accountKeys || []).filter(function (k) { return k.signer; }).map(function (k) { return k.pubkey; }),
      block_time: res.blockTime === undefined ? null : res.blockTime,
      ok: !res.meta || res.meta.err === null || res.meta.err === undefined,
    };
  }

  /* makeFetcher({rpcs: {chain: [url, ...]}, cache: Storage-like, gaps: {chain: ms between requests}})
   * returns fetchTx(chain, tx) -> {memos, signers, block_time, ok} | null (no RPC knows the transaction).
   * It throws {skip: true} for a chain that cannot be read and an Error when every RPC kept failing. */
  function makeFetcher(opts) {
    opts = opts || {};
    var rpcs = opts.rpcs || {}, cache = opts.cache || null, gaps = opts.gaps || {};
    var last = 0, queue = Promise.resolve();

    function throttled(fn, gap) { // one request at a time, spaced out
      var run = queue.then(async function () {
        var wait = last + gap - Date.now();
        if (wait > 0) await sleep(wait);
        last = Date.now();
        return fn();
      });
      queue = run.catch(function () {});
      return run;
    }

    async function ask(url, tx) {
      var r = await fetch(url, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0", id: 1, method: "getTransaction",
          params: [tx, { encoding: "jsonParsed", commitment: "confirmed", maxSupportedTransactionVersion: 0 }],
        }),
      });
      if (!r.ok) throw new Error("HTTP " + r.status);
      var out = await r.json();
      if (out.error) throw new Error(String(out.error.message || out.error));
      return out.result ? parseTx(out.result) : null;
    }

    return async function fetchTx(chain, tx) {
      if (chain.indexOf("dryrun:") === 0) throw { skip: true, message: "a dry run was never posted to any chain" };
      var urls = rpcs[chain] || DEFAULT_RPC[chain];
      if (chain.indexOf("solana:") !== 0 || !urls || !urls.length) {
        throw { skip: true, message: "this page cannot read chain " + chain };
      }
      var key = "pm:tx:" + chain + ":" + tx;
      if (cache) {
        try {
          var hit = cache.getItem(key);
          if (hit) return JSON.parse(hit);
        } catch (e) { /* a full or blocked cache only costs time */ }
      }
      var gap = gaps[chain] !== undefined ? gaps[chain] : RPC_GAP[chain] !== undefined ? RPC_GAP[chain] : 120;
      var lastErr = null, sawNull = false;
      for (var round = 0; round < 5; round++) {
        lastErr = null;
        for (var i = 0; i < urls.length; i++) {
          try {
            var got = await throttled(ask.bind(null, urls[i], tx), gap);
            if (got) {
              // A confirmed transaction never changes: remember it, in this browser only.
              if (cache && got.ok) { try { cache.setItem(key, JSON.stringify(got)); } catch (e) { /* full */ } }
              return got;
            }
            sawNull = true; // this RPC does not have it; another one may keep longer history
          } catch (e) {
            lastErr = e;
          }
        }
        // "not found" is only believed when every RPC says so twice: a node can lag behind.
        if (sawNull && !lastErr && round >= 1) return null;
        if (round < 4) await sleep(Math.min(1500 * Math.pow(2, round), 12000));
      }
      if (sawNull) return null;
      throw new Error("RPC failed: " + (lastErr && lastErr.message));
    };
  }

  // ------------------------------------------------------------------ the checks (mirror of verify.py)

  function Report() { this.items = []; this.published = 0; }
  Report.prototype.withhold = function (item, check, detail) {
    this.items.push({ item: item, check: check, status: WITHHELD, detail: detail });
  };
  Report.prototype.add = function (item, check, ok, detail) {
    this.items.push({ item: item, check: check, status: ok === null ? SKIP : ok ? PASS : FAIL, detail: detail || "" });
    return ok;
  };
  Report.prototype.count = function (status) {
    return this.items.filter(function (i) { return i.status === status; }).length;
  };
  Report.prototype.isOk = function () { return this.count(FAIL) === 0 && this.count(PASS) > 0; };
  Report.prototype.itemStatus = function (item) {
    var mine = this.items.filter(function (i) { return i.item === item; }).map(function (i) { return i.status; });
    if (!mine.length || mine.indexOf(FAIL) >= 0) return FAIL;
    if (mine.indexOf(SKIP) >= 0) return SKIP;
    return mine.indexOf(WITHHELD) >= 0 ? WITHHELD : PASS;
  };
  Report.prototype.verdict = function () {
    if (!this.isOk()) return "NOT VERIFIED";
    return this.count(WITHHELD) && !this.published ? WITHHELD_TEXT : "VERIFIED";
  };
  Report.prototype.failures = function () {
    return this.items.filter(function (i) { return i.status === FAIL; });
  };
  Report.prototype.asObject = function () {
    return { ok: this.isOk(), verdict: this.verdict(), passed: this.count(PASS), failed: this.count(FAIL),
      skipped: this.count(SKIP), withheld: this.count(WITHHELD), items: this.items };
  };

  function utc(t) {
    return t ? new Date(t * 1000).toISOString().slice(0, 19).replace("T", " ") + " UTC" : "unknown time";
  }

  function recItem(rec) {
    return rec.kind + ":" + rec.source_id + " rev " + rec.rev + " (seq " + rec.seq + ")";
  }
  // The same for an entry of "records", which may be withheld: then it has no record, only its hash.
  function entryItem(r) { return r.withheld ? "withheld record (seq " + r.seq + ")" : recItem(r.record || {}); }
  function entrySeq(r) { return r.withheld ? r.seq : (r.record || {}).seq; }
  function isHash(h) { return typeof h === "string" && /^[0-9a-f]{64}$/.test(h); }
  async function leafOf(r) {
    if (!r.withheld) return recordHash(r.record);
    if (!isHash(r.hash)) throw new Error("a withheld record without a hash");
    return r.hash;
  }

  async function checkReceipts(rep, item, memo, receipts, fetchTx, onTx) {
    if (!fetchTx) { rep.add(item, "on-chain", null, "offline: not checked"); return; }
    if (!receipts || !receipts.length) { rep.add(item, "on-chain", false, "no transaction: this was never posted"); return; }
    for (var i = 0; i < receipts.length; i++) {
      var r = receipts[i], label = "on-chain " + r.chain, got;
      try {
        got = await fetchTx(r.chain, r.tx);
      } catch (e) {
        if (e && e.skip) rep.add(item, label, null, e.message);
        else rep.add(item, label, false, "could not read the chain: " + (e && e.message));
        if (onTx) onTx();
        continue;
      }
      if (onTx) onTx();
      if (got === null) rep.add(item, label, false, "transaction " + r.tx + " not found");
      else if (!got.ok) rep.add(item, label, false, "transaction " + r.tx + " failed on-chain");
      else if (got.memos.indexOf(memo) < 0) rep.add(item, label, false, "transaction " + r.tx + " does not carry this memo");
      else if (got.signers.indexOf(r.address) < 0) rep.add(item, label, false, "transaction " + r.tx + " was not signed by " + r.address);
      else if (r.block_time !== null && r.block_time !== undefined && got.block_time !== null && r.block_time !== got.block_time) {
        // Stricter than verify.py: the times printed on the page come from the receipt.
        rep.add(item, label, false, "the record says block time " + r.block_time + ", the chain says " + got.block_time);
      } else rep.add(item, label, true, r.tx + " at " + utc(got.block_time));
    }
  }

  /* verifyExport(export, {fetchTx, onTx, pure}) -> Report. fetchTx null = offline (on-chain checks skipped). */
  async function verifyExport(exp, opts) {
    opts = opts || {};
    var fetchTx = opts.fetchTx || null, onTx = opts.onTx || null;
    var rep = new Report(), i, item, h, want;
    if (!exp || exp.sworn_export !== 1) {
      rep.add("export", "format", false, "not a version 1 Pledgemark export");
      return rep;
    }
    var pub;
    try { pub = b58decode(exp.operator_pubkey || ""); } catch (e) { pub = new Uint8Array(0); }

    // ---- operator identity: the signing key and the anchor address vouch for each other
    var op = exp.operator;
    if (op) {
      for (i = 0; i < (op.anchors || []).length; i++) {
        var oa = op.anchors[i];
        item = "operator:" + oa.address;
        rep.add(item, "key", op.pubkey === exp.operator_pubkey, "the key that signs the log");
        want = "sworn:1:operator:" + op.pubkey + ":" + oa.sig;
        var opOk = false;
        try {
          opOk = await ed25519Verify(b58decode(op.pubkey || ""), enc.encode("sworn:1:operator:" + op.pubkey + ":" + oa.address), unhex(oa.sig || ""), opts.pure);
        } catch (e) { opOk = false; }
        rep.add(item, "signature", opOk && oa.memo === want, "the operator key accepts this address");
        var mine = (oa.receipts || []).filter(function (r) { return r.address === oa.address; });
        await checkReceipts(rep, item, want, mine, fetchTx, onTx);
      }
    }

    // ---- commits
    var commits = exp.commits || [];
    for (i = 0; i < commits.length; i++) {
      var c = commits[i];
      item = "commit:" + c.experiment_id;
      if (c.withheld) {
        // No text to hash: the memo must name this id and this hash, and be on-chain from the stated address.
        h = c.hash;
        want = "sworn:1:commit:" + c.kind + ":" + c.experiment_id + ":" + h;
        rep.add(item, "memo", isHash(h) && c.memo === want, "memo names this id and hash");
        await checkReceipts(rep, item, want, c.receipts || [], fetchTx, onTx);
        rep.withhold(item, "text", WITHHELD_TEXT + ": the hash is committed, the text it covers is not published");
        continue;
      }
      rep.published++;
      try { h = await recordHash(c.record); } catch (e) { rep.add(item, "hash", false, "record is not canonical: " + e.message); continue; }
      rep.add(item, "hash", h === c.hash, "sha256 " + h);
      var recId = c.record && c.record.experiment ? c.record.experiment.id : undefined;
      want = "sworn:1:commit:" + c.kind + ":" + recId + ":" + h;
      rep.add(item, "memo", c.memo === want && recId === c.experiment_id, "memo names this id and hash");
      await checkReceipts(rep, item, want, c.receipts || [], fetchTx, onTx);
    }

    // ---- anchors
    var anchors = {}, recs = exp.records || [], byBatch = {};
    recs.forEach(function (r) {
      if (r.anchor) (byBatch[r.anchor.batch] = byBatch[r.anchor.batch] || []).push(r);
    });
    var list = exp.anchors || [];
    for (i = 0; i < list.length; i++) {
      var a = list[i];
      item = "anchor:" + a.batch;
      anchors[a.batch] = a;
      want = "sworn:1:anchor:" + a.batch + ":" + a.first_seq + "-" + a.last_seq + ":" + a.root;
      rep.add(item, "memo", a.memo === want && a.size === a.last_seq - a.first_seq + 1, "memo names this batch, range and root");
      var members = byBatch[a.batch] || [];
      if (members.length === a.size) {
        try {
          var sorted = members.slice().sort(function (x, y) { return x.anchor.index - y.anchor.index; });
          var leaves = [];
          for (var m = 0; m < sorted.length; m++) leaves.push(unhex(await leafOf(sorted[m])));
          rep.add(item, "root", hex(await merkleRoot(leaves)) === a.root, "recomputed from all " + leaves.length + " records");
        } catch (e) { rep.add(item, "root", false, "could not recompute: " + e.message); }
      }
      await checkReceipts(rep, item, want, a.receipts || [], fetchTx, onTx);
    }
    var ordered = list.slice().sort(function (x, y) { return (x.batch || 0) - (y.batch || 0); });
    for (i = 1; i < ordered.length; i++) {
      if (ordered[i].batch === ordered[i - 1].batch + 1) {
        rep.add("anchor:" + ordered[i].batch, "continuity", ordered[i].first_seq === ordered[i - 1].last_seq + 1, "starts where batch " + ordered[i - 1].batch + " ended");
      }
    }

    // ---- log records
    var hashes = {};
    for (i = 0; i < recs.length; i++) {
      var r = recs[i], seq = entrySeq(r);
      item = entryItem(r);
      if (r.withheld) {
        // No body to hash. The signature is over the hash and the Merkle proof starts from it, so both
        // are still checked; so is the next record's link back to this hash.
        h = r.hash;
        if (!rep.add(item, "hash", isHash(h), "published hash " + h)) continue;
        rep.withhold(item, "body", WITHHELD_TEXT + ": signed and anchored by its hash, the record is not published");
      } else {
        rep.published++;
        try { h = await recordHash(r.record || {}); } catch (e) { rep.add(item, "hash", false, "record is not canonical: " + e.message); continue; }
        rep.add(item, "hash", h === r.hash, "sha256 " + h);
      }
      hashes[seq] = h;
      var sigOk = false;
      try { sigOk = await ed25519Verify(pub, enc.encode("sworn:1:log:" + h), unhex(r.sig || ""), opts.pure); } catch (e) { sigOk = false; }
      rep.add(item, "signature", sigOk, "operator " + exp.operator_pubkey);
      var an = r.anchor;
      if (!an) { rep.add(item, "anchored", null, "pending: logged and signed, not yet in an anchored batch"); continue; }
      var batch = anchors[an.batch];
      if (!batch) { rep.add(item, "anchored", false, "batch " + an.batch + " is missing from the export"); continue; }
      var proofOk = false;
      try {
        proofOk = batch.first_seq + an.index === seq &&
          await merkleVerify(unhex(h), an.index, batch.size, an.proof.map(unhex), unhex(batch.root));
      } catch (e) { proofOk = false; }
      rep.add(item, "anchored", proofOk, "Merkle proof to batch " + an.batch + " root");
    }
    recs.forEach(function (r) {
      if (r.withheld) return; // its own `prev` is in the body that is not published
      var rec = r.record || {}, seq = rec.seq;
      if (Number.isInteger(seq) && hashes[seq - 1] !== undefined && hashes[seq] !== undefined) {
        rep.add(recItem(rec), "chain", rec.prev === hashes[seq - 1], "links to the record before it");
      }
    });
    // ---- a full export must hold the whole log
    if (exp.scope && exp.scope.type === "all" && recs.length) {
      var seqs = recs.map(function (r) { return entrySeq(r) || 0; }).sort(function (x, y) { return x - y; });
      var whole = seqs.every(function (s, k) { return s === k + 1; });
      rep.add("log", "complete", whole, "entries 1 to " + seqs.length + ", none missing");
      ordered.forEach(function (a) {
        var n = (byBatch[a.batch] || []).length;
        if (n !== a.size) rep.add("anchor:" + a.batch, "complete", false, n + " of " + a.size + " records present");
      });
    }
    if (!commits.length && !recs.length && !list.length) rep.add("export", "content", false, "the export holds nothing to verify");
    return rep;
  }

  /* The state of one log record, as the pages show it: "verified" (hash, signature and proof hold and
   * its batch is on-chain), "pending" (signed, waiting for the next anchor), "dry" (consistent, but
   * the batch was never posted), "withheld" (its hash is signed and anchored on-chain; its body is not
   * published, so it is not verified), or "failed". */
  function recordState(rep, r) {
    var name = entryItem(r);
    var mine = rep.items.filter(function (i) { return i.item === name; });
    if (!mine.length || mine.some(function (i) { return i.status === FAIL; })) return "failed";
    if (!r.anchor) return "pending";
    var st = rep.itemStatus("anchor:" + r.anchor.batch);
    return st === PASS ? (r.withheld ? "withheld" : "verified") : st === SKIP ? "dry" : "failed";
  }

  var Pledgemark = {
    canonical: canonical, recordHash: recordHash, merkleRoot: merkleRoot, merkleVerify: merkleVerify,
    ed25519Verify: ed25519Verify, b58decode: b58decode, hex: hex, unhex: unhex, makeFetcher: makeFetcher,
    verifyExport: verifyExport, recordState: recordState, recItem: recItem, entryItem: entryItem, parseTx: parseTx,
    PASS: PASS, FAIL: FAIL, SKIP: SKIP, WITHHELD: WITHHELD, WITHHELD_TEXT: WITHHELD_TEXT, DEFAULT_RPC: DEFAULT_RPC,
  };
  if (typeof module !== "undefined" && module.exports) module.exports = Pledgemark;
  root.Pledgemark = Pledgemark;

  // ====================================================================================== the page
  // Everything below only draws what the checks above found. A page carries its settings in
  // <script id="pm-config" type="application/json">: the record file to check, the paged groups
  // of log records, the RPCs to try, and any problem the build knew of that a browser cannot see.

  if (typeof document === "undefined") return;

  var LATE_S = 900; // logged this long after it happened = "logged late"
  var $ = function (id) { return document.getElementById(id); };

  function el(tag, attrs, kids) {
    var e = document.createElement(tag);
    Object.keys(attrs || {}).forEach(function (k) {
      if (k === "text") e.textContent = attrs[k]; else e.setAttribute(k, attrs[k]);
    });
    (kids || []).forEach(function (k) { e.appendChild(typeof k === "string" ? document.createTextNode(k) : k); });
    return e;
  }

  function tag(text, cls) { return el("span", { class: "tag " + (cls || ""), text: text }); }
  function when(s) { return s ? s.slice(0, 19).replace("T", " ") + " UTC" : "—"; }
  function short(h, n) { return h.length <= 2 * n + 1 ? h : h.slice(0, n) + "…" + h.slice(-n); }
  function num(s, places) {
    if (s === null || s === undefined) return "—";
    var v = Number(s);
    return isNaN(v) ? String(s) : v.toLocaleString("en-US", { minimumFractionDigits: places, maximumFractionDigits: places });
  }
  function lagText(sec) {
    sec = Math.abs(sec);
    if (sec < 120) return sec.toFixed(0) + " seconds";
    if (sec < 7200) return (sec / 60).toFixed(0) + " minutes";
    if (sec < 172800) return (sec / 3600).toFixed(1) + " hours";
    return (sec / 86400).toFixed(1) + " days";
  }
  function eventTime(rec) {
    var b = rec.body;
    return rec.kind === "fill" ? b.t : rec.kind === "order" ? b.updated_at : b.closed_at || b.opened_at;
  }
  function lateBy(rec) { return (Date.parse(rec.logged_at) - Date.parse(eventTime(rec))) / 1000; }

  function stateTag(state) {
    return state === "verified" ? tag("verified", "ok") : state === "pending" ? tag("pending anchor", "warn")
      : state === "dry" ? tag("dry run", "warn") : state === "withheld" ? tag("committed, body withheld", "warn") : tag("failed", "bad");
  }

  function rowFor(r, state, up) {
    if (r.withheld) { // only what is published: its place in the log, its batch and its hash
      return el("tr", {}, [
        el("td", { text: "—" }), el("td", {}, ["Log entry " + r.seq, el("br"), el("span", { class: "sub", text: "body withheld by the operator" })]),
        el("td", { class: "n", text: "—" }), el("td", { class: "n", text: "—" }), el("td", { text: "—" }),
        el("td", { class: "n" }, r.anchor ? [el("a", { href: up + "anchors.html#b" + r.anchor.batch, text: "#" + r.anchor.batch })] : ["—"]),
        el("td", {}, [stateTag(state)]), el("td", { class: "h", title: r.hash, text: short(r.hash, 6) }),
      ]);
    }
    var rec = r.record, b = rec.body, what = [], amount, pnl, t;
    if (rec.kind === "fill") {
      t = b.t;
      what = [b.side + " " + (b.symbol || short(b.mint, 4)) + " @ " + num(b.fill_px, 6), el("br"), el("span", { class: "sub", text: "fill · " + b.mode })];
      amount = num(b.size_usd, 2) + " USD"; pnl = num(b.pnl_usd, 2);
    } else if (rec.kind === "order") {
      t = b.created_at;
      what = [b.side + " order · " + b.status, el("br"), el("span", { class: "sub", text: (b.error || b.error_class || "order · " + b.mode) })];
      amount = num(b.size_usd, 2) + " USD"; pnl = "—";
    } else {
      t = b.opened_at;
      what = [(b.side || "") + " " + (b.instrument || ""), el("br"),
        b.closed_at ? el("span", { class: "sub", text: "closed " + when(b.closed_at) + (b.exit_reason ? " · " + b.exit_reason : "") }) : tag("open")];
      amount = num(b.stake, 2) + " " + (b.unit || ""); pnl = num(b.pnl, 4);
    }
    var lag = lateBy(rec);
    var logged = el("td", {}, [when(rec.logged_at)]);
    if (lag > LATE_S) { logged.appendChild(el("br")); logged.appendChild(tag("logged late", "warn")); logged.title = lagText(lag) + " after the event"; }
    var status = el("td", {}, [stateTag(state)]);
    if (rec.rev > 1) { status.appendChild(document.createTextNode(" ")); status.appendChild(tag("rev " + rec.rev, "warn")); }
    var batch = el("td", { class: "n" }, r.anchor ? [el("a", { href: up + "anchors.html#b" + r.anchor.batch, text: "#" + r.anchor.batch })] : ["—"]);
    return el("tr", {}, [
      el("td", { text: when(t) }), el("td", {}, what), el("td", { class: "n", text: amount }), el("td", { class: "n", text: pnl }),
      logged, batch, status, el("td", { class: "h", title: r.hash, text: short(r.hash, 6) }),
    ]);
  }

  function betSummary(recs) { // the latest version of each bet, totals per unit
    var latest = {};
    recs.forEach(function (r) { if (!r.withheld && r.record.kind === "paper_bet") latest[r.record.source_id] = r; });
    var ids = Object.keys(latest), open = 0, totals = {};
    ids.forEach(function (id) {
      var b = latest[id].record.body;
      if (!b.closed_at) { open++; return; }
      if (b.pnl === null) return;
      var t = totals[b.unit || "?"] = totals[b.unit || "?"] || [0, 0, 0, 0];
      t[0]++; t[1] += Number(b.pnl) > 0 ? 1 : 0; t[2] += Number(b.pnl); t[3] += Number(b.stake || 0);
    });
    var parts = Object.keys(totals).sort().map(function (u) {
      var t = totals[u];
      return t[0] + " closed in " + u + ": " + t[1] + " won, P&L " + (t[2] >= 0 ? "+" : "") + Number(t[2].toPrecision(4)).toLocaleString("en-US") +
        " " + u + " on " + Number(t[3].toPrecision(4)).toLocaleString("en-US") + " staked";
    });
    return ids.length + " bets, " + open + " still open. " + (parts.join("; ") || "None closed yet.");
  }

  async function boot() {
    var cfgEl = $("pm-config"), banner = $("pm-banner");
    if (!cfgEl || !banner) return;
    var cfg = JSON.parse(cfgEl.textContent), up = cfg.up || "";
    var store = null;
    try { store = root.localStorage; store.getItem("pm:probe"); } catch (e) { store = null; }

    // the reader's own RPC, if they set one, goes first
    var rpcs = {}, gaps = {};
    Object.keys(cfg.rpcs || {}).forEach(function (chain) {
      var mine = store && store.getItem("pm:rpc:" + chain);
      rpcs[chain] = (mine ? [mine] : []).concat(cfg.rpcs[chain]);
      if (mine) gaps[chain] = 120; // the reader's own RPC is not held to the public endpoints' pace
      else if (cfg.gaps && cfg.gaps[chain] !== undefined) gaps[chain] = cfg.gaps[chain];
    });
    var fetchTx = makeFetcher({ rpcs: rpcs, cache: store, gaps: gaps });
    var slow = Object.keys(rpcs).some(function (c) { return (gaps[c] !== undefined ? gaps[c] : RPC_GAP[c] || 0) >= 1000; });
    var txDone = 0;
    var state = { main: null, mainExp: null, groups: [], checkedAll: false };

    function setBanner(kind, title, text, reasons) {
      banner.className = "card " + (kind === "ok" ? "verdict ok" : kind === "bad" ? "verdict bad" : kind === "dry" ? "note" : "verdict");
      banner.textContent = "";
      banner.appendChild(el("b", { text: title }));
      banner.appendChild(el("br"));
      banner.appendChild(document.createTextNode(text));
      if (reasons && reasons.length) banner.appendChild(el("ul", {}, reasons.map(function (r) { return el("li", { text: r }); })));
    }

    function progress(text) { setBanner("", "CHECKING…", text); }

    function render() {
      var reasons = (cfg.problems || []).slice(), dry = false, skipped = 0;
      var rep = state.main;
      if (rep) {
        rep.failures().slice(0, 8).forEach(function (f) { reasons.push(f.item + ": " + f.check + " failed (" + f.detail + ")"); });
        if (rep.failures().length > 8) reasons.push((rep.failures().length - 8) + " more checks failed");
        rep.items.forEach(function (i) {
          if (i.status === SKIP && i.check.indexOf("on-chain") === 0) { skipped++; if (i.detail.indexOf("dry run") >= 0) dry = true; }
        });
      }
      var shown = 0, verified = 0, pending = 0, failed = 0, total = 0, held = 0;
      state.groups.forEach(function (g) {
        total += g.cfg.records;
        Object.keys(g.states).forEach(function (seq) {
          shown++;
          var s = g.states[seq];
          if (s === "verified") verified++; else if (s === "pending") pending++; else if (s === "withheld") held++;
          else if (s === "dry") { verified++; dry = true; } else failed++;
        });
        (g.errors || []).forEach(function (e) { reasons.push(e); });
      });
      if (failed) reasons.push(failed + " of " + shown + " log records checked here failed verification");
      var parts = [];
      var allCommits = state.mainExp ? (state.mainExp.commits || []) : [];
      var heldCommits = allCommits.filter(function (c) { return c.withheld; }).length;
      var nCommits = allCommits.length - heldCommits;
      var nAnchors = state.mainExp ? (state.mainExp.anchors || []).length : 0;
      if (nCommits) parts.push(nCommits + " rule commit" + (nCommits === 1 ? "" : "s"));
      // Withheld items are counted in the open, and apart: their hashes check out, their text was not read.
      var heldParts = [];
      if (heldCommits) heldParts.push(heldCommits + " rule commit" + (heldCommits === 1 ? "" : "s") + " on-chain with the text withheld");
      if (held) heldParts.push(held + " log record" + (held === 1 ? "" : "s") + " signed and anchored with the body withheld");
      var heldNote = heldParts.length ? " Not verified, because the operator has not published them: " + heldParts.join("; ") + "." : "";
      if (nAnchors && cfg.page !== "group") parts.push(nAnchors + " anchor batch" + (nAnchors === 1 ? "" : "es"));
      if (state.mainExp && state.mainExp.operator) parts.push("the operator key");
      if (total) {
        if (shown - held > 0 || !held) {
          parts.push(verified + " of " + (shown - held) + " log records " + (state.checkedAll ? "" : "loaded here ") + "anchored and checked" +
            (pending ? ", " + pending + " signed and waiting for the next anchor" : ""));
        }
      }
      // Is there anything on this page whose text or body was actually read and checked?
      var readable = nCommits + verified + pending + (cfg.page === "experiment" || cfg.page === "group" ? 0 : nAnchors);
      var head = parts.join("; ") || "nothing to verify yet";
      var at = new Date().toISOString().slice(0, 19).replace("T", " ") + " UTC";
      var more = total > shown ? " " + (total - shown) + " more records are on other pages of the tables below: use “Check every record”." : "";
      if (reasons.length) setBanner("bad", "NOT VERIFIED", head + ".", reasons);
      else if (dry) {
        setBanner("dry", "DRY RUN: CONSISTENT, NOT ON-CHAIN", head + ". Hashes, signatures and Merkle proofs check out against each " +
          "other, but nothing here was posted to any chain, so this is not a verified record.");
      } else if (skipped) setBanner("bad", "NOT VERIFIED", head + ".", [skipped + " on-chain checks could not be run"]);
      else if (!readable && heldParts.length) {
        setBanner("dry", WITHHELD_TEXT, heldParts.join("; ") + ". The operator has not published the text, so this page verifies " +
          "nothing about what it says: only that these hashes were fixed on-chain at the times shown and have not changed since. " +
          "If the text is published later it must hash to the same value. Checked in your browser " + at + ", transactions read from " +
          rpcNames() + "." + more);
      } else setBanner("ok", "VERIFIED", head + ". Recomputed in your browser " + at + ", transactions read from " + rpcNames() + "." + heldNote + more);
    }

    function rpcNames() {
      var names = [];
      Object.keys(rpcs).forEach(function (c) { if (rpcs[c][0]) names.push(rpcs[c][0].replace(/^https?:\/\//, "").split("/")[0]); });
      return names.join(", ") || "the chain";
    }

    function paint(rep, exp) { // per-item tags and the committed text, straight from the checked record
      document.querySelectorAll("[data-pm-item]").forEach(function (node) {
        var st = rep.itemStatus(node.getAttribute("data-pm-item"));
        var drift = node.hasAttribute("data-pm-drift");
        node.textContent = "";
        node.appendChild(st === PASS && !drift ? tag("verified", "ok") : st === WITHHELD && !drift ? tag("committed, text withheld", "warn")
          : st === SKIP && !drift ? tag("not on-chain", "warn") : tag("not verified", "bad"));
      });
      (exp.commits || []).forEach(function (c) {
        if (c.withheld || rep.itemStatus("commit:" + c.experiment_id) === FAIL) return;
        var x = c.record.experiment;
        var values = {
          hash: c.hash, memo: c.memo, hypothesis: x.hypothesis, rule: x.rule, benchmark: x.benchmark,
          data: JSON.stringify(x.data), variants: String(x.variants), registered_at: when(x.registered_at),
        };
        document.querySelectorAll('[data-pm-commit="' + c.experiment_id.replace(/"/g, '\\"') + '"] [data-f]').forEach(function (node) {
          var v = values[node.getAttribute("data-f")];
          if (v !== undefined) node.textContent = v;
        });
      });
      var stat = { commits: (exp.commits || []).length, anchors: (exp.anchors || []).length,
        withheld: (exp.commits || []).filter(function (c) { return c.withheld; }).length,
        anchored: (exp.anchors || []).reduce(function (n, a) { return n + a.size; }, 0) };
      document.querySelectorAll("[data-pm-stat]").forEach(function (node) {
        var v = stat[node.getAttribute("data-pm-stat")];
        if (v !== undefined) node.textContent = v.toLocaleString("en-US");
      });
    }

    async function load(url) {
      var r = await fetch(url, { cache: "no-cache" });
      if (!r.ok) throw new Error("could not load " + url + " (HTTP " + r.status + ")");
      return r.json();
    }

    // ---- paged groups of log records
    function chunkUrl(g, n) { return up + g.cfg.dir + "/" + String(n).padStart(4, "0") + ".json"; }

    async function checkChunk(g, n) {
      var exp = await load(chunkUrl(g, n));
      var rep = await verifyExport(exp, { fetchTx: fetchTx });
      (exp.records || []).forEach(function (r) { g.states[entrySeq(r)] = recordState(rep, r); });
      (exp.anchors || []).forEach(function (a) {
        var st = rep.itemStatus("anchor:" + a.batch);
        document.querySelectorAll('[data-pm-batch="' + a.batch + '"]').forEach(function (node) {
          if (node.getAttribute("data-state") === FAIL) return; // one failure on any page of records sticks
          node.setAttribute("data-state", st);
          node.textContent = "";
          node.appendChild(st === PASS ? tag("verified", "ok") : st === SKIP ? tag("not on-chain", "warn") : tag("not verified", "bad"));
        });
      });
      rep.failures().filter(function (f) { return f.item.indexOf("anchor:") === 0 || f.item.indexOf("operator:") === 0 || f.item === "export"; })
        .forEach(function (f) { var m = f.item + ": " + f.check + " failed (" + f.detail + ")"; if (g.errors.indexOf(m) < 0) g.errors.push(m); });
      return { exp: exp, rep: rep };
    }

    async function showChunk(g, n) {
      g.page = n;
      g.info.textContent = "Loading and checking…";
      var got;
      try { got = await checkChunk(g, n); } catch (e) {
        g.errors.push(String(e.message || e));
        g.info.textContent = "Could not load this page of records.";
        render();
        return;
      }
      g.body.textContent = "";
      got.exp.records.slice().reverse().forEach(function (r) { g.body.appendChild(rowFor(r, g.states[entrySeq(r)], up)); });
      var first = got.exp.records.length ? entrySeq(got.exp.records[0]) : 0;
      var last = got.exp.records.length ? entrySeq(got.exp.records[got.exp.records.length - 1]) : 0;
      g.info.textContent = "Page " + (g.cfg.chunks - n + 1) + " of " + g.cfg.chunks + " (newest first): log entries " + first +
        " to " + last + ", " + got.exp.records.length + " of " + g.cfg.records + " records. Checked in your browser.";
      g.newer.disabled = n >= g.cfg.chunks;
      g.older.disabled = n <= 1;
      g.file.href = chunkUrl(g, n);
      render();
    }

    async function checkAll(g) {
      g.all.disabled = true;
      var recs = [];
      for (var n = 1; n <= g.cfg.chunks; n++) {
        g.all.textContent = "Checking page " + n + " of " + g.cfg.chunks + "…";
        try { recs = recs.concat((await checkChunk(g, n)).exp.records); } catch (e) { g.errors.push(String(e.message || e)); }
      }
      // the log is one chain: each page must start where the one before it stopped
      var gaps = 0;
      for (var i = 1; i < recs.length; i++) if (entrySeq(recs[i]) <= entrySeq(recs[i - 1])) gaps++;
      if (gaps || recs.length !== g.cfg.records) g.errors.push(g.cfg.title + ": expected " + g.cfg.records + " records in order, found " + recs.length);
      g.all.textContent = "All " + recs.length + " records checked";
      if (g.summary && g.cfg.kind === "bets") {
        g.summary.textContent = betSummary(recs) + " (Recomputed in your browser from " + recs.length + " checked records.)";
      }
      state.checkedAll = state.groups.every(function (x) { return x.all.disabled; });
      render();
    }

    function mountGroup(gc) {
      var host = $(gc.el);
      if (!host) return null;
      var g = { cfg: gc, states: {}, errors: [], page: gc.chunks };
      g.info = el("p", { class: "sub" });
      g.newer = el("button", { type: "button", text: "← Newer" });
      g.older = el("button", { type: "button", text: "Older →" });
      g.all = el("button", { type: "button", text: "Check every record (" + gc.records + ")" });
      g.file = el("a", { href: "#", text: "this page of records (JSON)" });
      g.body = el("tbody");
      g.summary = gc.summary ? $(gc.summary) : null;
      g.newer.onclick = function () { showChunk(g, g.page + 1); };
      g.older.onclick = function () { showChunk(g, g.page - 1); };
      g.all.onclick = function () { checkAll(g); };
      var head = el("tr", {}, ["When", "What", "Amount", "P&L", "Logged", "Batch", "Status", "Record hash"].map(function (h, i) {
        return el("th", i === 2 || i === 3 || i === 5 ? { class: "n", text: h } : { text: h });
      }));
      host.textContent = "";
      host.appendChild(el("div", { class: "pager" }, [g.newer, g.older, g.all, el("span", { class: "sub" }, ["Download ", g.file])]));
      host.appendChild(g.info);
      host.appendChild(el("div", { class: "scroll" }, [el("table", {}, [el("thead", {}, [head]), g.body])]));
      return g;
    }

    // ---- RPC box
    var box = $("pm-rpc");
    if (box) {
      Object.keys(rpcs).forEach(function (chain) {
        var input = el("input", { type: "url", size: "44", placeholder: "https://your-own-rpc", value: (store && store.getItem("pm:rpc:" + chain)) || "" });
        var save = el("button", { type: "button", text: "Use" });
        save.onclick = function () {
          if (!store) return;
          if (input.value.trim()) store.setItem("pm:rpc:" + chain, input.value.trim()); else store.removeItem("pm:rpc:" + chain);
          Object.keys(store).forEach(function (k) { if (k.indexOf("pm:tx:") === 0) store.removeItem(k); });
          root.location.reload();
        };
        box.appendChild(el("div", {}, ["On-chain checks for " + chain + " read from " + rpcs[chain].join(", then ") + ". Use your own instead: ", input, " ", save]));
      });
    }

    // ---- run
    if (!subtle) {
      setBanner("bad", "NOT VERIFIED", "This browser has no WebCrypto here (it needs https or localhost), so the page cannot check itself.", ["Run the verifier instead: see Verify it yourself."]);
      return;
    }
    try {
      progress("Loading the record…");
      if (cfg.export) {
        state.mainExp = await load(up + cfg.export);
        var nTx = 0;
        ["commits", "anchors"].forEach(function (k) { (state.mainExp[k] || []).forEach(function (x) { nTx += (x.receipts || []).length; }); });
        ((state.mainExp.operator || {}).anchors || []).forEach(function (x) { nTx += (x.receipts || []).length; });
        state.main = await verifyExport(state.mainExp, {
          fetchTx: fetchTx,
          onTx: function () {
            txDone++;
            progress("Recomputed the hashes. Reading transaction " + txDone + " of " + nTx + " from the chain…" +
              (slow && nTx > 10 ? " The public test-network RPC allows about one lookup a second; each is remembered, so this is only slow once." : ""));
          },
        });
        paint(state.main, state.mainExp);
      }
      (cfg.groups || []).forEach(function (gc) { var g = mountGroup(gc); if (g) state.groups.push(g); });
      for (var i = 0; i < state.groups.length; i++) {
        progress("Checking the newest log records…");
        await showChunk(state.groups[i], state.groups[i].cfg.chunks);
      }
      render();
    } catch (e) {
      setBanner("bad", "NOT VERIFIED", "The check could not finish.", [String((e && e.message) || e)]);
    }
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", boot); else boot();
})(typeof globalThis !== "undefined" ? globalThis : this);
