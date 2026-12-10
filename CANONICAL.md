# Pledgemark record format, version 1

This is everything needed to re-derive a Pledgemark hash in any language. The reference checker is
`verifier.py` (one file, Python standard library only).

## 1. Canonical serialization

A record is a JSON value. Its canonical form is the byte string that gets hashed:

1. **RFC 8785 (JSON Canonicalization Scheme)**, with one restriction (rule 2).
   - UTF-8, no byte order mark, no whitespace between tokens.
   - Object members sorted by key, comparing keys as sequences of UTF-16 code units.
   - Strings: only `"` and `\` and the control characters U+0000 to U+001F are escaped. The short
     forms `\b \t \n \f \r` are used where they exist; other control characters are `\u00xx` with
     lowercase hex. Every other character, including non-ASCII, is written as itself.
   - `true`, `false`, `null` as in JSON.
2. **No non-integer numbers.** A JSON number in a record is always an integer between
   -(2^53 - 1) and 2^53 - 1, written in decimal with no leading zeros, no `+`, no exponent and no
   fraction. Every other numeric value is carried as a **string**.
3. No duplicate keys. Arrays keep their order.

Why rule 2: floating-point text differs between languages (`0.1`, `0.10`, `1e-1`). With no
floats in a record, a verifier never has to print one.

**Hash** = SHA-256 of the canonical bytes, written as 64 lowercase hex characters.

Example: the record `{"v": 1, "type": "sworn.test", "amount": "59.947737543226545"}` has the
canonical form `{"amount":"59.947737543226545","type":"sworn.test","v":1}`.

## 2. How source values become record values

This section says how Pledgemark builds a record from Construct's database. A verifier does not need
it (it checks the record as published), but it is fixed so the same row always gives the same
record.

Rows are read as Postgres's own JSON text (`to_jsonb(row)::text`). Pledgemark never parses a number
into a float.

| Kind in the tables below | Value in the record |
|---|---|
| `int` | JSON integer (Postgres `integer`, `bigint` ids) |
| `dec` | string holding the number exactly as Postgres printed it (`double precision`: shortest text that round-trips; `numeric`: exact). `125` becomes `"125"`. Null stays `null`. |
| `text` | string, or `null` |
| `time` | string `YYYY-MM-DDTHH:MM:SS.ffffffZ`: UTC, always six fractional digits, always `Z`. Null stays `null`. |
| `json` | the `jsonb` value, with every number token that is not an integer in the safe range replaced by a string holding that token |

## 3. Commit record (`sworn.commit`, v1)

One per Cortex experiment: the part that is fixed before the test.

```
{
  "type": "sworn.commit",
  "v": 1,
  "source": "construct.cortex",
  "experiment": {
    "id":            text    cx_experiments.id
    "track":         text
    "title":         text
    "hypothesis":    text
    "rule":          text    entries, exits, sizes, costs
    "benchmark":     text    what it must beat
    "data":          json    source, window, how it is split, what unseen data judges it
    "variants":      int     settings tried before picking one
    "registered_at": time    when Cortex registered it
  },
  "gate": {                  the evidence gate it will be judged by
    "id": "cortex.evidence_gate", "v": 1,
    "min_independent": 20, "min_cost_x": "2",
    "checks": [six sentences, see records.py GATE_SPEC]
  }
}
```

Left out on purpose: `status`, `verdict`, `why`, `metrics`, `links`, `next_check`, `decided_at`,
`updated_at`. They change after the test.

**Memo**, posted from the anchor address:

    sworn:1:commit:<kind>:<experiment id>:<commit hash>

`sworn:1` here and in every memo and signed message below is the fixed label of format version 1,
written into records that are already on-chain. It is not the product's name (Pledgemark); the same
holds for `sworn.commit`, `sworn.log` and `sworn_export`.

`<kind>` is `reg` when the memo was built within one hour of `registered_at`, otherwise
`backfill`. A backfill commit proves the rule has not changed since the transaction's block
time; it says nothing about earlier. The verifier prints the block time so the gap is visible.

## 4. Log record (`sworn.log`, v1)

One per version of an order, fill or paper-bet row. The log is append-only and hash-chained.

```
{
  "type": "sworn.log",
  "v": 1,
  "seq":       int     1, 2, 3, ... across the whole log, no gaps
  "prev":      text    hash of the record with seq - 1; null for seq 1
  "kind":      "order" | "fill" | "paper_bet"
  "source":    "construct"
  "source_id": int     the row's id
  "rev":       int     1 for the first time the row is logged; +1 each time its content changes
  "logged_at": time    when Pledgemark logged it (not when the trade happened)
  "body":      object  see below
}
```

`body` for `order` (table `orders`, plus the strategy from `proposals`):

| Field | Kind | | Field | Kind |
|---|---|---|---|---|
| `id` | int | | `side` | text |
| `proposal_id` | int | | `size_usd` | dec |
| `strategy_id` | text | | `max_slip_bps` | int |
| `created_at` | time | | `status` | text |
| `updated_at` | time | | `sig` | text |
| `mode` | text | | `error` | text, with every `http(s)://…` run replaced by `[url]` |
| `wallet` | text | | `mint` | text |

`body` for `fill` (table `fills`):

| Field | Kind | | Field | Kind |
|---|---|---|---|---|
| `id` | int | | `fee_usd` | dec |
| `order_id` | int | | `tip_usd` | dec |
| `strategy_id` | text | | `pnl_usd` | dec |
| `t` | time | | `retries` | int |
| `mode` | text | | `signal_at` | time |
| `mint` | text | | `quoted_at` | time |
| `symbol` | text | | `built_at` | time |
| `sleeve` | text | | `sent_at` | time |
| `side` | text | | `landed_at` | time |
| `size_usd` | dec | | `sig` | text |
| `qty_raw` | dec | | `route` | text |
| `decimals` | int | | `reason` | json |
| `quote_px` | dec | | `slip_bps` | dec |
| `fill_px` | dec | | | |

`mode` is Construct's: `watch` means paper trading (simulated money at real quotes).

`body` for `paper_bet` (table `paper_bets`: forward paper tests that never go through the order
book, such as Kalshi, liquid-staking, weather, sports and swing rules):

| Field | Kind | | Field | Kind |
|---|---|---|---|---|
| `id` | int | | `stake` | dec |
| `track` | text | | `entry` | json |
| `rule` | text | | `closed_at` | time, null while open |
| `instrument` | text | | `payout` | dec |
| `side` | text | | `pnl` | dec |
| `unit` | text (what `stake`, `payout` and `pnl` are counted in) | | `exit_reason` | text |
| `opened_at` | time | | `exit` | json |

A bet is logged when it opens (`rev` 1) and again when it closes (`rev` 2). The record does not
name an experiment: `rule` is Construct's name for the paper rule. Which experiment a rule tests
is shown on the pages from a table in Pledgemark's code (`links.py`) and is not covered by any
hash.

**Signature.** The operator's ed25519 key signs the ASCII bytes of

    sworn:1:log:<record hash>

The signature is published as 128 hex characters; the operator public key as base58.

## 5. Anchor batch

Every six hours (UTC slots 00:00, 06:00, 12:00, 18:00) the log records not yet anchored form a
batch, in `seq` order. Batches are numbered 1, 2, 3, ... and cover consecutive `seq` ranges. No
new records, no batch.

**Merkle tree: RFC 6962 section 2.1** (the Certificate Transparency tree).

- The data of leaf `i` is the 32-byte hash of the batch's `i`-th record.
- Leaf hash = SHA-256(`0x00` || data). Node hash = SHA-256(`0x01` || left || right).
- A tree of `n > 1` leaves splits at `k`, the largest power of two smaller than `n`:
  root = node(root of the first `k`, root of the remaining `n - k`). Nothing is duplicated.

**Inclusion proof** for a record: its leaf index, the batch size, and the audit path (sibling
hashes from the leaf up), checked as in RFC 9162 section 2.1.3.2. The verifier also requires
`first_seq + index == seq`.

**Memo**, posted from the anchor address:

    sworn:1:anchor:<batch>:<first seq>-<last seq>:<root>

## 6. On-chain check

A memo counts only if the transaction succeeded, contains an instruction to the SPL Memo
program `MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr` whose data is exactly the memo text, and is
signed by the anchor address stated in the export. Other chains get their own rule here when a
writer is added; a record may carry receipts on several chains.

## 7. Export file

```
{
  "sworn_export": 1,
  "generated_at": time,
  "scope": {"type": "all" | "experiment" | "strategy", "id": text | null},
  "operator_pubkey": base58,
  "commits": [{"experiment_id", "kind", "hash", "memo", "record", "receipts": [receipt]}],
  "records": [{"hash", "sig", "record", "anchor": {"batch", "index", "proof": [hex]} | null}],
  "anchors": [{"batch", "first_seq", "last_seq", "size", "root", "memo", "receipts": [receipt]}]
}
receipt = {"chain": "solana:devnet", "tx": text, "address": text, "block_time": unix seconds}
```

`anchor: null` means the record is signed and waiting for the next batch. A `scope.type` of
`all` must contain every log record from `seq` 1; the verifier fails it if one is missing.

## 8. Changing the format

Never edit version 1. A new field or a changed rule is `"v": 2` and memo prefix `sworn:2:`; the
verifier keeps checking version 1 records by the version 1 rules.

A new `kind` with its own body table (as `paper_bet` was, added 2026-12-10) is not a format change:
no existing record's bytes or hash depend on the list of kinds, and the hashing, signing and
anchoring rules are the same for every kind.

## 9. Additions (2026-12-10)

Nothing above changed. These are new kinds beside the version 1 records: no existing record's
bytes, hash, signature or memo depends on them, and a verifier that does not know them still
checks everything else.

### 9.1 Operator memo

The operator key (which signs log records, section 4) and the anchor address (which posts memos)
are tied together on-chain, once per chain, before anything else is posted from that address.

The operator's ed25519 key signs the ASCII bytes of

    sworn:1:operator:<operator public key, base58>:<anchor address>

and the anchor address posts the memo

    sworn:1:operator:<operator public key, base58>:<that signature, 128 hex characters>

The memo proves the anchor address names that key; the signature inside it proves the key accepts
that address. Neither can claim the other alone. The on-chain check is the one in section 6.

### 9.2 Export file

An export may carry the operator section, and three more scopes:

```
"operator": {
  "pubkey": base58,                      must equal operator_pubkey
  "anchors": [{"chain", "address", "sig": hex, "memo", "receipts": [receipt]}]
}
"scope": {"type": "paper_rule", "id": rule}            one paper rule's records
         {"type": "index", "id": null}                  every commit and every anchor batch, no records
         {"type": "segment", "id": "<first>-<last>"}    a run of consecutive log records
         any scope may add "part": n                    file n of a record published in several files
```

A record published in several files is checked as one by passing all of them to the verifier.
Files of scope `segment` (and `all`) join into scope `all`, so the rule of section 7 applies to
the union: every log record from `seq` 1 must be there.

### 9.3 Compute-budget instructions

A memo transaction may also carry Solana compute-budget instructions (a unit limit and a unit
price, the priority fee). They do not affect the check of section 6, which looks only at the
memo instruction, the signer and the result.

### 9.4 Withheld items

The operator may publish an item as its hash only. No record changes: the hash, the signature, the
memo, the Merkle leaf and the root are the ones made when the item was committed or logged. Only the
export entry differs:

```
commit:  {"experiment_id", "kind", "hash", "memo", "withheld": true, "receipts": [receipt]}
record:  {"withheld": true, "seq", "hash", "sig", "anchor": {"batch", "index", "proof": [hex]} | null}
```

There is no `record` field. For a withheld log record the export states `seq` beside the hash,
because the record that would have carried it is not there.

What a verifier checks without the text:

- commit: `hash` is 64 lowercase hex characters; `memo` is exactly
  `sworn:1:commit:<kind>:<experiment_id>:<hash>`; that memo is on-chain (section 6), posted by the
  anchor address the operator memo names.
- log record: `hash` is 64 lowercase hex characters; `sig` is the operator's signature over
  `sworn:1:log:<hash>`; the Merkle proof leads from `hash` to the batch root, with
  `first_seq + index = seq`; the next record's `prev` equals `hash`; a batch root recomputed from a
  full export uses `hash` as that leaf.

What it cannot check: that the text hashes to `hash`, and the withheld record's own `prev`. So the
result for a withheld item is its own status, **COMMITTED, TEXT WITHHELD**, never a pass, and never
counted as verified. A check that fails on a withheld item fails the export like any other. An
export made only of withheld items gets the verdict `COMMITTED, TEXT WITHHELD`; an export that also
has published items is judged on those, with the withheld items counted apart. If the text is
published later it must hash to the same value, and is then checked in full.

A full export (`scope.type` `all`) must still have an entry, withheld or not, for every `seq` from 1.

The operator's rule for what is withheld (2026-12-10): experiments, whole strategies or paper
rules, and single orders or fills named in the operator's settings, and any order or fill that is not simulated (it names a
wallet, or carries a chain signature that does not start with `sim-`, or its mode is not `watch`),
until a setting allows those to be published. The published index counts withheld items.

### 9.5 Order body from 2026-12-10: `error_class`

Order records logged from this change on carry `error_class` in place of `error`:

| field | value |
|---|---|
| error_class | text or null: one of `slippage_cap`, `no_route`, `dust`, `rate_limited`, `upstream_error`, `internal_error`, `other` |

Every other field of the order body (section 4) is the same. It is a class of the source's error
text, which is no longer published, since free error text can name hosts, paths or keys. Order
records logged before the change keep their `error` field and are not logged again: their bytes,
hashes, signatures and anchors are untouched, and both verifiers hash whatever body a record has. A
row is only logged again (a new `rev`, in the new shape) when the source row itself changes.
