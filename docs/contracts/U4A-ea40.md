# U4A E-A40: the active-work rule in full (contract v3; consultant-84 r1 applied, formula calibrated)

Tier: kernel. Governs: tables E-A40 (+ E-A19, E-A20, E-A21, E-A34, E-A41/41b, E-A48, E-A50, E-A54, E-A55; lane `docs/contracts/U4-tables.md`). User rulings: "Keep the rule, prove last" (the full rule is built + tested in U4A, its proof = `Tasks` U19P, on the final storage), Row history, Admission walk (`Decisions` → Store). No wire, limit or blind-suite change; table clarification E-A60 (§ 10). Facts = lane 575bebf5, driver binary 99ba4fc1.

## 1. What is missing today

- The driver compares `batch_retained_bytes` with A | F alone (E-A19's frozen charge: header, attachments, owned sources at 1 B per byte, decoded copies, 128 B per key). Measured native peak of one `DevRuntime.serve`: 0.12–0.94 MB for one small command at a small store, 9.79 MB for one replay at 1,023 blocks (two streams ≈ 4,750 B per directory child each), 9.3 MB for 64 small requests; A for these = 2–70 KB.
- `Queue.fittingPrefix` sums the queue input charge; a ticket holds no certificate; the guard walk may hold `limit / 128` keys (real walk state ≈ 0.4 KB per key) + one unbounded decode; `enqueue` decodes the whole command + encodes every waiting ticket's own audit before its admission test.
- Drain work grows with things no admission bounds: `queue.completed ++ new` copies every unreleased completion; `(waiting.map …).sum` builds a list per reply check.
- A drain can still trap `accepted_batch_reservation` on the pure backend: > 1,024 tickets (V11's array cap) or a reply over 16 MiB (V01); the model backend retries with a shorter prefix, the pure one does not.

## 2. Requirements (E-A40, numbered for the tests)

- R1 Analysis arena: before each step that reads, decodes or stores, its cost fits what is left of `batch_retained_bytes`, else `busy(batch_retained_bytes)`: no ticket, id, entropy, hook; scratch released.
- R2 Active envelope E, apart from the queue charge; E decides the first ticket's fit + the prefix selection; common overhead once + per-ticket work.
- R3 A ticket carries its certificate; its bytes are charged in the queue pool with the ticket (one atomic enqueue).
- R4 E(ticket) covers every permitted future: predecessor outcomes + partitions, clock, entropy (8 candidates per id), later staging, storage faults, later suffix, pins sharing the old root.
- R5 No late busy: an accepted ticket runs. The after-writer F test stays a defensive test of explicit apply/batch; on a drain it is unreachable (proved: `AdmissionWalk.drain_charge_le`).
- R6 Coefficients: documented, fixed, independent of every limit; `Nat` arithmetic (no wrap), one comparison with the limit.
- R7 One serialized instance: analysis + writer share the pool one after the other; nothing analyzes ahead of a ready drain; a pause keeps its operation's reservation (every other writer op = `busy(model_paused)`); certificate + ticket are built from one state in one step.

## 3. Owner table (every allocation family of a writer frame)

Unit = requested native bytes, 64-bit Lean 4.35.0 layout: cons 24, pair 24, tree node 48, string 33 + n, byte array 24 + n, a stored byte = one cons = 24.

| Family | Live range | Pool |
| --- | --- | --- |
| frame header + command values, attachments, staged sources the command owns, references | whole frame; queued: enqueue → settlement | carry μ (active, in `held`) while it runs; queue (`retained`) while it waits |
| validation scratch (string scans) | before admission, ∝ the parsed frame | transport residual (§ 9) |
| reach walk, guard walk F \| A, record views, own audits | admission only | active: arena |
| parsed command, proposal state suffixes, new records' byte lists, map path copies (objects, logical, overlay), reads, outcomes | to the frame's end or installation | active: held(c) |
| closure cache, task list, decoded record, hash input, construction check, attempt re-read | one command | active: peak(c) |
| segments, directory nodes, generation, checkpoint chunks + directory, live-set nodes, sidecar nodes + part spines | seal → installation | active: base + crossing |
| program: file jobs, instructions, paths; suspended evaluation, target state + header; the private forecast run (dropped before the real run) | publication / one run | active: base + held(c) |
| reply value + print | to the write | active: held(c); its bytes also bounded by `reply_bytes` |
| ticket, certificate, its queue cell, its accepted-id cell | enqueue → settlement | queue |
| terminal results | settlement → release | `reply_bytes` |
| pins, cursors | their lifetimes | `pinned_bytes`, `cursor_*` |
| installed state, live objects, sidecars before the frame | between frames | resident (U4B, U4C) |
| simulated medium: inode + binding tables, windows, their copies + the modeled read buffers | model backend alone | device residual, measured (T1m); a native engine owes its own bounded read term (U4B: compare an existing file block by block) |
| events, counts, acknowledgments, stop data | model backend alone | `observation_limits` (E-A59) |

## 4. The envelope

Executable = `Fvapi/Store/ActiveWork.lean` (every name below); unit = § 3's; `Nat`, no limit read by a coefficient. The admission test = the frozen charge (A of an enqueue, F of an explicit command) ≤ limit, unchanged, and E ≤ limit, one more test in front of it. E(P, K) = `envelope basis (sum of the commands' loads)` = μ + W: a sum of per-command `held`, the largest per-command `peak`, and terms of the frame's state K.

**Reach** (`walk`, `reachOf`): from every reference of the command, every present object along every edge, each key once; on with the siblings past an absent object (a later stage or an earlier command can supply it); a mismatched or malformed object ends its root: stored bytes never change, so every later run ends there too. It counts keys U, edge occurrences T, the longest record ρ, the longest blob β a reference qualifies (stored = asserted length; absent: the asserted one; a mismatch = a scan), the largest sum δ of the three blobs one profile check decodes, the bytes no installed object backs (E-A55's rule behind a waiting ticket), `absent`. `Reach.cost` = 512 U + 256 T + 48 (ρ + δ) + 4 β.

**Load** of a command (`loadOf`; text p = its printed bytes, actor a = its actor's; S = 640 = a record's printed bytes besides its caller's text, at full number widths):

| Field | Bound |
| --- | --- |
| `held` | 2 × the decoded command + 24 × owned source bytes (= μ) + 24 × new record bytes (4 S + 3 a + p, a miss + S + p, a revised row + r̂) + the attempt directory's rewritten nodes + 512 × keys read + 16 × outcome bytes + 8,192 |
| `peak` | `Reach.cost` + 16 × (p + revised row + attempt node) |
| `inserts`, `rebuilds` | 64 map insertions; index edits, those of open misses, idempotency keys + entry heads three times (two overlays, the seal) |
| `events` … `changes`; `open_` … `postings`; `itemBytes` | ≤ 1 new item per layout stream; edits per index kind, targets ≤ entry bytes / 128 + 1; the edited items' printed bytes |
| `reach`, `row` | what the commands behind can find: its created records + closure (an explicit command with an absent record adds the reach of all before it); the row it leaves: k̂ attempts, r̂ bytes, closure |

Row facts (`rowRead`, `RowFacts`): the row the command names or coalesces into as it stands now, joined (max) with every row a command ahead leaves; an update adds its own attempt, text and closure; a miss adds nothing; a creating command leaves a fresh row. A keyed request whose origin exists = a replay for good (it writes no row).

**Frame terms** (`envelope`):
- per touched stream (`streamCost`): the spine's nodes, children · (24 · (168 + 4 · digits) + 384) + a segment's skeleton;
- the generation record (4,608 bytes, 16 references);
- 16 × the largest node or chunk built, printed + decoded at once (a cold `prepareDirectory` re-encodes full nodes);
- map paths, 48 per node: ≤ height + 1 nodes per insertion (`Cost.heightBound`, proved: `FvapiProof.Store.TreeHeight`), ≤ every node of 12 maps once; the live set's recounted references alike over its 2 maps;
- rebuilt index parts: ≤ 2 × 1,025 cells per application, ≤ every item of 6 versions;
- checkpoints that become due (`crossing`; a kind is due when its tail + the new events can pass `tail_operations` or `tail_bytes`): 28 per printed byte of the changed parts (those changed now, summed exactly; + ≤ 2 of the widest per new edit), the chunk directory, the record. The sum stops once 24 × its bytes exceed the limit.

## 5. Certificate + selection

- `certify`: E of the ticket alone at a K̂ that bounds every state its predecessors, later stage operations + a longer suffix can leave (E-A34, E-A40): blocks, counts, tails, edits, item bytes, fresh keys + the waiting commands' sums; the last leaf full (1,024 children), upper nodes ≤ every node below, digits ≥ 8 + 1, live objects rounded up to a power of two ≥ 16,384, map height for 2^32 keys (later staging can add any number of objects), the waiting list's copied cells in steps of 1,024. Rounding = equal tickets get equal certificates.
- Term by term E(ticket, K at its drain) ≤ its certificate: each term is monotone in its majorant; a crossing in between resets a tail + turns changed parts into unchanged ones no wider than (widest part + new item bytes); an old full leaf leaves the spine.
- The ticket keeps its load; `retained` = A + 512 bytes for ticket, load + cells (R3).
- Selection (`select`): today's `drainPrefix` result (count, ΣA), cut to the longest prefix with E(prefix, exact K) ≤ limit and ≤ 1,024 tickets (V11), never below one ticket: an accepted ticket runs (R5). That its E fits = the property T3 tests, U19P proves.
- `completed` is prepended (ids unique), sums are folds, a drain never copies the waiting list.
- Pure drains gain the model backend's retry: a prefix whose reply exceeds the reply arena or a 16 MiB frame gives up its last ticket until it fits (one ticket fits its own ceiling, E-A20).

## 6. Admission order

- enqueue: transport + schema → duplicate id (usage) → cancelled → `certify` → A → 16 MiB reply ceiling → `enqueueTicket` as today; no certificate = the same `busy(batch_retained_bytes)` at the same place. The command decode of today leaves (theorem: after `validateTransport`, `DevCommand.decode` never answers `usage`; every other failure is discarded there today).
- Own audits: looked up on demand when a key is absent from the staged data (`= viewOver staged (audits)`, theorem), never encoded ahead for the whole queue.
- apply / batch / modelBatch: count limit → E → F as today → writer. A drain's inner batch runs no E test.
- Arena: `walk` stops before the step (a key, a decode, its edges) whose `Reach.cost` exceeds the limit: a lower-bound witness of E > limit. It runs first ⇒ the guard walks that follow hold only keys the arena has paid for.

## 7. Evidence in U4A (each check red before the code or fired by a plant)

- T1 `tests/store/model/active-work.py` + an executable that runs the shipped `serve` loop and prints A, μ, W, E per writer frame before it runs (values only, nothing kept): the exact native observer (`fresh-observe.py`) measures the frame's fresh peak in the same process. Pass: peak ≤ W on the pure backend for every apply, batch, enqueue, drain, close pass of the registered cells; held input measured apart ≤ μ. Cells: every M4 shape × sizes; every command type, accepted + refused; batches 1–1,024; text 1 B–64 KiB, escape-heavy; leaves at 1, 512, 1,023–1,025 blocks; first + later crossings, a crossing by a command without edits, dirty split / merge / borrow; attempts 0–512; closures to 10⁴ keys, wide + aliased; a pin on the old root; the consultant's sequences (a receipt that names the batch's coming answer + a large offered blob; a reopened declined row then a miss; a mismatched blob; 1,025 noops; 257 resolved updates; many retained completions; a long suffix).
- Calibration (spike, pure backend, probe builds v1–v5 of the unwired module; logs `.scratch/u4/ea40/aw-*.log`): every one of ≈ 190 measured writer frames ≤ E. Peak → E: one small request 0.16 → 0.47 MB, 16 of them 1.10 → 2.9, 256 15.9 → 42.6; one replay at 1,023 blocks 9.8 → 14.2; a 64 KiB statement 3.75 → 5.2, one of control characters 25.2 → 54.2; a claim on a row with 512 attempts 9.2 → 20.3; an entry with 256 targets 1.8 → 18.5; the first crossing over 100 keyed rows 1.40 → 2.65. Certificate of a 32 KiB request at genesis 24.1 MB (blind C20 needs < 34.9), equal for every later equal ticket.
- T1m model backend, reported apart: peak ≤ W + the measured device term; cold open, cut + continue, failure + cleanup, noNormalHeader.
- T1r refused frames at 1 B, the exact cut ± 1, 64 KiB–16 MiB: peak ≤ limit + the parsed frame's validation scratch.
- T2 usefulness, fixed now: blind suite 5,220/5,220; under the default profile (64 MiB) at a full leaf one drain admits ≥ 32 small requests, one maximal request (64 KiB statement + note), one admit with 8 targets; at a small store W ≤ 12 · peak per single command.
- T3 seeded model-level histories: certificate ≥ the exact E of the head at its drain; the selected prefix = an independent longest-prefix oracle; actual new records, bytes, nodes, dirty parts, attempts ≤ the drivers; a refusal leaves the state equal; E unchanged by the limits.
- T4 plants, one per term: leaf rounding, crossing, dirty parts, attempts behind an update, text, reach past an absent record, decode, blob, ticket bytes, head certificate, arena stop, completions copied, a retained extra copy across the seal.

## 8. Code + existing proofs

- New module `Fvapi/Store/ActiveWork.lean` (facts, reach, load, base, crossing, envelope); `Queue` (certificate field, selection, prepended completions, folds); `DevRuntime` (five sites). A + F, their cut (SW-N8) + their theorems stay byte-identical: the envelope is one more test in front of them, the new selection a prefix of today's ⇒ `drainPrefix_le`, `drain_charge_le`, N8Cut keep their content.
- The executable names what U19P must bind to: the certificate, `envelope`, the selector, all called by the sites. U19P = the ledger of § 3 as definitions over the production functions' stage values (size function per type, live range, transfer), the theorem that every permitted run's ledger ≤ W, § 5's certificate theorem; physical layout, compiler liveness + RSS = the residual measured by T1.
- The earlier E-A40 proof parts (C1 roots, C8a frames, C8b windows, cost twins) describe an older driver; their requalification moves from U4A's close to U19P, which keeps, rebinds or replaces each obligation by name.
- MAIN's exact-threshold scripts (`post-writer-guard.py`, `enqueue-sources.py`, `resident-views.py`) grade A through the batch budget (TOP 4 MiB < one full leaf): their A values move to the executable's printed A, their end-to-end relations run against E; same cases, same predictions, a separate commit.

## 9. Not claimed

Total process memory, RSS, stack, allocator slack; validation scratch of a parsed frame; the simulated medium; resident growth between frames (U4B: live objects + packed bytes); time. A change of the stored-byte representation re-derives the coefficients + reruns T1.

## 10. E-A60 (table clarification, to the steward)

C21's "longest FIFO prefix satisfying both active-batch bounds" is realized within one V11 drain result (≤ 1,024 settled) in one V01 frame (≤ 16 MiB): tickets beyond either stay queued for the next drain, on both backends; no error, no ceiling released, order kept.
