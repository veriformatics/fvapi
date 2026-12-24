# U4A E-A40: the active-work rule in full (contract v4; consultant-84 r1 + r2 applied, wired, T3 green)

Tier: kernel. Governs: tables E-A40 (+ E-A19, E-A20, E-A21, E-A34, E-A41/41b, E-A48, E-A50, E-A54, E-A55; lane `docs/contracts/U4-tables.md`). User rulings: "Keep the rule, prove last" (the full rule is built + tested in U4A, its proof = `Tasks` U19P, on the final storage), Row history, Admission walk (`Decisions` → Store). No wire, limit or blind-suite change; table clarification E-A60 (§ 10). Facts = lane 674badd1.

## 1. What the rule replaced

- Before it the driver compared `batch_retained_bytes` with A | F alone (E-A19's frozen charge: header, attachments, owned sources at 1 B per byte, decoded copies, 128 B per key). Measured native peak of one `DevRuntime.serve`: 0.12–0.94 MB for one small command at a small store, 9.79 MB for one replay at 1,023 blocks, 9.3 MB for 64 small requests; A for these = 2–70 KB.
- Work no admission bounded, now gone: `queue.completed ++ new` copied every unreleased completion; `(waiting.map …).sum` built a list per reply check; `enqueue` decoded the whole command + encoded every waiting ticket's own audit; a model run listed the ids of the whole waiting queue; a reused orphan's read kept the whole existing file.
- A drain could trap `accepted_batch_reservation` on the pure backend: > 1,024 tickets (V11's array cap) or a reply over 16 MiB (V01).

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
| ticket, its command a second time (a decoded string can hold twice its length), its load, its queue cell | enqueue → settlement | queue |
| terminal results | settlement → release | `reply_bytes` |
| pins, cursors | their lifetimes | `pinned_bytes`, `cursor_*` |
| installed state, live objects, sidecars before the frame | between frames | resident (U4B, U4C) |
| read-back of a file that already exists (a reused orphan) | one file at a time | active: 24 B per byte of the largest object written, after the commands have run (`peak`'s second branch, `widest`): the model keeps at most the job's length + 1 bytes of it; a native engine owes the same (U4B: compare block by block) |
| simulated medium: inode + binding tables, windows, the bytes written to them | model backend alone | device residual, measured (T1m) |
| events, counts, acknowledgments, stop data | model backend alone | `observation_limits` (E-A59) |

## 4. The envelope

Executable = `Fvapi/Store/ActiveWork.lean` (every name below); unit = § 3's; `Nat`, no limit read by a coefficient. The admission test = the frozen charge (A of an enqueue, F of an explicit command) ≤ limit, unchanged, and E ≤ limit, one more test in front of it. E(P, K) = `envelope basis (sum of the commands' loads)` = μ + W, in seven terms (`Terms`): `load` (the frame, what each command leaves held, the largest per-command peak, the generation, a queue's list cells), `nodes`, `due`, `widest`, `paths`, `live`, `rebuilt`.

**Reach** (`walk`, `reachOf`): from every reference of the command, every present object along every edge, each key once.
- Every reported key counts, absent + mismatched ones too: the guards list it.
- A record's stored length L + its references (≤ L / 84 + 1: a canonical reference prints ≥ 84 bytes) are charged before its decode, also when its reference gives another length or kind (the guards' `recordView` decodes whatever the key holds); then a mismatch, a failed decode or schema ends the root, as it ends the writer's walk.
- A blob of the asserted length costs that length; another length = the key alone + the end of the root (E-A54's no-loan rule). An absent object never ends the root. An absent blob costs its asserted length to a ticket (a later stage can supply it), nothing to an explicit command.
- Counted: keys U, edge occurrences T, the longest record ρ, the longest blob β, the largest sum δ of the three blobs one profile check decodes, the bytes O no installed object backs (E-A55's rule behind a waiting ticket). `Reach.cost` (while the command runs) = 512 U + 256 T + 48 (ρ + δ) + 4 β; `Reach.kept` (to the frame's end) = 24 O + 512 U + 256 T: the guard's key + ownership lists of every command live together, so do the live set's entries + edges.

**Load** of a command (`loadOf`; text p = its printed bytes, a = its actor's; S = 640 ≥ a record's printed bytes besides its caller's text, every number at full width):

| Field | Bound |
| --- | --- |
| `held` | 2 × the decoded command + `kept` of its closure + `kept` of its new records' (≤ 8 + 3 per attempt keys, ≤ 32 + attempt-node edges) + 16 × (the payloads the parsed command keeps + the row's bytes + outcome bytes) + 384 per attempt-node child + 8,192 |
| `written` | printed bytes of its new records: 4 S + 2 a + p (audit, event, stream items, origin + first revision or answer), a miss + S + a + p, a revised row r̂, an attempt's fact + segment + rewritten directory nodes; × 24 to the frame's end |
| `peak` | the larger of two phases: running = `Reach.cost` of closure + row + new records (+ the reach of every command before it when a record is absent; a new record's long text costs 16 per byte, its scaffold 48) + 16 × (p + revised row + attempt node); read back = 24 × β |
| `inserts`, `rebuilds` | map insertions; index edits, those of open misses, idempotency keys + entry heads three times (two overlays, the seal) |
| `objects`, `links` | what the maps + the live set can grow by; live entries added or recounted |
| `events` … `changes`; `open_` … `postings`; `itemBytes` | ≤ 1 new item per layout stream; edits per index kind, targets ≤ min(256, entry bytes / 128 + 1); the edited items' printed bytes |
| `reach` | what an absent record can reach once this command has run: its own closure, new records + the closure of the row it revises; never the reach of the commands before it, so the sum over a batch holds each contribution once |
| `row` | the row it leaves: attempts, bytes, the bytes of its resolved statement, closure |

Row facts (`rowRead`, `RowFacts`): the row the command names or coalesces into as it stands now, joined (max) with every row a command ahead leaves. An update keeps the resolved statement + replaces the other text (r̂ = statement + p + 2 S + a, so updates in a queue do not add up), adds one attempt; its own closure joins once, with the resolution. A creating command leaves a fresh row whose origin carries the command's text. A keyed request whose origin exists = a replay for good (it writes no row).

**Room**: `none` = parts of E already exceed what is left. Order: the command's own bytes; then the walk of its closure against the rest; then the walk of its row against the rest less the closure's additive parts (the longest objects count once: subtracting them twice would refuse work that fits); a batch passes on what its earlier commands hold; checkpoint sizing gets what loads + nodes leave. The frame's 212,992 bytes include one own-audit encoding: a smaller limit refuses before the first lookup.

**Frame terms** (`terms`):
- `nodes`, per touched stream (`streamCost`): the spine's nodes, children · (24 · (168 + 4 · digits) + 384) + a segment's skeleton; a stream not written in this lineage is encoded whole, one node at a time ⇒ a full leaf.
- `due` (`crossing`, `dueOf`): a kind is due when its tail + the new events can pass `tail_operations` or `tail_bytes` (832 B = the longest event). 28 per printed byte of the changed parts = the parts changed now (summed exactly) + min(unchanged bytes, 2 · edits · w) + a chunk header per part that can split off + every edited item once over all kinds; the chunk directory whole; the record. w = the widest unchanged part; when the commands before can bring a checkpoint of their own (their events + these pass the limit from zero), w = (5 + edits / 512) · the widest part + the edited items: a later part is a run of ≤ 1,024 items over parts of ≥ 512 but one.
- `widest` = 24 × the longest chunk, directory node or segment, once more while it is built, printed, read back.
- `paths`: ≤ 2 h(n) + 1 nodes per insertion (h = `Cost.heightBound`, proved: `FvapiProof.Store.TreeHeight`), ≤ every node of 12 maps twice.
- `live`: the live set's recounted + new entries alike, ≤ 3 nodes' worth per live object.
- `rebuilt`: ≤ 2 × 1,025 cells + four paths of the parts' map per application, ≤ every item + part of 6 versions.

## 5. Certificate + selection

- `certify`: E of the ticket alone at a K̂ that bounds every state its predecessors, later stage operations + a longer suffix can leave (E-A34, E-A40): blocks, counts, tails, edits, item bytes, objects, rows + entries + the waiting commands' sums; the last leaf full (1,024 children), upper nodes ≤ every node below, digits ≥ 8 + 1, live objects + index items rounded up to a power of two ≥ 16,384, the waiting list's copied cells in steps of 1,024. Rounding = equal tickets get equal certificates.
- Map heights: 2^42 − 1 nodes, the most a 47-bit address space holds at 48 B each (physical premise: the count of staged objects has no other bound).
- Term by term E(ticket, K at its drain) ≤ its certificate. Checkpoint term: without a checkpoint in between, parts only move from unchanged to changed (≤ 2 per edit, none wider than the widest unchanged one) + bytes are conserved up to one header per split; with one, w above covers every run; posting items use the entries to come (256 each).
- The ticket keeps its load; `PendingTicket.held` = A + the decoded command + 512 bytes for ticket, load + cells (R3).
- Selection (`drainSelection`): `drainPrefix` (count, ΣA, ≤ 1,024 tickets = V11) cut to the longest prefix with E(prefix, exact K) ≤ limit, never below one ticket: an accepted ticket runs (R5). That its E fits = the property T3 tests, U19P proves.
- `completed` is prepended (ids unique), sums are folds, a drain never copies the waiting list.
- Pure drains gain the model backend's retry: a prefix whose own drain header exceeds the reply arena or a 16 MiB frame gives up its last ticket until it fits (one ticket fits its own ceiling, E-A20); never on the inner batch's header.

## 6. Admission order

- enqueue: transport + schema → duplicate id (usage) → cancelled → `certify` → A → 16 MiB reply ceiling → `enqueueTicket`; no certificate = the same `busy(batch_retained_bytes)` at the same place. No command decode (theorem: after `validateTransport`, `DevCommand.decode` never answers `usage`; every other failure was discarded there).
- Own audits: looked up on demand when a key is absent from the staged data (`= viewOver staged (audits)`, theorem), never encoded ahead for the whole queue.
- apply / batch / modelBatch: count limit → E → F → writer. A drain's inner batch runs no E test.

## 7. Evidence in U4A (each check red before the code or fired by a plant)

- T1 `tests/store/model/active-work.py` + `ActiveProbe` (the shipped `serve` loop; prints A | F, the terms, the stored loads of a drain before each writer frame): the exact native observer (`fresh-observe.py`) measures the frame's fresh peak in the same process. Pass: input + peak ≤ E on the pure backend for every apply, batch, enqueue, drain, close pass of the registered cells; a missing, duplicate or wrong-op line, a skipped registered cell, another outcome than the registered one, a missing planned count = failure. Cells: every M4 shape × sizes; every command type, accepted + refused; batches 1–1,024; text 1 B–64 KiB, escape-heavy; leaves at 1, 512, 1,023–1,025 blocks; first + later crossings, a crossing by a command without edits, dirty split / merge / borrow; attempts 0–512 + 1,023–1,025; closures to 10⁴ keys, wide + aliased; a pin on the old root; a record + a blob their reference gives another length; an absent record 42 times in one batch; a receipt that names the batch's coming answer + a large offered blob; a reopened declined row then a miss; a creator with a 64 KiB statement + note, then a claim of its row, drained apart; 1,025 noops; 257 resolved updates; many retained completions; a long suffix. The shipped driver's own peak for the same frames (no probe pre-run).
- T1m model backend, reported apart: peak ≤ E + the measured device term; cold open, cut + continue, failure + cleanup, noNormalHeader, a reused orphan longer than its object.
- T1r refused frames at 1 B, the exact cut ± 1, 64 KiB–16 MiB: peak ≤ limit + the parsed frame's validation scratch.
- T2 usefulness: blind suite 5,220/5,220; under the default profile (64 MiB) at a full leaf one drain admits ≥ 32 small requests, one maximal plain request (64 KiB ASCII statement + 64 KiB ASCII note), one admit with 8 targets; at a small store E ≤ 12 · peak + 0.5 MB per single command. Out of reach until U4B packs bytes: a request of 2 × 65,536 control characters (786 KB printed) runs alone (≈ 57 MB) + is refused in the queue under 64 MiB.
- T3 `tests/store/model/active-terms.py` (seeded driver histories, no memory measured): 15 scenarios = every command type, valid + invalid, over small stores, leaves + answers across 1,024 blocks, postings + rows past 1,024 items per part, merges, reopened stores, tail limits 1–1,200, prefixes of 1–1,024, limits 40–64 MiB. Graded per frame: admission = the printed numbers; each of the seven terms kept at enqueue ≥ the head's exact one at its drain; the selection = a linear search; new records, nodes, checkpoints, objects ≤ the terms that pay for them; a refusal leaves queue, blocks + live objects equal.
- T4 plants, one per term: leaf rounding, crossing regime, changed parts, chunk directory, attempts behind an update, text behind a creator, reach past an absent record, failed records, blob, ticket bytes, head certificate, arena stop, completions copied, a retained extra copy across the seal.

Calibration (≈ 100 observed frames, formula v4 at probe build v6; logs `.scratch/u4/ea40/aw-v6-*.log`): every peak ≤ E. Peak → E in MB: one small request 0.16 → 0.84, 16 of them 1.08 → 4.0, a 64 KiB resolution 3.8 → 20.0, two texts of 65,536 control characters 25.2 → 111, 1,024 noops 0.16 → 2.3, a drain of three 32 KiB requests 3.6 → 9.2. Certificates at genesis: small request 25.3, 32 KiB request 30.0 (blind C20 needs < 34.9), miss 31.0, noop 1.6.

## 8. Code + existing proofs

- `Fvapi/Store/ActiveWork.lean`; `Queue` (loads, selection, prepended completions, folds); `DevRuntime` (five sites); `DevState.Deferred.queued`, `ModelIO`'s read (§ 3). A + F, their cut (SW-N8) + their theorems stay byte-identical: the envelope is one more test in front of them, the new selection a prefix of the old ⇒ `drainPrefix_le`, `drain_charge_le`, N8Cut keep their content.
- `FvapiProof/Store/ActiveSites.lean` (owed in U4A): `auditView` = `viewOver` the own audits; `decode` never answers `usage` past transport; each wired site = its frozen form unless E refuses; `drainSelection` = a nonempty prefix of `drainPrefix`, ≤ 1,024, fitting or a single head; `settleTickets` = same refusals + waiting, completions a permutation.
- The executable names what U19P must bind to: the certificate, `envelope`, the selector, all called by the sites. U19P = the ledger of § 3 as definitions over the production functions' stage values (size function per type, live range, transfer), the theorem that every permitted run's ledger ≤ W, § 5's certificate theorem; physical layout, compiler liveness + RSS = the residual measured by T1.
- The earlier E-A40 proof parts (C1 roots, C8a frames, C8b windows, cost twins) describe an older driver; their requalification moves from U4A's close to U19P, which keeps, rebinds or replaces each obligation by name.
- MAIN's exact-threshold scripts (`post-writer-guard.py`, `enqueue-sources.py`, `resident-views.py`) grade A through the batch budget (TOP 4 MiB < one full leaf): their A values move to the executable's printed A, their end-to-end relations run against E; same cases, same predictions, a separate commit.

## 9. Not claimed

Total process memory, RSS, stack, allocator slack; validation scratch of a parsed frame; the simulated medium; resident growth between frames (U4B: live objects + packed bytes); time. A change of the stored-byte representation re-derives the coefficients + reruns T1. A checkpoint over more than ≈ 3,000 changed rows exceeds the default 64 MiB: ids are random, so past ≈ 1,000 chunks per id-ordered kind one checkpoint after 1,024 operations rewrites nearly all of them ⇒ U4B writes chunks one at a time + keeps their references alone, or takes a smaller `tail_operations`.

## 10. E-A60 (accepted by consultant-84 as table steward; row for `U4-tables.md`)

C21/V04 drain (each close drain included) takes the longest already-waiting FIFO prefix within the active count + active-work bounds that can be realized as one V11 drain result (≤ 1,024 settled tickets) within one V01 frame (the complete canonical normal drain header, `blobs:[]` included, ≤ 16,777,216 bytes). The size test uses that prefix's actual pure result or exact E-A41 continued model prediction on the unchanged basis, never an internal batch wrapper, a guessed size or a sum of ticket ceilings. A proved E-A50 no-normal-header continuation runs as specified, never shortened for a nonexistent header. Discarded trials consume no effects, entropy, hooks, cuts or ceilings. Only the selected prefix executes; excluded tickets stay queued in order with all reservations, no new error, no intentional delay. Every admitted head fits alone. E-A20/E-A43 reservation, V16 pause + continuation, E-A50 termination + genuine diagnostic rules unchanged; no queue-size restriction, no change to explicit batches.
