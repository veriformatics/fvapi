# U4A E-A40: the active-work rule in full (contract v6; consultant-84 r1–r3 applied, each finding red first; wired)

Tier: kernel. Governs: tables E-A40 (+ E-A19, E-A20, E-A21, E-A34, E-A41/41b, E-A48, E-A50, E-A54, E-A55; lane `docs/contracts/U4-tables.md`). User rulings: "Keep the rule, prove last" (the full rule is built + tested in U4A, its proof = `Tasks` U19P, on the final storage), Row history, Admission walk (`Decisions` → Store). No wire, limit or blind-suite change; table clarification E-A60 (§ 10). Facts = lane 86b0f592.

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
| a file that already lies where an object goes (a reused orphan) | while it is read | nothing: the model compares it with the job as it is read (`ModelIO.compared`; theorem `afterReads_verdict`: the same answer as comparing all the bytes read, whatever pieces the reads give; an end reported before the file's size is refused, S06); a native engine owes the same (U4B: block by block) |
| a file's write | one job at a time | nothing: a whole write shares the job's list; short writes (faults) copy into the simulated medium |
| simulated medium: inode + binding tables, windows, the bytes written to them | model backend alone | device residual, measured (T1m) |
| events, counts, acknowledgments, stop data | model backend alone | `observation_limits` (E-A59) |

## 4. The envelope

Executable = `Fvapi/Store/ActiveWork.lean` (every name below); unit = § 3's; `Nat`, no limit read by a coefficient. The admission test = the frozen charge (A of an enqueue, F of an explicit command) ≤ limit, unchanged, and E ≤ limit, one more test in front of it. E(P, K) = `envelope basis (sum of the commands' loads)` = μ + W, in seven terms (`Terms`): `load` (the frame, what each command leaves held, the largest per-command peak, the generation, a queue's list cells), `nodes`, `due`, `widest`, `paths`, `live`, `rebuilt`.

**Reach** (`walk`, `reachOf`): from every reference of the command, every present object along every edge, each key once.
- Every reported key counts, absent + mismatched ones too: the guards list it.
- A record's stored length L is charged before its decode, also when its reference gives another length or kind (the guards' `recordView` decodes whatever the key holds); the 48 per byte cover the decode + its list of references. A decoded record then counts its references + 1. One that fails (length, kind, decode, schema) counts ≤ L / 84 + 1 (a canonical reference prints ≥ 84 bytes) + ends the root, as it ends the writer's walk.
- A blob of the asserted length costs that length; another length = the key alone + the end of the root (E-A54's no-loan rule). An absent blob costs its asserted length to a ticket (a later stage can supply it), nothing to an explicit command.
- An absent record: a ticket gets no certificate (A refuses it as well, E-A54 (3)); an explicit command walks on, + its reach is `absent`: another command of the batch can supply the key, whatever kind the reference claims (the guards decode what they find there).
- Counted: keys U, edge occurrences T, the longest record ρ, the longest blob β, the largest sum δ of the three blobs one profile check decodes, the bytes O no installed object backs (E-A55's rule behind a waiting ticket). `Reach.cost` (while the command runs) = 512 U + 256 T + 48 (ρ + δ) + 4 β; `Reach.kept` (to the frame's end) = 24 O + 512 U + 256 T: the guard's key + ownership lists of every command live together, so do the live set's entries + edges.

**Load** of a command (`loadOf`; text p = its printed bytes, a = its actor's; S = 640 ≥ a record's printed bytes besides its caller's text, every number at full width):

| Field | Bound |
| --- | --- |
| `unmet` → `met` | 1 for an explicit command whose reach is `absent`; over a batch `met` = `unmet` × `Reach.kept` + `Reach.cost` of all its `reach` fields together: the guard F behind the writer walks every command again over all the batch left, in any order (also one before its supplier), + holds the key lists of all commands at once |
| `held` | 2 × the decoded command + `kept` of its closure + `kept` of its new records' (≤ 8 + 3 per attempt keys, ≤ 32 + attempt-node edges) + 16 × (the payloads the parsed command keeps + the row's bytes + outcome bytes) + 384 per attempt-node child + 8,192 |
| `written` | printed bytes of its new records: 4 S + 2 a + p (audit, event, stream items, origin + first revision or answer), a miss + S + a + p, a revised row r̂, an attempt's fact + segment + rewritten directory nodes; × 24 to the frame's end |
| `peak` | `Reach.cost` of closure + row + new records (a new record's long text costs 16 per byte, its scaffold 48) + 16 × (p + revised row + attempt node) + 24 × min(p + revised row, 65,536): a field's check takes one string apart, one list cell a character, + no decoded string is longer (`maxStringBytes`) |
| `inserts`, `rebuilds` | map insertions; index edits, those of open misses, idempotency keys + entry heads three times (two overlays, the seal) |
| `objects`, `links` | what the maps + the live set can grow by; live entries added or recounted |
| `events` … `changes`; `open_` … `postings`; `itemBytes` | ≤ 1 new item per layout stream; edits per index kind, targets ≤ min(256, entry bytes / 128 + 1); the edited items' printed bytes |
| `reach` | what an absent record can reach once this command has run: its own closure, new records + the closure of the row it revises; never the reach of the commands before it, so the sum over a batch holds each contribution once |
| `row` | the row it leaves: attempts, bytes, the bytes of its resolved statement, closure |

Row facts (`rowRead`, `RowFacts`): the row the command names or coalesces into as it stands now, joined (max) with every row a command ahead leaves. An update keeps the resolved statement + replaces the other text (r̂ = statement + p + 2 S + a, so updates in a queue do not add up), adds one attempt; its own closure joins once, with the resolution. A creating command leaves a fresh row whose origin carries the command's text. A keyed request whose origin exists = a replay for good (it writes no row); keyed + replayed requests count ≥ a new row, so equal requests in a queue get equal bounds (blind C20).

**Room**: `none` = parts of E already exceed what is left, or a ticket names a record without bytes. A walk can meet the key of any audit the commands of its view name + has it encoded then (E-A54 (1)) ⇒ room for the largest of them (`auditCost`: the batch's | the waiting commands', `Load.audit`) is set aside before the first lookup; a command's own lies in its base. Order: the command's own bytes; then the walk of its closure against the rest; then the walk of its row against the rest less the closure's additive parts (the longest objects count once: subtracting them twice would refuse work that fits); a batch passes on what its earlier commands hold; checkpoint sizing gets what loads + nodes leave. A limit below the frame's 212,992 bytes refuses before the first lookup.

**Frame terms** (`terms`):
- `nodes`, per touched stream (`streamCost`): the spine's nodes, children · (24 · (168 + 4 · digits) + 384) + a segment's skeleton; a stream not written in this lineage is encoded whole, one node at a time ⇒ a full leaf.
- `due` (`crossing`, `dueOf`): a kind is due when its tail + the new events can pass `tail_operations` or `tail_bytes` (832 B = the longest event). 28 per printed byte of the changed parts = the parts changed now (summed exactly) + min(unchanged bytes, 2 · edits · w) + a chunk header per part that can split off + every edited item once over all kinds; the chunk directory whole; the record. w = the widest unchanged part; when the commands before can bring a checkpoint of their own (their events + these pass the limit from zero), w = (5 + edits / 512) · the widest part + the edited items: a later part is a run of ≤ 1,024 items over parts of ≥ 512 but one.
- `widest` = 24 × the longest chunk, directory node or segment, once more while it is built, printed, read back.
- `paths`: ≤ 2 h(n) + 1 nodes per insertion (h = `Cost.heightBound`, proved: `FvapiProof.Store.TreeHeight`), ≤ every node of 12 maps twice.
- `live`: the live set's recounted + new entries alike, ≤ 3 nodes' worth per live object. A certificate counts besides, per operation ahead, 24 directory nodes it can add for good (one a level of each stream) + the parts of one more checkpoint.
- `rebuilt`: ≤ 2 × 1,025 cells + four paths of the parts' map per application, ≤ every item + part of 6 versions.

## 5. Certificate + selection

- `certify`: E of the ticket alone at a K̂ that bounds every state its predecessors, later stage operations + a longer suffix can leave (E-A34, E-A40): blocks, counts, tails, edits, item bytes, objects, rows + entries + the waiting commands' sums; the last leaf full (1,024 children), upper nodes ≤ every node below, digits ≥ 8 + 1, live objects + index items rounded up to a power of two ≥ 32,768 (smallest step that holds a queue of twice the first ticket's bound: 2 × 30.9 MB ÷ ≈ 109,800 B a ticket ≈ 563 tickets → ≈ 21,500 live objects; at 16,384 the 431st equal ticket met the batch bound before the queue's, two C20 cases red), the waiting list's copied cells in steps of 1,024. Rounding ⇒ behind any other ticket, equal tickets get equal certificates unless a checkpoint or the next 1,024 cells come between them; the first one's is lower by what the installed view backs (E-A55), at an empty store by nothing. A ticket's `unmet` = 0: nothing can supply its records later.
- Map heights: 2^42 − 1 nodes, the most a 47-bit address space holds at 48 B each (physical premise: the count of staged objects has no other bound).
- Term by term E(ticket, K at its drain) ≤ its certificate, the unrounded counts of live objects + index items included. Checkpoint term: without a checkpoint in between, parts only move from unchanged to changed (≤ 2 per edit, none wider than the widest unchanged one) + bytes are conserved up to one header per split; with one, w above covers every run; posting items use the entries to come (256 each).
- The ticket keeps its load; `PendingTicket.held` = A + the decoded command + 512 bytes for ticket, load + cells (R3).
- Selection (`drainSelection`): `drainPrefix` (count, ΣA, ≤ 1,024 tickets = V11) cut to the longest prefix with E(prefix, exact K) ≤ limit, never below one ticket: an accepted ticket runs (R5). That its E fits = the property T3 tests, U19P proves.
- `completed` is prepended (ids unique), sums are folds, a drain never copies the waiting list. A poisoned store settles `drainPrefix` without a selection: every answer is `unavailable`, nothing runs.
- Pure drains gain the model backend's retry: a prefix whose own drain header exceeds the reply arena or a 16 MiB frame gives up its last ticket until it fits (one ticket fits its own ceiling, E-A20); never on the inner batch's header.

## 6. Admission order

- enqueue: transport + schema → duplicate id (usage) → cancelled → `certify` → A → 16 MiB reply ceiling → `enqueueTicket`; no certificate = the same `busy(batch_retained_bytes)` at the same place. No command decode (theorem: after `validateTransport`, `DevCommand.decode` never answers `usage`; every other failure was discarded there).
- Own audits: looked up on demand when a key is absent from the staged data (`= viewOver staged (audits)`, theorem), never encoded ahead for the whole queue.
- apply / batch / modelBatch: count limit → E → F → writer. A drain's inner batch runs no E test.

## 7. Evidence in U4A (each check red before the code or fired by a plant)

- T1 `tests/store/model/active-work.py PROBE DRIVER BLIND [CELL …]`: every registered cell is played twice with the same seeded commands: by `fvapi-store-active-probe` (the shipped `DevRuntime.serve` loop; before each writer frame it prints the terms, A | F, the loads) unmeasured, then by the shipped driver under the exact native observer (`fresh-observe.py`: the fresh peak of one `serve`). Per frame:
  - equal replies in both plays, the registered outcome; one probe line per frame; every frame measured; the planned number of frames;
  - ran or accepted: μ + peak ≤ E, μ = the decoded commands + 24 per staged byte they own;
  - refused by the active bound: peak ≤ limit + the peak of its cancelled twin (same parse + checks, no analysis) + 4,096 (T1r: at a limit of 1 byte, of 8 MiB, one byte below its own envelope; at the envelope itself it is accepted);
  - a ticket leaves ≤ 24 per waiting ticket + its 512 + 160 rewritten; a drain beside 1,000 completions | 1,000 later tickets peaks no higher than the next one beside none;
  - an explicit frame refused by the bound: peak ≤ limit + 4,096, a second command's 65,536-byte principal included.
  Cells: every command type explicit (`batch`, `apply`), queued + drained, all in one batch; refusals (records + blobs of another length or kind, an absent record 42 times in one batch, stale bases, invalid texts); texts of 1 B–64 KiB, plain, multi-byte, control characters, in requests, resolutions carried by later revisions, reasons; 4 MiB blobs, one staged after its enqueue; batches of 1–1,024; leaves at 1, 510, 1,017–1,025 blocks; first + later checkpoints, posting parts past 1,024 items, open-miss parts that shrink below 512; attempts 0–512 (1,022 when named); closures of 256 targets, 10,240 evidence records, as many references to one, a profile of dense documents; records + an answer that the batch itself supplies; changes of a row whose creator waits; 1,025 noops, 257 resolutions, a close in three passes; a pin on the old root; the M4 cohorts.
- T1m the same on the model backend (`model/…`), its simulated files + events inside the measured peak: every command type right after an open; the first batches at 200 blocks read back; a batch of 16; a queue; an operation paused (objects staged | root current) + continued, both frames together under one E; a write that fails; a record of 786,772 bytes; longer orphans at the path of a small object + of that record; an equal 1 MiB file reused; a run that ends in a driver diagnostic (E-A50). The files' own copies (24 B a byte written, where the simulation does not share them) lie outside E: at leaves far past 200 blocks they would pass it.
- T2 usefulness: blind suite 5,220/5,220; under the default profile (64 MiB) at a full leaf one drain takes 64 small requests, the queue takes a request of 64 KiB ASCII statement + 64 KiB ASCII note + an admission of 8 targets (cell `leaf/full`). Out of reach until U4B packs bytes: a request of 2 × 65,536 control characters (786 KB printed) runs alone (≈ 58 MB) + is refused in the queue under 64 MiB.
- T3 `tests/store/model/active-terms.py PROBE BLIND [--seed N] [SCENARIO …]` (seeded driver histories, no memory measured): 24 scenarios (+ 2 slow) = every command type, valid + invalid, over small stores, leaves + answers across 1,024 blocks, postings + rows past 1,024 items per part, merges, reopened stores, tail limits 1–1,200, prefixes of 1–1,024, limits 40–64 MiB, tickets behind creators, late bodies, records the batch supplies under any kind, equal tickets, tickets at an empty store, drains that take some of the waiting, a checkpoint between a certificate + its drain. Per frame: the admission = the printed numbers; each of the seven terms kept at enqueue ≥ the head's exact one at its drain; each of the 18 parts of a kept load ≥ the same command analyzed at its drain; the selection = a linear search; new records, nodes, checkpoints, objects ≤ the terms that pay for them; the closures the guard behind the writer walks ≤ the charged ones; behind every committed frame, index by index, a next ticket's checkpoint ≥ the same one priced after that frame; 24 equal tickets one bound; a refusal leaves queue, blocks + live objects equal. The priced chunk directories = the production builder's up to 1,048,577 chunks.
- T4 `tests/store/model/active-work-plants.sh [terms|memory] [PLANT …]`: 19 plants, one exact replacement each, every one named by the check that owns it: leaf rounding, the commands ahead, a later checkpoint, changed parts, chunk directory, attempts behind an update, text behind a creator, a supplied record, new directory nodes, a late blob, a certificate over today's state, a selection of one, equal requests (T3); a failed record, a copied file, ticket cells, a late analysis stop, copied completions, a second copy of every written object (T1).
- Margins per cell (E ÷ (input + peak)), the plants' firing + the change law = `.claude/rules/active-work.md`.

## 8. Code + existing proofs

- `Fvapi/Store/ActiveWork.lean`; `Queue` (loads, selection, prepended completions, folds); `DevRuntime` (five sites); `DevState.Deferred.queued`, `ModelIO`'s read (§ 3). A + F, their cut (SW-N8) + their theorems stay byte-identical: the envelope is one more test in front of them, the new selection a prefix of the old ⇒ `drainPrefix_le`, `drain_charge_le`, N8Cut keep their content.
- `FvapiProof/Store/ActiveSites.lean` = the wired sites against the code they replaced: `auditView_eq` (= `viewOver` the own audits); `decode_kept`, `validated_command`, `enqueue_parses` (behind the transport check no command fails as `usage` ⇒ the dropped parse changed no answer); `overBudget_spec` (an explicit frame passes ⇔ E fits + the frozen F does); `certified_spec`, `enqueue_accepts` (an accepted ticket: the frozen A over the same view, an envelope ≤ limit, appended with its load); `drainSelection_spec` (a nonempty prefix of `drainPrefix`, fitting or a single head), `longest_max` (the longest one, for a test that keeps failing once it fails: that `fits` over growing prefixes is one = owed at U19P, T3 compares with a search of every count up to 64 tickets); `settleTickets_completed` (= the frozen settlement on every input: same refusals + waiting, completions a permutation); `evaluationStart_accepted` (a pause lists the same ids); `afterReads_verdict` (§ 3's comparing read).
- The executable names what U19P must bind to: the certificate, `envelope`, the selector, all called by the sites. U19P = the ledger of § 3 as definitions over the production functions' stage values (size function per type, live range, transfer), the theorem that every permitted run's ledger ≤ W, § 5's certificate theorem, the growth of `fits` along a prefix (`longest_max`'s premise); physical layout, compiler liveness + RSS = the residual measured by T1.
- The earlier E-A40 proof parts (C1 roots, C8a frames, C8b windows, cost twins) describe an older driver; their requalification moves from U4A's close to U19P, which keeps, rebinds or replaces each obligation by name.
- MAIN's exact-threshold scripts (`post-writer-guard.py`, `enqueue-sources.py`, `resident-views.py`) grade A through the batch budget (TOP 4 MiB < one full leaf): their A values move to the executable's printed A, their end-to-end relations run against E; same cases, same predictions, a separate commit.

## 9. Not claimed

Total process memory, RSS, stack, allocator slack; validation scratch of a parsed frame; the simulated medium; resident growth between frames (U4B: live objects + packed bytes); time. A change of the stored-byte representation re-derives the coefficients + reruns T1. A checkpoint over more than ≈ 3,000 changed rows exceeds the default 64 MiB: ids are random, so past ≈ 1,000 chunks per id-ordered kind one checkpoint after 1,024 operations rewrites nearly all of them ⇒ U4B writes chunks one at a time + keeps their references alone, or takes a smaller `tail_operations`.

## 10. E-A60 (accepted by consultant-84 as table steward; row for `U4-tables.md`)

C21/V04 drain (each close drain included) takes the longest already-waiting FIFO prefix within the active count + active-work bounds that can be realized as one V11 drain result (≤ 1,024 settled tickets) within one V01 frame (the complete canonical normal drain header, `blobs:[]` included, ≤ 16,777,216 bytes). The size test uses that prefix's actual pure result or exact E-A41 continued model prediction on the unchanged basis, never an internal batch wrapper, a guessed size or a sum of ticket ceilings. A proved E-A50 no-normal-header continuation runs as specified, never shortened for a nonexistent header. Discarded trials consume no effects, entropy, hooks, cuts or ceilings. Only the selected prefix executes; excluded tickets stay queued in order with all reservations, no new error, no intentional delay. Every admitted head fits alone. E-A20/E-A43 reservation, V16 pause + continuation, E-A50 termination + genuine diagnostic rules unchanged; no queue-size restriction, no change to explicit batches.
