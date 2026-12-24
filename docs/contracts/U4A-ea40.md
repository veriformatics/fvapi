# U4A E-A40: the active-work rule in full (contract v2; consultant-84 r1 applied)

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
| frame header + command values, attachments, staged sources the command owns, references | whole frame; queued: enqueue → settlement | carry μ (active) while it runs; queue (`retained`) while it waits |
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

E(P, K) = max(A(P), μ(P)) + W(P, K);  W(P, K) = base(K) + crossing(K, P) + Σ_{c ∈ P} held(c) + max_{c ∈ P} peak(c).

- A(P) = the frozen charges, unchanged: F (`chargedBytes`) for explicit commands, Σ ticket A for a prefix. μ = the same inputs in native units (an owned source byte = 24 B + its map entry).
- Reach (new walk, for W alone; A | F keep their own walks): from every reference of the command, every present object along every edge, each key once, going on with the siblings past an absent, mismatched or malformed object ⇒ a superset of what any later run of the command can read among present objects, whatever a guard walk stops at. It gives U = distinct keys, R = Σ record bytes, ρ = longest record, β = longest blob a reference can qualify (stored length = asserted length; absent: the asserted length; a length mismatch = a scan, no copy), d = Σ asserted bytes of the direct record references. A ticket that reaches an absent record is refused (E-A54, unchanged). An explicit command that reaches an absent record may meet it created by an earlier command of its batch ⇒ it takes the joined reach of the commands before it.
- Command facts: p = printed bytes (counted, not printed), a = printed bytes of its actor, type.
- Row facts, for the commands that read or extend a row (lookup-miss, row-update, admit with a row): k̂ ≥ attempt events, r̂ ≥ stored revision bytes, and the row's material (origin → audit → content → blobs, the resolved audit likewise) joined into U, R, ρ, β. Sources: the row it names (current open row of the keys for a miss) as it stands now; plus what the commands AHEAD of it (earlier in the batch, or waiting) can do: for each command ahead that touches a row or can create one, its own k̂ + 1, r̂ + p + fixed, material (an update may reopen a closed row, E-A18; a miss may create the row; a resolution stays, E-A33). A named row absent now + no creator ahead = 0. k̂, r̂ stay the current row's values when the expected revision is already passed (the guards still read it).
- `request`: the returned snapshot = the static ceiling of a row revision without a resolution.
- held(c) = printed new-record bytes N(c) · (one cons + live-edge share) + reply share + fixed state + map insertions · 64 levels · node (domain: < 2^26 objects) + index edits · two part spines + reads · U + decoded payloads · d + the attempt directory (k̂ + 1 children per level bound).
- N(c) = fixed bytes of the type's records, event + stream items + the command's text (p, a) + r̂ where a revision is rewritten.
- peak(c) = walk state · U + task + decoded references · R + decode · max(ρ, N(c)) + hash input · β + attempt re-read · k̂ + fixed.
- base(K): 4 streams × Σ over levels min(1,024, children) · (24 · edge width + live-edge share); segments; generation record; the largest node's decode (also for every node a cold `prepareDirectory` re-encodes after a reopen); live-set copies ≤ min(live objects, touched keys · height) nodes; program; fixed.
- crossing(K, P) = 0 while no kind can cross (tail count + |P| ≤ `tail_operations`, tail bytes + |P| · 1,404 ≤ `tail_bytes`); else Σ over kinds: dirty items · item cost (encode, chunk bytes, decoded edges, live-set copies in + out) + every part's descriptor + directory + checkpoint record; dirty items ≤ min(1,024 · parts after the edits, 1,024 · (parts without a stored chunk now + 2 · new edits), the kind's total from the O(1) history counters).
- K = 4 heads (count, blocks), per kind (tail count, tail bytes, parts, parts without a stored chunk), history lengths, live-object count, queue length.

## 5. Certificate + selection

- Enqueue: K̂ = K after everything ahead: per waiting command + its own ≤ 1 item + 1 block per stream, 1 tail operation, 1,404 tail bytes, its edits; then rounded UP: a stream's last leaf full (1,024 children), number widths ≥ 8 digits, live objects ≥ 16,384 (then doubling), queue length in steps of 1,024. The certificate = the command's load (held, peak, facts for the commands behind it). Accept iff max(A, μ) + W([c], K̂) + ticket bytes ≤ limit.
- The certificate bounds the ticket ALONE at the head of the queue: every quantity in W is monotone in its majorant; a drain's K ≤ K̂ (settled predecessors ≤ all predecessors; a crossing resets a tail, never raises it; an old full leaf leaves the spine). No claim about a longer prefix.
- `drainPrefix` = the longest prefix P with |P| ≤ min(`batch_commands`, 1,024), ΣA(P) ≤ limit (today's selection) and, beyond its first ticket, max(ΣA, Σμ) + W(P, K) ≤ limit with the exact K. The first ticket always runs (progress); that it fits = the property tested by T3, proved in U19P.
- Later staging, suffix + completions cannot raise the drain's work: map heights use the fixed domain bound, a drain reads the waiting list up to its prefix, `completed` is prepended (no copy), sums are folds; a ticket's accepted-id cell is part of its own queue charge.
- Pure drains gain the model backend's retry: a prefix whose reply exceeds the reply arena or a 16 MiB frame gives up its last ticket until it fits (one ticket always fits its own ceiling, E-A20).

## 6. Admission order

- enqueue: transport + schema → duplicate id (usage) → cancelled → active-work analysis (reach, load, μ, A) → 16 MiB reply ceiling → `enqueueTicket` as today (batch_retained_bytes, then the queue capacities, then driver_reply) with `retained` = A + ticket bytes; E over the limit = the same `busy(batch_retained_bytes)` at the same place. The command decode of today leaves (theorem: after `validateTransport`, `DevCommand.decode` never answers `usage`; every other failure is discarded there today).
- Own audits: looked up on demand when a key is absent from the staged data (`= viewOver staged (audits)`), never encoded ahead for the whole queue.
- apply / batch / modelBatch: count limit → active-work test → F test as today → writer.
- Arena: the reach walk stops before a step whose cost exceeds what is left: per new key, per edge occurrence, per decode (∝ stored length). Its coefficients are the ones in W + μ ⇒ a stop is a lower-bound witness of E > limit. It runs first ⇒ the guard walk that follows holds only keys the arena has paid for.

## 7. Evidence in U4A (each check red before the code or fired by a plant)

- T1 `tests/store/model/active-work.py` + an executable that runs the shipped `serve` loop and prints A, μ, W, E per writer frame before it runs (values only, nothing kept): the exact native observer (`fresh-observe.py`) measures the frame's fresh peak in the same process. Pass: peak ≤ W on the pure backend for every apply, batch, enqueue, drain, close pass of the registered cells; held input measured apart ≤ μ. Cells: every M4 shape × sizes; every command type, accepted + refused; batches 1–1,024; text 1 B–64 KiB, escape-heavy; leaves at 1, 512, 1,023–1,025 blocks; first + later crossings, a crossing by a command without edits, dirty split / merge / borrow; attempts 0–512; closures to 10⁴ keys, wide + aliased; a pin on the old root; the consultant's sequences (a receipt that names the batch's coming answer + a large offered blob; a reopened declined row then a miss; a mismatched blob; 1,025 noops; 257 resolved updates; many retained completions; a long suffix).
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
