# U4C Load, limits, compatibility (agent-read contract; v2)

Unit after U4B's landing, on `wt/u4c`. Duties: `docs/contracts/U4-store.md` § U4C (B1, B2, T2's rows for C, evidence 1–4); `docs/contracts/U4B-cost.md` § 1 (what waits for 730,000), § 3 (`batch_retained_bytes`), § 4 (what grows).
Tier: the limit profile + the compatibility check = kernel (a limit too small refuses work for good, a check that errs ships a format break); the numbers = data (U15 measures again on the deployed stack). Judged on v0: scientist-39
(`.scratch/u4/u4c/scientist-39.md`); what v1 leaves of its text: § 8. §§ 4 + 5 judged by consultant-99 + consultant-100 (`.scratch/u4/u4c/`), v2 = their findings ruled in.

## 0 What it decides

1. `service : Limits` + the inbox bounds (`Fvapi/Store/Profile.lean`): what U7 + U15 run the store with.
2. What the store costs at the expected load. Each number has one owner: a bar (§ 3), a rule (§ 4) or a trigger (§ 6). One machine, one version, one made-up library, one realized schedule: an alarm for capacity + a case that can be
   repeated; no service promise, no estimate of what users will see, nothing past the last stop.
3. The format's baseline (§ 5): a committed store that every later build must read, go on writing + give back.

## 1 The load

- L1 size. Unit = operations on record after the stock. The user's figure = under 1,000 recorded requests a day for two years = 730,000 requests; 233 of 256 operations of L2 leave a request record ⇒ 3,136 cycles. Stops (cycles, operations): S1 40, 10,240;
  S2 196, 50,176; S3 784, 200,704; S4 3,136, 802,816 (730,688 requests). Each prints what it holds: operations, request records, entries + revisions, rows, the most attempts of a row, generations, blocks + level of each stream, objects, bytes, mean batch.
- L2 mix, 256 operations a cycle: 80 lookup hits, 32 misses that open a row, 40 misses on an open row (16 hot keys), 32 check answers (input 200 B, every 8th 8 KiB, the 32nd 65,536 B), 24 requests (statement 40 B, every 8th 4 KiB, the 24th 60,000 B), 8 keyed
  requests (one creates, the rest repeat it), 12 row updates (claim, release, resolve, decline in turn), 23 issued references, 4 recorded failures, 1 admission (every 8th cycle a further revision). Kinds in a fixed permutation, sizes by the kind's own number in
  the cycle ⇒ exact shares; a caller without a row opens one in place of an update, one without an answer asks for one: realized counts are printed + used, never the planned. A guess at a small team's use: no conclusion rests on the shares; each kind's own
  cost stands beside them (b).
- L3 library: 2,000 entries before operation 1 (2 targets each, every 50th 32, one 256); ≈ 5,100 at S4. Archives + binaries are short texts: megabytes of a real one cost their size once (disk, the `owned` term of E-A40): U8 + U12 measure those.
- L4 the spine: one store grown by 64 callers without think time to S1 … S4, a dataset of its own; nothing else ever runs on it. At a stop: close, `zfs snapshot`; every window gets a clone + a process of its own ⇒ no window inherits another's rows, cursors,
  allocator or harness memory, no stop is a window's leftover.
- L5 the singles: a second store, one caller ⇒ one generation an operation, the same tape to S2's 50,176 = S2's matched partner (same operations, other geometry). Nodes of 128 children: past 16,384 blocks a directory has the three levels that it keeps up to
  2,097,152 ⇒ what a commit writes there differs from the one at 802,816 singles by the top node's children alone (≤ 49 a stream): measured here, no projection of the shape.
- L6 machine: `data/fvapi-bench/{spine,singles}` + clones, made by the runner with the pool's inherited properties; these, commit, binary, seed, limits, allocator settings (`bars.SERVICE`), slice caps + free space are printed first; no start below 200 GB free.
  Cold: spine + singles grow with `primarycache=none`, so nothing of them is in the ARC; a clone has `primarycache=all`; its first opening counts as cold only if the ARC's misses + the bytes read from the devices show it, else it is called `first`.
  Quiet = load < 2 at the start, no other project's unit in the slices until the end: for windows a, b, d; a window that was not quiet is run once more, both are kept.
- L7 windows, on each stop's clones (S1–S4) + the singles:
  - a `open`: twice (cold, warm), before anything is written: wall + CPU to the ready engine, objects + bytes read, RSS before, after, highest. Then the first commit apart (it writes every node of its streams again: `written = false` after an opening) + the next four.
  - b `alone`: one caller, the kinds in turn, 512 rounds (admissions 64; `provision` + `noop` 64) ⇒ each kind meets the same fill of the leaves; rows + answers that updates + issues need are made before, so no kind stands in for another. Submit → answer: p50, p95, p99,
    max; a commit's CPU (the scheduler's run time of every thread but the caller's), files, bytes, bytes of history nodes apart, file + directory barriers.
  - c `together`: 8, then 64 callers, 4,096 operations each; 64 again beside a reader that walks all rows once. Latency a kind, operations a second, commands a run.
  - d `steady`: 3,000 arrivals, exponential gaps of mean 200 ms; a time runs from the moment that an operation was due; lateness of the sender, backlog at the end.
  - e `flood`: 4,096 at once against the inbox, every other one cancelled: refusals = `busy` alone, > 0 of them, each ticket settled once; a queue + an inbox at their byte bounds: engine case `busy`, not here.
  - f `pages`: first + next page of each collection at 10 + 1,000 items, without other cursors + with 1,000 live ones, each on a root of its own (a commit between two); then to the limit: one more = `busy`, memory held a cursor; past their lifetime all are gone + the
    memory is back.
  Repeats: S1 + S2 are grown three times with three seeds, windows a, b on each; S3, S4 + the singles once, a + b twice at S3 + on the singles: the spread is known where it is cheap + stated beside the rest. An opening takes minutes at S3, half an hour at S4 ⇒
  windows c, e, f alone run at S1 + S2; S3 + S4 have a, b, d, the last stop c + f at once (P6) + § 4's test.
- L8 right answers: every answer is checked against what was asked (entry, row + its count, input digest, key → the first request's row), a stale basis is asked again + counted (> 100 for one operation = a failure). A ledger outside the store counts, a kind, what each answer
  told; at the end of every process: each collection read to its last page by its own protocol (`next_cursor`; `requests`: `next_position`; `changes`: `since` = the last seen), its length = the ledger's, one digest over names + items; the next opening shows the same digest, counters +
  root. One wrong, lost or doubled answer ends the campaign: no number of it counts.

## 2 Disk

Four figures, never mixed: bytes the store wrote (calls, retries apart); files + bytes on the dataset by kind of object, those that CURRENT reaches apart; `zfs get used,logicalused` once the pool's dirty data is written; bytes at the two devices (whole device, an upper bound).
What nobody reaches = superseded history nodes + generation records. Its growth a commit is measured on the singles (b, `nodes`) + checked against the layout: Σ over streams + levels of k edges, each 150 (segment) | 155 (history-node) | 154 (index-chunk) B + the digits of its blocks, count, first, last + bytes, + k − 1 commas: equal byte for byte for each kind at five fills of the leaf, else the
layout is not understood + no sum is formed. The two-year figure = that sum over 802,816 commits, given as an interval (all singles | batches as in d).

## 3 Bars (fixed before the first run; engineering ceilings, nearest rank ⌈p n⌉)

| bar | at | ceiling |
|---|---|---|
| B-alone | b, every kind but admissions | p95 ≤ 500 ms; p50 at S4 ≤ 2 × p50 at S1 |
| B-steady | d | p99 ≤ 1,000 ms (≤ 30 of 3,000 above), no `busy`, no backlog 10 s after the last arrival |
| B-memory | spine: signed ΔRSS / Δ stored bytes of each step S1→S2→S3→S4, at rest | ≤ 4 (K-resident's) |
| B-peak | a: (highest RSS − RSS at the start) / stored bytes | ≤ 8 (K-open-peak's) |
| B-open | a, warm, CPU: T(S(k+1)) / T(S(k)) | ≤ (ratio of N)^1.263 (2.4 a doubling) |
| B-lost | everywhere (L8) | 0 |

A miss = a finding: profiled, then fixed or put to the user; it is run again only where L6's quiet rule was broken. Printed without a bar: throughput, opening minutes (§ 6), first commit after an opening, admissions, disk growth, barriers, e's latency.

## 4 The limit profile

- P1 what must pass, alone, on a healthy store of any size up to S4's N, batched or single: one command of each kind with the largest input that U3's wire caps let in (body 786,692 B, check input 65,536 B); an update that names its own audit on a row of 1,024 attempts (user ruling Row history: more → the founder raises the limit); an
  admission with row + attempt, 256 targets with the longest names in print, 64 MiB of blobs. Larger archives, a verification profile above 256 KiB (it costs 48 B a byte in the certificate) = U8's, U9's, U12's rulings. No profile can promise what the record schemas alone would let in (a blob of 2^53 bytes).
- P2 `batch_retained_bytes` = the least power of two, at least 128 MiB, at which the shipped admission (E-A40's certificate + the frozen charges) takes every P1 command over the root of S4, the root of the singles + S4's root with the heads of 802,816 singles in place of its own (computed: the formula reads heads + totals), each also behind a
  full turn of accepted commands. Worked out beforehand for nodes of 128 children: the admission needs ≤ 510,440,207 B ⇒ 512 MiB expected; 256 MiB must refuse a P1 command, else it is taken (built: 512 MiB; the admission's own load, 48 B a printed byte + twice the archive, sets it on a store of any size ⇒ the dry run
  holds the same equality on a small one). The guard's time at that limit is graded again (user ruling SW-N8: 10 s of CPU).
- P3 `batch_commands` = `queue_commands` = 256, `queue_retained_bytes` = 2 × P2's, `reply_bytes` = `queue_reply_bytes` = 128 MiB (256 × the longest reservation, 425,675 B = 108,972,800), inbox 1,024 entries, 256 MiB. A full turn of 256 on c's tape stays under a second, else 128, then 64. c + d see no `busy`; e does, by the right name.
- P4 cursors. Charged today: each handle its whole view (4 B a stored byte + 256 an object …) + its list's slots, though the pages of a walk share one list + successive roots share nearly every object. Memory held in truth = one list a walk + what the store has replaced since. ⇒ `pinned_bytes` = the largest number (the charge counts no real
  byte: at S4 one view = 14 GB of it), `cursor_bytes` = 4 GiB (the lists if no two shared one), `cursor_handles` 4,096 (every hold of the read lock looks at each live cursor, 0.3–0.5 µs each: ≈ 1.2 ms a page at the limit; 65,536 were ≈ 20 ms, so eight readers at once never met that limit within a lifetime), lifetime 300,000 ms (a local policy; `docs/api.md` promises none; expired ones go at the next read, not by themselves). Then: one walk of S4's 577,024 answers by 1,000 (577 handles) passes; by 100 it meets `busy` at
  handle 931 + goes on once earlier pages expire: said in `docs/api.md` at U7. What none of these bounds = first pages built at the same time, a page asked for past its expiry, a value that a caller still holds: U7 admits readers, its row in `Tasks`. A charge that counts a shared list once = a change of C20 (deferred row).
- P5 tails = the largest number (R9: the service writes no checkpoints).
- P6 memory. The caps are charges, not bytes of the process: measured in a cgroup of its own at S4: at rest, the opener's peak, c + f at once, back at rest after expiry. The highest + a margin of a quarter = what U15 must give; over 20 GiB = a finding for U15's reservation (`Decisions` → Host).

`Profile.lean` proves `service.Valid` + the engine's own start conditions; its rules run as a test over prepared roots: P1's commands pass, each limit lowered by one step (half) refuses the case that set it, by its name.

## 5 Compatibility (B2)

- C1 baseline `tests/store/compat/v1/`: two small stores, `plain` without + `checkpoints` with checkpoints (cycles of them + a tail), each an archive `<name>.tar.xz` = `store/` (the files) + `world.json` (what the store must say: the blind suite's serial model after the tape + every object's payload, made from the inputs; every
  answer was held to it while the store was written); `baseline.json` = each archive's sha256 + what it holds; every record's name is its digest. Between them (`compat.py` looks for each in the files): all 17 kinds of record, rows closed +
  open under the same keys, a keyed request, revisions, attempts, a reused + a changed index chunk, files that nothing reaches; the four global streams + one row's attempts past 128 blocks = directories of two levels (a second level of evidence or of checkpoint chunks needs > 128 evidence blocks an entry or ≥ 65,537 items: said, not exercised).
  Written by the build that lands U4C; its commit, seed, clock + entropy tapes, limits + digest in `docs/qualification/`.
- C2 the check, `compat.py OLD NEW` (two drivers). A chain on one directory, a cold process a hop: OLD writes a store of its own from the tape; NEW opens it, says the same, goes on with every command kind + reads back; OLD opens that, says the same, goes on; NEW opens that. Each hop also admits an entry with `code` (E-A86) ⇒ both forms of an entry are read back by the other program. The same chain on a copy of each baseline store. What a store must say = the ledger of inputs + checked
  answers, never the other program's word. At each hop: every immutable file of before is there byte for byte (CURRENT is the one file that is replaced), a handle of an earlier process is refused (`invalid`), fresh pages are right, a second process meets `store_locked`. Until a release exists OLD = NEW = the build under test, printed as SELF: it
  shows that the check runs, not that two versions agree; the first release's program takes OLD's place at U15.
- C2b refusals, each on a copy, no file changed: an unknown envelope format, version or required feature on a reached record → `unsupported` naming it; a changed inner layout name or a field of the former chunk layout → `corrupt(payload)`; CURRENT changed → `corrupt(current)`; a missing selected file → `corrupt(node)`; a flipped byte → `corrupt(digest)`; a missing
  file that nothing selects → opens as before. Plants: a feature accepted, a revision dropped, a handle accepted, the last read left out: each fails its own check.
- C3 a build that fails C2 does not ship. A change of the format = a new object format beside the old one + a second baseline; the first is never edited. Order of a rollout: first a release that reads + preserves both, then the older rollback targets are retired, then writes of the new one; what a reader must know = a required feature on the generation's own envelope. Before the first release alone an erratum may add an optional member to a record in place (`docs/contracts/U4-tables.md` E-A86): both baselines stay as they are + are read as before; the check then also writes, reads + opens again a store that has the member; no program from before it goes back over such a store.

## 6 Triggers handed on (interval against threshold; an interval that straddles it counts as over)

- wall of an opening (a, the worst of cold + warm; also the singles' time an operation × the stop's N, since a store of single commits has twice the objects an operation): > 10 min at S3 or > 30 min at S4 → the deferred row "an opening that trusts a checkpoint" becomes a prerequisite of U15; a's profile (reading, checking, replaying, indexing) says whether that is the cure.
- unreachable bytes at two years (§ 2) × 4 > the dataset's quota → the GC row becomes a prerequisite; no quota yet: the critical quota is stated for U15.
- a kind's mean CPU a commit > 15 ms on the singles with more than half of it in history nodes (print + hash of those bytes, from a profile of the same run) → the width of a node is reopened.

## 7 Evidence, then close

A dry run of all steps at 2 cycles (tmpfs; stage `tests-store`) keeps the program alive + fires its plants: a lost answer, a right kind with a wrong entry, a page left out behind the first, a changed item after reopening, a changed baseline file, an unknown feature accepted, a limit one step too small. Raw records → `.scratch`; the table, the
realized tape (seed, counts, batch sizes) + the machine's description → `docs/qualification/store-load.md`; results judged by a `scientist` before § 4's numbers ship. T2 + evidence 1–4: a table names, a duty, the suite + case that discharges it.

## 8 Left of scientist-39's text

- Matched contrasts of history against entries against generations, an arm with incompressible blobs, a second large spine: they would explain growth; here growth is only bounded, U4B's grade (`tests/store/cost/grade.py`) explains it.
- Four time stamps an answer (due, in the inbox, durable, answered): queue-to-durable = the batch's barriers, printed a run; the engine gets no probe for them.
- Device-level attribution beside co-tenants, ARC controls beyond L6's counters, minute blocks + slopes of d: printed, not graded.
- A fault that a wide mix hides (its "1 % slow path"): the known rare paths are forced instead: first commit after an opening, a hot row of 1,024 attempts, the largest inputs of P1.
