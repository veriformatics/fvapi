---
paths:
  - "tests/store/model/a5-cases.py"
  - "tests/store/model/A5Seam.lean"
  - "Fvapi/Store/BasisIndex.lean"
  - "Fvapi/Store/A3Overlay.lean"
  - "Fvapi/Store/Seal.lean"
  - "Fvapi/Store/Startup.lean"
---

# SW-A5 targeted cases + seam (`tests/store/model/a5-cases.py`, `tests/store/model/A5Seam.lean`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/a5-cases.py DRIVER .lake/blind [T1 T3 T5 T6 T7 T11 T12 T13 T14 TR]`; rc 0 = every
  selected case passed, 1 = a case failed (its error printed), 2 = usage. Cases = the `| SW-A5 |` test clauses the
  blind suite of record leaves partial or undriven (researcher-35) + TR (the startup-built index past the head, after
  close + open); each case's commands + expected tags = the file's docstring. Setup + accepted commands go through the
  blind suite's oracle-checked World (its SerialOracle models historical + working bases); refusals = raw sends.
- Seam (exe `fvapi-store-a5-seam`: `lake build fvapi-store-a5-seam && .lake/build/bin/fvapi-store-a5-seam`, rc 0 iff
  every asserted row passes) = the clauses no native route reaches (T8 malformed groups, T9 MAX): the twin
  `basisInvalidA5` over `BasisIndex.ofState` (observed over a serial step's NEW events) beside the frozen
  `basisInvalid` on hand-built states. 8 grid rows (24,340 cases: committed groups 1…G + NEW working events at G + 1,
  every lookup / check / semantic-failure basis over the box generation 0…G + 2 × operation 0…H + 1 × catalog
  0…C + 1, decision op H | H − 1, store ±, expected C | C − 1 → twin = frozen); 12 MAX rows (generation | operation
  at 2^53 − 1 and 2^53 → twin = frozen = stale); 4 malformed rows (a gap, a later repeat, an empty head group,
  descending: startup's grouping guard, `Startup.lean` `generationGroups … ≠ List.range' 1 state.generation`,
  refuses each = the twin's domain premise; twin vs frozen on them = INFO lines, no verdict).
- A5 is a proved refactor (`basisInvalidA5_eq`) ⇒ the cases pass on pre-A5 drivers too (4ca56f8e: all ten pass); the
  seam links the twin, so it has no pre-A5 build: the credit of both = the mutants they kill. Firing record (mutants
  = workspace-only patches of the final SW-A5 tree, frozen in `~/gate/fvapi-a5mut-NAME`; shas = driver | seam):
  clean ae34a130 | 68029804 = all pass; obslast 8ef6b103 | ce32892a (the overlay's observe advances no last entry) =
  T6 + grid-genesis-working grid-entry-working; sealmap 91c6cc96 (the shipped seal extends the index by no NEW event)
  = T1 T3 T12; seallast a6c6c8ab (the seal keeps the root's last entry) = T1 T6; sealhead 42e3ca38 (no `withHead`)
  = T11 T13; startidx 3be77cd3 (startup's index = {}), startgroups a1e59b72 (no group map), startlast 9ccdec26 (last
  entry 0) = TR; catlt f0b769c7 | 2d0911d8 (`lastEntry < op` for ≤) = T1 T3 T7 + 7 grid rows; workge 6e94f763 |
  1a5af248 (working arm `headOp ≤ op`) = T11 + 6 grid rows; workcur a6f18bbe | 51e42949 (working arm also needs op =
  current) = T5 + 3 grid rows; semgen ae87935e | 746afa97 (a semantic failure's generation = the head's alone) = T13
  + 4 grid rows; firstwins c3b57576 | 677dd7c6 (the map keeps a group's first op) = T12 TR + grid-groups-working;
  nomap 26161937 | 5c4e1575 (no committed map lookup) = T3 T12 TR + grid-groups-working; every other (case, mutant)
  passes. Seam rows killed = the 8 grid rows. Survivor: nohead 693e996f | ce55a5dc (the head shortcut skipped) passes
  all = equivalent by construction (the head group's point is in the map on every sealed or reopened root; ruling owed
  by a non-author, `.agent/review.md` row 69). Uncredited: T14 (refusal rank: no SW-A5 line moves the guard's rank),
  the 12 MAX + 4 malformed rows (no mutant reaches them).
  Rerun on the SW-A8 tree (lane 466767b5; SW-A8 edited the overlay's observe (+ `descNew`) in A3Overlay.lean; anchors
  unmoved; `~/gate/fvapi-a8a5mut-NAME` = the `a5mut` rows of `.scratch/u4/w3/storewalk/a8/a8c-patches.py`; shas =
  driver | seam): clean 1f57a8f6 | 3e5f279d all pass; obslast b1ea5a75 | 1be39487, sealmap f146aec4, seallast
  bad8c921, sealhead 1c656d15, startidx 974902f8, startgroups 9d07e5e9, startlast 8547eb59, catlt ed65b74f |
  d77008f7, workge 702116a7 | bbf11f4f, workcur 8738c9b9 | 90dcd2b6, semgen 1b39603c | 63c7da30, firstwins 4d9a42ec |
  12f25eea, nomap 642258d5 | b59f327f = the kill sets above, case + seam row alike; nohead 448c0ece | 962e5fd4
  passes all (the same survivor).
- The mutants regenerate from `.scratch/u4/w3/storewalk/a5/a5c-patches.py` (`list | check DIR | apply NAME`; build +
  freeze recipes `a5c-build-job.sh` + `a5c-build1-job.sh`, beside the SW-A5 M4 plants and the a1/a2/a3/a7
  re-derivations); scratch until the `.agent/deferred.md` row "Section A case mutants + M4 plants" lands.
- Change law: an edit to a5-cases.py, A5Seam.lean or the code they cover (`Fvapi/Store/BasisIndex.lean`, the overlay's
  `basis` field + observe in `A3Overlay.lean`, the shipped seal's `basisIdx` in `Seal.lean`, startup's `basisIdx`
  in `Startup.lean`) reruns both on the clean driver and on every mutant: each case still passes clean and each kill
  set holds. An edit that is comment-only, or that leaves the clean driver's (for the seam: the seam binary's) sha256
  unchanged, reruns nothing: the cases grade compiled behavior alone.
