---
paths:
  - "tests/store/model/a2-cases.py"
  - "Fvapi/Store/PointSidecars.lean"
  - "Fvapi/Store/A3Overlay.lean"
  - "Fvapi/Store/Seal.lean"
  - "Fvapi/Store/Startup.lean"
---

# SW-A2 targeted cases (`tests/store/model/a2-cases.py`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/a2-cases.py DRIVER .lake/blind [T1 T2 T3]`; rc 0 = every selected case passed, 1 = a
  case failed (its error printed), 2 = usage. Cases = the `| SW-A2 |` test clauses the blind suite of record leaves
  undriven: T1 = C12 + C16 (model: a miss's answer id and row id both stay allocated across close + open; tape
  [x, y, x, y, z] ⇒ the fresh request takes z), T2 = C14 + C21 (pure: one batch, caller A takes x, caller B's
  candidate x collides with A's same-batch id), T3 = C15 (pure: a miss refused on its answer draw reserves no id; the
  same batch's request takes x). Every batch goes through the blind suite's oracle-checked World.
- A2 is a proved refactor, so the cases pass on pre-A2 drivers too: their credit = the mutants they kill. Firing
  record (lane f1ffee5a; mutants = workspace-only patches of the clean tree, frozen in `~/gate/fvapi-a2mut-NAME`):
  clean b3dd2ba3 + pre-A2 ad2aba4a = T1, T2, T3 pass; noorig a57b1b50 (`PointSidecars.extend` skips NEW origins) =
  T1 + T2 FAIL; noans 2d27ec18 (skips NEW answers) = T1 FAIL; startnone a79a7f0f (`reconstruct` points := {}) = T1
  FAIL; ovpoints 0c7dd214 (`A3Overlay.extend` keeps the old points) = T2 FAIL; every other case passes on each mutant.
  sealnone 07ea1d1b (`sealBatchPoints` keeps the old points) + noidem 24109474 (the overlay skips NEW idempotency
  bindings) pass T1–T3: the 4 blind cases below kill them (sealnone = D06-shared-committed-staged-namespace FAIL,
  noidem = C21-batch-created-replay-reject-following-success FAIL; noorig fails D06-shared too; noans, startnone + ovpoints pass all 4). T3 (C15) kills none =
  characterization, uncredited: no SW-A2 line reaches it (the refused miss yields no proposal; `preparedLoopBy`
  keeps `state` + `ov` on a refused decision).
  Rerun on the SW-A7 tree (lane 9e2713ff; SW-A7 edited PointSidecars.lean + A3Overlay.lean: the sidecars also carry the
  attempt facts): clean 08a57500 T1–T3 pass; mutants re-derived as `~/gate/fvapi-a7a2mut-NAME` (noans' anchor moved:
  the answers fold now ends in a comma; sealnone, startnone + ovpoints keep the A2 id sets alone, the facts
  untouched): noorig 4480d7f9 T1 + T2, noans 0ed885af T1, startnone c68f2750 T1, ovpoints 46bfaa31 T2 FAIL; sealnone
  88dcc0b9 + noidem af58578f pass T1–T3; blind4: sealnone = D06-shared-committed-staged-namespace FAIL alone, noidem =
  C21-batch-created-replay-reject-following-success FAIL alone = the record above.
  Rerun on the SW-A1 tree (lane 3316b281; SW-A1 added the entries + receipts sidecars to PointSidecars.lean and the
  `.entryHeads` join to `A3Overlay.extend`): clean 4ca56f8e T1–T3 pass; mutants re-derived as
  `~/gate/fvapi-a1a2mut-NAME` (`.scratch/u4/w3/storewalk/a1/a1c-patches.py` rows; ovpoints' anchor moved: the points
  field now ends in a comma): noorig 835c649a T1 + T2, noans 5f40aefe T1, startnone 641bd4ee T1, ovpoints c66d8adb
  T2 FAIL; sealnone 30177684 + noidem 40335ff0 pass T1–T3; blind4: sealnone = D06-shared-committed-staged-namespace
  FAIL alone, noidem = C21-batch-created-replay-reject-following-success FAIL alone = the record above.
  Rerun on the SW-A5 tree (lane 56ec1760; SW-A5 edited `A3Overlay.extend` / `observe`, `sealBatchPoints`' and
  `reconstruct`'s records (+ `basisIdx`) ⇒ sealnone + startnone re-anchored; `~/gate/fvapi-a5a2mut-NAME` = the
  `a2mut` rows of `.scratch/u4/w3/storewalk/a5/a5c-patches.py`): clean ae34a130 T1–T3 pass; noorig 2cd564e5 T1 +
  T2, noans 48874ba7 T1, startnone 85bc4b61 T1, ovpoints 71aaebb0 T2 FAIL; sealnone 8182f2b0 + noidem f7474e81 pass
  T1–T3; blind4: sealnone = D06-shared-committed-staged-namespace FAIL alone, noidem =
  C21-batch-created-replay-reject-following-success FAIL alone = the record above.
  Rerun on the SW-A8 tree (lane 466767b5; SW-A8 edited `A3Overlay.extend` / `observe` (+ `gens`, `descNew`); anchors
  unmoved; `~/gate/fvapi-a8a2mut-NAME` = the `a2mut` rows of `.scratch/u4/w3/storewalk/a8/a8c-patches.py`): clean
  1f57a8f6 T1–T3 pass; noorig 11c69a40 T1 + T2, noans c37a0a8d T1, startnone a7a07c2b T1, ovpoints c59105cc T2 FAIL;
  sealnone 3ed97286 + noidem 8f15b5ba pass T1–T3; blind4: sealnone = D06-shared-committed-staged-namespace FAIL
  alone, noidem = C21-batch-created-replay-reject-following-success FAIL alone = the record above.
- The 4 blind cases = C01-caller-idempotency-isolation, C21-batch-created-replay-reject-following-success,
  D06-miss-row-then-answer-failure-atomic + D06-shared-committed-staged-namespace of the suite of record
  (`wt/tester-12` @ 934bc19), run by `tests/store/tierb/blind-lane.sh` (`.claude/rules/tierb-reversal.md`) with
  BLIND_TAR = `git archive 934bc19 TestsU4` (44 entries) in the workspace's `.lake/`, BLIND_TREE =
  3511ab38c80317f8b9b310758aa90e7b2eaab7da1413924b3530c1346a431720, EXPECT=4, CASES = `^(` + the 4 ids joined by
  `|` + `)$`. Its log names a failed case by its row + failure text alone (noidem's C21 printed `T2 ''`) ⇒ case ids +
  statuses = `.lake/blind/run.jsonl` (rewritten each run).
  A grep for `FAIL|fail` over `suite.out` also matches the suite's result JSON line (`"fail": N` + every id listed
  under `slowest`) ⇒ take ids + statuses from run.jsonl alone.
- Change law: an edit to a2-cases.py, or to the point-sidecar, overlay or seal code it covers
  (`Fvapi/Store/PointSidecars.lean`, `A3Overlay.extend`/`observe`, `sealBatchPoints`, `reconstruct`'s points),
  reruns it on the clean driver and on every mutant, + the 4 blind cases on sealnone + noidem: each case still
  passes clean and still fails on its mutant. An edit to the covered code that is comment-only (its diff touches
  comment lines alone) or leaves the clean driver's sha256 unchanged reruns nothing: the cases grade compiled
  behavior alone.
