---
paths:
  - "tests/store/model/a3-cases.py"
  - "Fvapi/Store/A3Overlay.lean"
  - "Fvapi/Store/AttemptPositions.lean"
  - "Fvapi/Store/Seal.lean"
  - "Fvapi/Store/Startup.lean"
---

# SW-A3 targeted cases (`tests/store/model/a3-cases.py`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/a3-cases.py DRIVER .lake/blind [T1 T2 T3]`; rc 0 = every selected case passed, 1 = a
  case failed (its error printed), 2 = usage. Cases = the `| SW-A3 |` test clauses the blind suite of record leaves
  undriven: T1 = C6 + C10 (model: reload, post-reload coalesce, successor attempt-bearing release), T2 = C7 (pure:
  same-batch stale → valid claim), T3 = C8 (model: a cut before a request's id draw between a claim and a release;
  continue = the uninterrupted serial result). Every batch goes through the blind suite's oracle-checked World.
- A3 is a proved refactor, so the cases pass on pre-A3 drivers too: their credit = the mutants they kill. Firing
  record (lane eaa54d44; mutants = workspace-only patches of the clean tree, frozen in `~/gate/fvapi-a3mut-NAME`):
  clean ad2aba4a + pre-A3 6cdb120e = T1, T2, T3 pass; startpos 6e25d756 (reconstruct
  positions := {}) = T1 FAIL; sealpos 54c0b2fb (sealBatchA3 extends by nothing) = T1 FAIL; oldest 536df21b
  (latestRowA3 = the spine's last) = T1, T2, T3 FAIL; observe faddf094 (observe extends by nothing) = T1 + T3 FAIL
  (the decision's tentative overlay is `observe before proposal ov` too, so the mutant hides a claim's NEW attempt
  position from its own construction check); every other case passes on each mutant. Rerun on the SW-A2 tree (lane
  f1ffee5a; SW-A2 edited A3Overlay.lean + reconstruct): clean b3dd2ba3 T1–T3 pass; the four mutants re-derived as
  `~/gate/fvapi-a2a3mut-NAME` (moved anchors: startpos `positions := PositionIndex.ofState state` → `{}`; observe =
  `ov.extend { StateDelta.of pre next with revisions := [] }`, NEW revisions hidden alone): startpos 6144f5cf T1,
  sealpos 397fc6f0 T1, oldest 640fbe22 T1 T2 T3, observe ca60ae7b T1 + T3 FAIL = the record above. Rerun on the
  SW-A4 tree (lane 7ca4ba73; SW-A4 switched the a3Oracle `overflowing` field; anchors unchanged): clean b9ebbd02
  T1–T3 pass; `~/gate/fvapi-a4a3mut-NAME`: startpos e9b80594 T1, sealpos d5d9a481 T1, oldest 16bd4585 T1 T2 T3,
  observe da8901e0 T1 + T3 FAIL = the record above.
  Rerun on the SW-A7 tree (lane 9e2713ff; SW-A7 added the A7 twins + the facts to A3Overlay.lean; anchors unchanged):
  clean 08a57500 T1–T3 pass; `~/gate/fvapi-a7a3mut-NAME`: startpos 06f6dec7 T1, sealpos aa7b4a5b T1, oldest c07d3862
  T1 T2 T3, observe 0d62582f T1 + T3 FAIL = the record above.
  Rerun on the SW-A6 tree (lane ec73ff31; SW-A6 added `constructionValidA6` to A3Overlay.lean; anchors unchanged):
  clean d06d0ce9 T1–T3 pass; `~/gate/fvapi-a6a3mut-NAME`: startpos f765ab8e T1, sealpos 3df9319b T1, oldest
  3eba6d0d T1 T2 T3, observe bfcdb6c4 T1 + T3 FAIL = the record above.
  Rerun on the SW-A1 tree (lane 3316b281; SW-A1 added the entry twins + `.entryHeads` to A3Overlay.lean; anchors
  unchanged): clean 4ca56f8e T1–T3 pass; `~/gate/fvapi-a1a3mut-NAME` (`.scratch/u4/w3/storewalk/a1/a1c-patches.py`
  rows): startpos f93d4da7 T1, sealpos b501b240 T1, oldest 5184854b T1 T2 T3, observe 03025ff3 T1 + T3 FAIL = the
  record above.
  Rerun on the SW-A5 tree (lane 56ec1760; SW-A5 edited A3Overlay.lean, Seal.lean + Startup.lean; anchors
  unchanged): clean ae34a130 T1–T3 pass; `~/gate/fvapi-a5a3mut-NAME` (`.scratch/u4/w3/storewalk/a5/a5c-patches.py`
  rows): startpos 3dfce261 T1, sealpos 254b15eb T1, oldest 4566e396 T1 T2 T3, observe 15efa14d T1 + T3 FAIL = the
  record above.
  Rerun on the SW-A8 tree (lane 466767b5; SW-A8 edited A3Overlay.lean: the overlay's `gens` + `descNew`, a3Oracle = a
  plain literal; anchors unchanged): clean 1f57a8f6 T1–T3 pass; `~/gate/fvapi-a8a3mut-NAME`
  (`.scratch/u4/w3/storewalk/a8/a8c-patches.py` rows): startpos b95166b8 T1, sealpos 9b84a75b T1, oldest e3f20bc6 T1
  T2 T3, observe 4a9f6255 T1 + T3 FAIL = the record above.
- Change law: an edit to a3-cases.py, or to the overlay, position or seal code it covers (`Fvapi/Store/A3Overlay.lean`,
  `Fvapi/Store/AttemptPositions.lean`, `sealBatchA3`, `reconstruct`'s positions), reruns it on the clean driver and on
  every mutant: each case still passes clean and still fails on its mutant. An edit to the covered code that is
  comment-only (its diff touches comment lines alone) or leaves the clean driver's sha256 unchanged reruns nothing:
  the cases grade compiled behavior alone.
