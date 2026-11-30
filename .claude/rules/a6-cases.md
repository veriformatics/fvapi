---
paths:
  - "tests/store/model/a6-cases.py"
  - "Fvapi/Store/GraphBy.lean"
  - "Fvapi/Store/A3Overlay.lean"
  - "Fvapi/Store/DevRuntime.lean"
---

# SW-A6 targeted cases (`tests/store/model/a6-cases.py`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/a6-cases.py DRIVER .lake/blind [T1 T2 T3]`; rc 0 = every selected case passed, 1 = a
  case failed (its error printed), 2 = usage. Cases = the `| SW-A6 |` association clause the blind suite of record
  leaves undriven (researcher-33 T7): an admit whose staged entry names a second, fully valid admission receipt R′
  for the same tuple + committed challenge while the command carries R (R′ = R with its first evidence record's first
  kernel `wall_ms` + 1: no check equates them) ⇒ the NEW `.entry` root's `admission` field ≠ the bound `.admission`
  ref, every other check passing. T1 (pure) = that admit → caller_reference, then R → R admitted (the refusal
  published nothing); T2 (pure) = R′ → R′ admitted (control: R′ is valid alone, so T1's refusal = the binding); T3
  (model) = T1 at batchEvaluation's checker site. Setup goes through the blind suite's World + `TestsU4.candidates`;
  the admits are raw sends.
- A6 is a proved refactor, so the cases pass on pre-A6 drivers too (08a57500: T1–T3 pass): their credit = the mutant
  they kill. Firing record (lane ec73ff31; mutant = a workspace-only patch of the final SW-A6 tree, frozen in
  `~/gate/fvapi-a6mut-NAME`): clean d06d0ce9 = T1–T3 pass; noadm 929a1004 (meaningStep's entry arm without its
  `admission` binding) = T1 + T3 FAIL (actual admitted), T2 PASS. T2 = the control (R′ valid alone, so T1's refusal
  = the binding): no mutant kills it ⇒ uncredited (`.agent/review.md` row 69). Rerun on the SW-A1 tree (lane
  3316b281; SW-A1 rebound DevRuntime's three checker sites to `constructionValidA1`, whose chain keeps
  `meaningStep`; anchor unchanged): clean 4ca56f8e T1–T3 pass; `~/gate/fvapi-a1a6mut-noadm` 80109857 = T1 + T3
  FAIL, T2 PASS = the record above.
- The mutant regenerates from `.scratch/u4/w3/storewalk/a6/a6c-plants-job.sh` (beside the SW-A6 M4 plants + the
  a3-cases re-derivations; on the SW-A1 tree: `.scratch/u4/w3/storewalk/a1/a1c-patches.py` row noadm);
  scratch until the `.agent/deferred.md` row "Section A case mutants + M4 plants" lands.
- Change law: an edit to a6-cases.py, or to the code it covers (`meaningStep`, `logicalMeaningStep` +
  `constructionValidA6K` in `GraphBy.lean`, `constructionValidA6` in `A3Overlay.lean`, DevRuntime's three checker
  sites), reruns it on the clean driver and on the mutant: each case still passes clean and T1 + T3 still fail on it.
  An edit to the covered code that is comment-only (its diff touches comment lines alone) or leaves the clean driver's
  sha256 unchanged reruns nothing: the cases grade compiled behavior alone.
