---
paths:
  - "tests/store/model/a7-cases.py"
  - "tests/store/model/A7Seam.lean"
  - "Fvapi/Store/AttemptFacts.lean"
  - "Fvapi/Store/PointSidecars.lean"
  - "Fvapi/Store/A3Overlay.lean"
  - "Fvapi/Store/GraphValues.lean"
  - "Fvapi/Store/Prepare.lean"
  - "Fvapi/Store/Seal.lean"
  - "Fvapi/Store/Startup.lean"
---

# SW-A7 targeted cases (`tests/store/model/a7-cases.py`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/a7-cases.py DRIVER .lake/blind [T1 … T7]`; rc 0 = every selected case passed, 1 = a
  case failed (its error printed), 2 = usage. Cases = the `| SW-A7 |` test clauses the blind suite of record leaves
  undriven (researcher-32 map): T1 = a non-head event (pure: 1v1, 1v2, 2v1; 1v2' carrying number 2's claimed/expires
  → invalid; 1v3 → accepted, attempt_count 2, attempt_events 4), T2 = refused → accepted in one batch (an event gap →
  invalid, then 1v2 accepted; then 2v1), T3 = a same-number pair in one batch [1v2, 1v3], T4 = that pair through a cut
  (model: stopped before a fresh request's id draw; continue = the uninterrupted run in a fresh session), T5 = refusal
  rank (raw: structure before conflicts + caller binding; a schema-valid attempt on a missing row → missing_row), T6 =
  an attached admit with an attempt (model, raw: a version gap → invalid; the next version → added, 1 / 2), T7 =
  post-reopen (model: close + open rebuilds the facts from the row heads; 1v2 again → invalid; 2v1 → 2 / 3; 1v3 → 2 /
  4). Oracle-checked batches go through the blind suite's World; T5 + T6 send raw batches with contract-derived
  expectations (the blind SerialOracle checks caller + CAS before attempt evolution and ignores an admit's attempt).
- A7 is a proved refactor, so the cases pass on pre-A7 drivers too (b9ebbd02: T1–T7 pass): their credit = the mutants
  they kill. Firing record (lane 9e2713ff; mutants = workspace-only patches of the final SW-A7 tree, frozen in
  `~/gate/fvapi-a7mut-NAME`): clean 08a57500 = T1–T7 pass; oldest df1badaa (startup folds the spine oldest first ⇒
  each key's oldest revision) = T7 FAIL; version 16d9917c (a number's facts keep its first event) = T1 T3 T4 T7 FAIL;
  count 065b2f2d (`countAfter` ignores the appended attempts) = T1–T7 FAIL; ordinal c6225145 (the decision twin's
  appended-event ordinal off by one) = T1–T7 FAIL; anyattempt 9040425c (both twins accept any shape-valid attempt:
  the decision's ordinal + evolution checks and the shape twin's ordinal check skipped) = T1 T2 T5 T6 T7 FAIL; noobserve deda98dc (the per-evaluation overlay keeps its facts) = T3 T4 FAIL; noseal e47d4ac7
  (the shipped seal keeps the root's facts) = T1–T7 FAIL; every other case passes on each mutant.
  Rerun on the SW-A1 tree (lane 3316b281; SW-A1 edited PointSidecars.lean + A3Overlay.lean; noobserve's anchor
  moved: the points field now ends in a comma): clean 4ca56f8e T1–T7 pass; `~/gate/fvapi-a1a7mut-NAME` (patch rows
  a7oldest = oldest, version, count, ordinal, anyattempt, noobserve, noseal): oldest f8a194fe T7, version c89df161
  T1 T3 T4 T7, count 09f5394d T1–T7, ordinal c4c691d4 T1–T7, anyattempt a751b777 T1 T2 T5 T6 T7, noobserve
  13781935 T3 T4, noseal 620f82be T1–T7 FAIL = the record above.
  Rerun on the SW-A5 tree (lane 56ec1760; SW-A5 edited A3Overlay.lean, Seal.lean + Startup.lean ⇒ noseal
  re-anchored; `~/gate/fvapi-a5a7mut-NAME` = the `a7mut` rows of `.scratch/u4/w3/storewalk/a5/a5c-patches.py`):
  clean ae34a130 T1–T7 pass; oldest e0b55764 T7, version c407dc60 T1 T3 T4 T7, count f7bd11cd T1–T7, ordinal
  1195cfb0 T1–T7, anyattempt e659c8fb T1 T2 T5 T6 T7, noobserve 500d8165 T3 T4, noseal bf80eda8 T1–T7 FAIL = the
  record above.
  Rerun on the SW-A8 tree (lane 466767b5; SW-A8 edited `observe` in A3Overlay.lean; anchors unmoved;
  `~/gate/fvapi-a8a7mut-NAME` = the `a7mut` rows of `.scratch/u4/w3/storewalk/a8/a8c-patches.py`): clean 1f57a8f6
  T1–T7 pass; oldest 23716565 T7, version 65935f2a T1 T3 T4 T7, count 52b486bb T1–T7, ordinal d2bae2f9 T1–T7,
  anyattempt a60aad08 T1 T2 T5 T6 T7, noobserve 1057e6e2 T3 T4, noseal 74aef670 T1–T7 FAIL = the record above.
- Seam `tests/store/model/A7Seam.lean` (exe `fvapi-store-a7-seam`) = the `| SW-A7 |` clause "malformed
  shape/ordinal" (the row-attempt codec refuses a malformed attempt before a typed `Attempt` reaches the decision,
  researcher-32 T4): `lake build fvapi-store-a7-seam && .lake/build/bin/fvapi-store-a7-seam` on vflab; rc 0 = all
  35 cases pass. Each case = the twin (`attemptAppendA7` over startup's facts | `updateShapeA7` / `admitShapeA7`) =
  the frozen decision (`AttemptAppend` | `Row.Shape` of `updateRow` / `admitRow`) = the expectation read off
  `AttemptEvolution` / `Attempt.Shape` / `Row.Shape`. Firing record (lane c6285d29; mutants = workspace-only edits
  of `A3Overlay.lean`): clean 35/35; noshape (attemptAppendA7 without its shape check) = the 6 shape-only append
  cases FAIL; noshapeU | noordU (appendedShape's attempt arm without its shape | ordinal check) = the update + admit
  shape-bad | ordinal-bad pair; noscalar (the successor's scalar shape skipped) = the 3 reason/state cases; noclaim
  (an existing number's claim window unchecked) = the 2 moved-window cases; every other case passes on each.
  noshapeU + noordU change no driver outcome (the update/admit guard conjoins `attemptAppend` on the same event) ⇒
  the seam alone kills them. Change law: an edit to A7Seam.lean or to the twins in `A3Overlay.lean` reruns the seam
  clean + on each mutant (recipes: `.scratch/u4/w3/storewalk/a7/a7d-seam-job.sh`); a comment-only edit reruns
  nothing. Rerun on the SW-A1 tree (lane 3316b281; A1a added the overlay's `entryHeads` field ⇒ A7Seam.lean's
  literal overlay carries `{}` for it): clean 35/35; noshape 6, noshapeU 2, noordU 2, noscalar 3, noclaim 2 FAIL =
  the record; clean after 35 (recipe `.scratch/u4/w3/storewalk/a1/a1c-build-job.sh`).
  Rerun on the SW-A5 tree (lane 56ec1760; SW-A5 added the overlay's `basis` field ⇒ A7Seam.lean's literal overlay
  carries `{}` for it): clean 35/35; noshape 6, noshapeU 2, noordU 2, noscalar 3, noclaim 2 FAIL = the record; clean
  after 35 (recipe `.scratch/u4/w3/storewalk/a5/a5c-build-job.sh`).
  Rerun on the SW-A8 tree (lane 466767b5; SW-A8 added the overlay's `gens` + `descNew` fields ⇒ A7Seam.lean's literal
  overlay carries `{}` for each): clean 35/35; noshape 6, noshapeU 2, noordU 2, noscalar 3, noclaim 2 FAIL = the
  record; clean after 35 (recipe `.scratch/u4/w3/storewalk/a8/a8c-build-job.sh`).
- Mutants (+ the SW-A7 M4 plants + the a2/a3 re-derivations) regenerate from
  `.scratch/u4/w3/storewalk/a7/a7c-plants-job.sh` (workspace-only patches, each built + frozen with its SHA256SUMS);
  on the SW-A1 tree (moved anchors) `.scratch/u4/w3/storewalk/a1/a1c-patches.py` (`a7mut` rows; recipe
  `a1c-build-job.sh`); scratch until the `.agent/deferred.md` row "Section A case mutants + M4 plants"
  lands.
- Change law: an edit to a7-cases.py, or to the code it covers (`Fvapi/Store/AttemptFacts.lean`, `PointSidecars.facts` +
  `extend` + `ofState`, the A7 twins `attemptAppendA7` / `updateShapeA7` / `admitShapeA7` / `prepareRecordsA7` +
  `observe` in `A3Overlay.lean`, `rowValueWith`, `prepareRecordsCountBy`, the shipped seal's `points` extension,
  startup's points), reruns it on the clean driver and on every mutant: each case still passes clean and still fails on
  its mutant. An edit to the covered code that is comment-only (its diff touches comment lines alone) or leaves the
  clean driver's sha256 unchanged reruns nothing: the cases grade compiled behavior alone.
