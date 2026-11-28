---
paths:
  - "tests/store/model/A4Seam.lean"
  - "Fvapi/Store/OverflowNew.lean"
---

# SW-A4 thin seam controls (`tests/store/model/A4Seam.lean`, exe `fvapi-store-a4-seam`)

- Run on vflab from the repo root: `lake build fvapi-store-a4-seam && .lake/build/bin/fvapi-store-a4-seam`; one line
  per case `a4-seam NAME PASS` | `a4-seam NAME FAIL got=… want=…`, then `a4-seam bad=N`; rc 0 iff bad = 0. Cases =
  the `| SW-A4 |` test clauses no driver case reaches: an overflow needs a value past `maxNumber` = 2^53 − 1, beyond
  the driver's JSON integers ⇒ hand-built states. 32 cases: the twin `overflowingNew pre next command` at MAX and MAX
  + 1 per field, four ties (the first field in the frozen order wins), an attached admit carrying an attempt, raw
  malformed OLD parity (the frozen `overflowingOf` names the row, `replayTyped` refuses it; the twin's domain = a
  valid pre), the twin at generation MAX (finalization's `.overflow "generation"` stays in `finalizeOutcomes`).
  `attempt_event` past MAX needs MAX + 1 attempts ⇒ theorem evidence alone
  (`FvapiProof.Store.A4Overflow.overflowingNew_eq`).
- The twin is a proved refactor, compiled through the csimp closed list `overflowingNewFast` ⇒ credit = mutant kills.
  A mutant edits the list form `overflowingNew` and cuts `@[csimp] private theorem overflowingNew_eq_fast`, so the
  compiled code runs the edit. Firing record (lane 7ca4ba73; workspace-only, restored; the clean rebuild = driver
  b9ebbd02): clean 32 PASS; norev (the `row_revision` check := `false`) FAIL {row-revision-past-max,
  tie-revision-before-count}; swaprc (`row_revision` ↔ `miss_count` in the list) {tie-revision-before-count}; lenum
  (`<` → `≤` in the attempt-number check) {attempt-number-at-max}; noappend (`appendedCount`'s `some _ => 1` → `0`)
  {attempt-number-past-max, attempt-version-past-max, admit-attached-attempt-past-max, tie-number-before-version};
  noentry (the `entry_revision` check := `false`) {entry-revision-at-max, tie-entry-before-row}; nocatalog (the
  counter check skips `catalog`) {catalog-past-max}; every other case passes on each mutant.
- Real batches = the blind suite of record: its cases cover the clauses a driver reaches (researcher-31 map). A
  driver mutant `spurious` (the `attempt_version` check := `true`: every reached proposal refused) fails all 14 cited
  cases, which pass on b9ebbd02 (`tests/store/tierb/blind-lane.sh`, BLIND_TREE 3511ab38…, EXPECT=14; case ids +
  statuses = `.lake/blind/run.jsonl`): A47-serial-admit-issue, A47-serial-issue-admit,
  A48-C09-challenge-child-pure-owner-allow-founder, C03-same-batch-coalesce-serial-basis-allocations,
  C04-kernel_certificate-full-accept, C05-attempt-immutable-version-ordinal-history,
  C05-dev-owner-isolated-closed-miss-reopen-being_proved, C05-same-batch-CAS-race,
  C06-E-A35-absent-next-matched-owner-allow, C06-admit-complete-profile-challenge-evidence-archive,
  C06-admit-with-row-atomic-origin-preserving, C07-existing-request-receipt-only-and-duplicate,
  C09-provision-orphan-selection-exact-noop, C21-batch-created-replay-reject-following-success.
- Change law: an edit to A4Seam.lean or to `Fvapi/Store/OverflowNew.lean` reruns the seam on the clean tree and on
  every mutant (each case still passes clean, each mutant still fails exactly its set) + the 14 blind cases on the
  clean driver and on `spurious`. An edit to OverflowNew.lean that is comment-only (its diff touches comment lines
  alone) reruns nothing.
