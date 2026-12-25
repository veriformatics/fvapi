---
paths:
  - "Fvapi/Store/ActiveWork.lean"
  - "FvapiProof/Store/ActiveSites.lean"
  - "tests/store/model/active-*"
  - "tests/store/model/ActiveProbe.lean"
  - "tests/store/model/fresh-observe.py"
  - "tests/store/model/reuse-cases.py"
---

# Active-work bound (E-A40 full rule; contract `docs/contracts/U4A-ea40.md`)

- Rule: a command is admitted only if the frozen charge (A | F) AND the envelope E ≤ `batch_retained_bytes`; E = every byte requested by one command's or one batch's run past the installed root, the waiting queue + the reply. E = tested, unproved until U19P (user ruling "Keep the rule, prove last"): the checks below are what the service relies on.
- On vflab from the repo root; `B=.lake/build/bin`, BLIND = a directory that holds `TestsU4/` + `verify/profile.json` (the repo root itself serves):
  - T3 terms = `active-terms.py`, no sudo, ≈ 45 min: each of E's terms + the certificate against the same quantity counted in the run (objects, index items, edges, records, parts, later checkpoint, selection), over random histories. The gate runs seed 1 of five short scenarios (stage `tests-store`); the rest = campaign: `python3 -I tests/store/model/active-terms.py $B/fvapi-store-active-probe BLIND [--seed N] [--rounds N] [--list] [SCENARIO …]`. Slow, only when named: `attempts`, `attempts-one`.
  - T1 memory = `active-work.py`, sudo bpftrace, ≈ 2.7 h: requested bytes of the shipped driver against E, cell by cell: `python3 -I tests/store/model/active-work.py $B/fvapi-store-active-probe $B/fvapi BLIND [--told] [--list] [CELL | GROUP …]`. `--told` = answers alone, never evidence. Slow (≈ 1–1.5 h each), only when named: `attempts/leaf`, `closure/deep`, `closure/same`.
  - T4 plants: `bash tests/store/model/active-work-plants.sh [terms|memory] [PLANT …]` = 13 plants for T3, 6 for T1; no plant named = a clean pass first; sources + driver sha restored.
  - `reuse-cases.py` (stage `tests-store`) = E-A60's reuse decisions; the threshold checks (`post-writer-guard.py`, `enqueue-sources.py`, `resident-views.py`) = the frozen charge beside E: `.claude/rules/post-writer-guard.md` ff.
  - All campaign runs in one command: `tests/store/tierb/native-records.sh`.
- Observer: cost ∝ allocations (two uprobes each) → few cells, frames below ≈ 10^7 allocations. Beside another long traced run an attach or detach can time out (uprobe changes wait for each other) = no verdict, rerun that cell; never a pass. A run beside builds in other workspaces is fine (requested bytes do not depend on time).
- Reading a red: `over its bound` = input + peak passed E (product: a term is missing); `more kept than charged` = a waiting ticket holds more than its charge; `past the limit` = a refused command worked past the limit; `the queue counts` = a drain's kept bytes ∝ the queue. T3 names the term.
- Change law: an edit to `ActiveWork`, or to code whose allocations E counts (`Apply`, `Prepare`, `Seal`, `LiveSet`, `Candidates`, `Queue`, the run in `ModelIO`, `DevRuntime`'s command paths, JSON print + decode) → T3 + T1's cells for the paths it reaches; a changed formula → all of T3, T1, T4 + the contract's § 4 + the blind cases `^(C20|A40|A50)` (equal tickets must keep one bound); an edit to a script → its own run + the plants it owns.
- Records of one driver stand for the next when nothing they measure changed: `python3 -I tests/store/tierb/c-diff.py OLD/.lake/build/ir/Fvapi NEW/.lake/build/ir/Fvapi [--may PART …]` (+ `ir/Main.c`) names every compiled function that differs beyond its own names; the records whose frames reach one of them rerun, the rest stand. Its own controls = stage `tests-store`.
- Firing record (T4, driver 90697e0b, 19 of 19, each naming its term): terms = leaf-rounding (streams-one), commands-ahead + attempts-behind + text-behind (behind-one), later-checkpoint (again: `later checkpoint`), changed-parts (small-cross), chunk-directory (directory), supplied-record (supplied), new-nodes (first), late-blob (small-one), exact-certificate (small-tight), shortest-selection (share), equal-requests (equal); memory = failed-record (refused/records `over its bound`), whole-read (model/orphan `over its bound`), ticket-cells (queue/tickets: 7 × the charge), late-stop (limit/byte: 3 × past the limit), copied-completions (queue/completions `the queue counts`), second-copy (due/first `over its bound`).
- Calibration (E ÷ (input + peak), the smallest of each cell; 1.0 = no reserve): FILL
