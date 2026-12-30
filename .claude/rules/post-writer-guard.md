---
paths:
  - "tests/store/model/post-writer-guard.py"
  - "Fvapi/Store/DevBudget.lean"
  - "Fvapi/Store/DevRuntime.lean"
  - "Fvapi/Store/DevCommand.lean"
  - "Fvapi/Store/Prepare.lean"
  - "FvapiRef/Store/TraversalAdm.lean"
---

# Post-writer guard check (E-A40 C3)

- `tests/store/model/post-writer-guard.py` = the contract check on the retained-admission guard (E-A54: `DevBudget.chargedBytes` at apply/batch/modelBatch, `admissionBytes` at enqueue; E-A55: enqueue resident set `admissionResident`; no sudo): from the repo root `python3 -I tests/store/model/post-writer-guard.py .lake/build/bin/fvapi BLIND .lake/build/bin/fvapi-store-active-probe [--predict]` (BLIND = a directory that holds `TestsU4/` + `verify/profile.json`; the repo root itself serves). One fresh driver session per probe; minima by binary search on `batch_retained_bytes` (outcomes are monotone in L) = the larger of the frozen charge + the envelope E (`.claude/rules/active-work.md`), here always E; the charge itself = the probe's `active` line at MAX. Variants U (resolve, own audit unstaged: V04a), S (staged), U2/S2 (+ a claim naming the same audit, K = 2), C (request body staged after enqueue: an absent→present extension), C′ (staged before). Assertions: R1 one contract across backends, R2 an enqueued ticket drains ok (never rc 70 `accepted_batch_reservation`), R3 every variant answers ok at MAX, R4 floors (every minimum ≥ its `RECORDED` charge), R5 U ≤ S, U2 ≤ S2, C ≤ C′, R6 growth-free charges = `RECORDED`.
- Firing record (lane a39a06c, driver ed023a27): rc 1 with exactly 12 FAIL lines — R1 U batch, R1 U2 batch, R1 U drain@e, R1 C drain@e, R2 U pure, R2 C pure, R4 U model batch, R4 U2 model batch, R4 U pure enqueue, R4 U model enqueue, R4 C pure enqueue, R4 C model enqueue — and 36 PASS. Green record (driver 8b879822): failures 0; the charges = `RECORDED` byte for byte, the minima = E (batch U 1,109,576, S 1,110,728, U2 1,653,756, S2 1,654,908; enqueue U = S 28,085,192, C = C′ 29,185,052, each = its drain). R6 e S also grades the residency credit a head ticket keeps (E-A55: no ticket waits ⇒ R = the selected view): a never-credit enqueue fails exactly R6 e S pure + model (firing: `.claude/rules/resident-views.md`). `tests/store/tierb/native-records.sh` runs it.
- `RECORDED` = the constants of an exact `--predict` run (rc 0, all 17 predictions met) on driver 192774d9bfa6262d (lane 0e7169a) + the 68eeba1 fixture bytes; the predictions encode the E-A54 admission view + the E-A55 resident set (U = S, d = e, C = C′, e = m + h). It changes only through such a run in the unit that changes the charge formula or the fixture, never in the unit the script grades. `--predict` rc 3 = a diagnosis error ⇒ re-read the code before any fix.
- An edit to `DevBudget`, `TraversalAdm`, the admission sites in `DevRuntime` (`apply`, `batch`, `modelBatch`, `enqueue`, `drain`), `DevCommand.ownAudit`/`resolved`/`expectedAudit`, `prepareRecords` or the script reruns the default mode, plus `--predict` when the charge formula changes.
- Harness facts: the pure backend answers `open` with `invalid`, so the setup miss runs at L; a minimum whose L − 1 refusal came from the setup aborts (rc 2, setup-bound). rc 70 is graded inside the session (`finish(assert_rc=False)`, then the evidence record's rc + stderr). `apply` exists on the pure backend alone.
