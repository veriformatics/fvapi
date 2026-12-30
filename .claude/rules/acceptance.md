---
paths:
  - "tests/acceptance/**"
---

# Acceptance suite (written before the code, from `Intent` + `Decisions` + `docs/api.md`)

- The text of a case stays as its author wrote it (`git diff wt/tester-1` while that branch lives); what a unit may change: `lib.sh`'s launch conventions, `run.sh`, `units.tsv` (which unit turns which case green). An expectation changes by `.claude/rules/suites.md`.
- Stage `acceptance` = `tests/acceptance/run.sh --units U7 PROGRAM`: a unit that closes adds itself to that list in `tools/gate.sh`; the runner names what is pending. IMPLEMENT closes with none pending.
- Probes: `acceptance-red` (another toolchain told → `FAIL IF01`), `acceptance-unlisted` (→ `No units.tsv row`).