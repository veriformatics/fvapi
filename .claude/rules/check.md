---
paths:
  - "tests/check/**"
  - "TestsU10/**"
  - "Fvapi/Check/**"
  - "FvapiKit.lean"
  - "FvapiLean/Certificate.lean"
  - "FvapiLean/Certificate/**"
  - "FvapiSpec/Check.lean"
  - "FvapiSpec/Check/**"
  - "FvapiSelf/Check.lean"
  - "FvapiProof/Check/**"
  - "Fvapi/Serve/Checking.lean"
  - "Fvapi/Serve/Giving.lean"
  - "Fvapi/Serve/Bench.lean"
  - "tools/checker-program.sh"
---

# A checker's answers (contract `docs/contracts/U10-check.md`; claims = domain `Check`, + `Certifies` of domain `Client`)

- Proved = the flows (`Checking`, `Giving`, `Certify`, `Client/Check`), the texts, the statement's writer. Tested alone = the hands: `Worker` (sandbox, processes, time), `Bench`, `House`, `Pieces`, the maker but for what it states (`FvapiLean/Certificate.lean`, `Proof.lean`).
- Frozen: certificate form 1 (`Statement.lean`, `chunkSize`, the theorem's name) with the first release: the caller's program writes the same statement by itself; `FvapiKit.lean` with the first entry that is admitted with it (A5).
- Stage `check` (CI shard `client`: bubblewrap, all six kernels) = `tests/check/{maker,caller,service}.py` (what each has: contract I). By hand: `python3 -I tests/check/maker.py FVAPI [CASE …]` · `caller.py FVAPI [LABEL …]` · `service.py FVAPI CADDY [STEP …]` (`programs confined sequence workers late groundless` need no certificate: ≈ 2 min; all steps ≈ 10 min beside other work); FVAPI has `fvapi-digest` beside itself.
- Stage `tests-u10` (same shard) = the blind suite `python3 -I -B TestsU10/suite.py FVAPI HELPER [--case RE] [--seed N] [--count N] [--controls] [--real]` (changed under `.claude/rules/suites.md` alone): 35 cases of kit, service + client (≈ 2 min), 9 `real.*` with the maker + all six kernels (≈ 12 min beside other work), 6 groups of wrong references that they have to catch. It has its own reader of a stored receipt (P17) + its own second client; it takes helpers of `TestsU4`, `TestsU4N`, `TestsU8`, `TestsU9`.
- Probes: `tests-u10-red` (a time that nobody took is left out → `FAIL live.event`), `tests-u10-unlisted`, `check-maker` (the constants that a literal needs are not compared → `FAIL another`), `check-caller` (another coverage → `FAIL another coverage`), `check-service` (any revision → `FAIL refusals: another revision`), `imports-kit`, `fuzz-kit`.
- `bash tests/check/plants.sh [PLANT …]` (engine `tests/planted.sh`) = planted defects, each against the checks named beside it (`blind:CASE` = of `TestsU10`): after a change to what it anchors in.
- In these runs a shim in front of `nice` keeps the workers at everybody's priority: beside other work no certificate would come in time at 19.
- A checker's own closure decides whether it gets a certificate: at most 16 MiB with it, nothing in it that asks for the machine's word size (contract C5).
