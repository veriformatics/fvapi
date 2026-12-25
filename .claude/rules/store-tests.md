---
paths:
  - "tests/store/**"
  - "TestsU4/**"
---

# Store tests

- Gate stage `tests-store` (shard `lean`) = `tests/store/run.py` over its table: smokes, targeted cases, seams, property probes, the controls of the reviewed relations (`TestsStoreControls`: building = checking), short histories of the memory rule's terms; 43 tests, 114 s with 8 jobs on vflab. A new script or Lean file under `tests/store/` gets a row there or a rule that says when it runs: the runner fails on a file that neither names (`UNPLACED`).
- Gate stage `tests-u4` (shard `blind`) = the oracle's own controls, the red record of every case (`TestsU4/evidence/`: each failed on the driver before the store existed), then `tests/store/blind.py` = the tester's suite `TestsU4/suite.py` (changed only under `.claude/rules/suites.md`), several cases at a time: 5,335 cases (all but the witness below), 1,931 s with 6 jobs on vflab under load, of which `D-export-aggregate-metadata-over-16MiB` alone 1,883 s; GitHub: `.claude/rules/gate.md`. Passes only when every listed case ran once and passed.
- Campaign = a unit that changes the store driver runs them at its close:
  - `tests/store/tierb/native-records.sh BLIND_DIR OUT_DIR` = the native memory records + the terms of the memory rule (sudo bpftrace).
  - The witness `I3-history-1024-to-1025-sealed-blocks-deep-seek` (1,025 batches on the model backend, 9.6 h): `python3 -I -B TestsU4/suite.py --driver DRIVER --timeout 86400 --case '^I3-history-1024-to-1025-sealed-blocks-deep-seek$'`.
  - Planted variants, each named by the test it breaks, sources restored: `python3 -I tests/store/model/section-a-mutants.py` (`.claude/rules/section-a.md`), `forecast-plants.py all` (forecast + drain), `snapshot-plants.py all` (collection reads).
- Input for later units, no grade: `tests/store/tierb/Walks.lean` (which history + tree consumers the compiled driver reaches → cost close); `alloc-census.py` (allocation sites of compiled C); the cost-ledger probes `CostProbe*.lean` + `CostAdversary.lean`, observed by `alloc-observe.sh`, graded by `alloc-pair.py` over the record corpora `cost-corpus.py` + `cost-corpus-heldout.py` (due again with the proof of the memory rule, `.agent/spec.md` Tasks U19P).
