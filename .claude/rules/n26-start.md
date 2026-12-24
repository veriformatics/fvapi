---
paths:
  - "tests/store/model/n26-start.py"
  - "tests/store/model/n26-memory*"
  - "Fvapi/Store/ObserveStart.lean"
  - "Fvapi/Store/ObserveReply.lean"
  - "Fvapi/Store/DevCapture.lean"
---

# SW-N26 starts + memory (`tests/store/model/{n26-start.py,n26-memory.py,n26-memory-plants.sh}`; contract `docs/contracts/U4A-storewalk-n26.md` v3)

- Starts: on vflab from the repo root, blind tree at `.lake/blind`: `python3 -I tests/store/model/n26-start.py DRIVER .lake/blind
  [S1 … S11]`; rc 0 = every selected case passed, 1 = a case failed, 2 = usage. Expected chunk sizes = `largest`, an independent
  count of the canonical replies over a twin capture's own items. S3 (45,491 links) ≈ 17 min: the fixture import is quadratic
  (`Fixture.nodeId`, storewalk contract "OUT OF BATCH X5–X6"); the rest ≈ minutes.
- Firing record: driver dc196b41 (lane 4445e764) S1–S11 PASS; the eager start `~/gate/fvapi-n26s-f96fb254` FAILS S1 S5 S6 S7 S9
  S10 S11 (S2 S4 S8 = unchanged behavior).
- Memory (measured, never proved: user ruling "Finish it, measure memory"; table erratum E-A59): `n26-memory.py DRIVER .lake/blind
  [--resident] [--short] [--fail S,…] [SERIES …]` | `n26-memory.py selftest`; exact form = sudo bpftrace through
  `fresh-observe.py` (`.claude/rules/observer.md`), vflab alone; resident form = any host. Its docstring = quantities, grade, cells.
  `bash tests/store/model/n26-memory-plants.sh` = the three planted drivers (each must fail its series alone) + byte-identical restore.
- Why the exact form: resident growth cannot see an allocation served from memory an import freed earlier; the observer counts
  requested bytes. Per attachment an inline reply holds one index entry + digest (≈ 620 B, ≤ 1,024 attachments) ⇒ each files
  series keeps its count fixed.
- Change law: an edit to `ObserveStart`, `DevCapture.startObservation` or its call sites reruns S1–S11 + n26-pages P1–P4; an edit to
  the reply writers (`ObservePage.write`, `ObserveReply`, `ObserveEmit`), the start or `DevRuntime.serve` reruns every memory
  series + the plants; an edit to the grade reruns `selftest` + the plants. A driver whose sha256 is unchanged reruns nothing.
