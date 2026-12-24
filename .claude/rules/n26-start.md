---
paths:
  - "tests/store/model/n26-start.py"
  - "tests/store/model/n26-memory*"
  - "Fvapi/Store/ObserveStart.lean"
  - "Fvapi/Store/ObserveReply.lean"
  - "Fvapi/Store/DevCapture.lean"
---

# SW-N26 starts + memory (`tests/store/model/{n26-start.py,n26-memory.py,n26-memory-plants.sh}`; contract `docs/contracts/U4A-storewalk-n26.md` v3.1)

- Starts: on vflab from the repo root, blind tree at `.lake/blind`: `python3 -I tests/store/model/n26-start.py DRIVER .lake/blind
  [S1 … S12]`; rc 0 = every selected case passed, 1 = a case failed, 2 = usage. Expected chunk sizes = `largest`, an independent
  count of the canonical replies over a twin capture's own items. S3 (45,491 links) ≈ 17 min: the fixture import is quadratic
  (`Fixture.nodeId`, storewalk contract "OUT OF BATCH X5–X6"); the rest ≈ minutes. S12 = a transfer id is never used twice, across
  a close that settles a queue included (the blind suite has no such case).
- Firing record: driver 99ba4fc1 (lane 575bebf5) S1–S12 PASS; driver dc196b41 S1–S11 PASS, S12 FAIL ("a released id stays dead:
  actual='ok' expected='error'"); the eager start `~/gate/fvapi-n26s-f96fb254` FAILS S1 S5 S6 S7 S9 S10 S11 (S2 S4 S8 = unchanged
  behavior).
- Memory (measured, never proved: user ruling "Finish it, measure memory"; table erratum E-A59): `n26-memory.py DRIVER .lake/blind
  [--resident] [--short] [--fail S,…] [SERIES …]` | `n26-memory.py selftest`; exact form = sudo bpftrace through
  `fresh-observe.py` (`.claude/rules/observer.md`), vflab alone; resident form = a smoke test on any host
  (`MIMALLOC_PURGE_DELAY=0`, else freed memory hides a planted buffer). Its docstring = quantities, grade, cells. Registered run = the
  19 series + one repeated cell; last line `n26-memory registered run: series=19 unexpected=N`.
- Grade: a cell first proves itself (each quantity present, 0 ≤ kept ≤ peak ≤ requested, equal attachment counts in a series, a reply
  that grows ≥ 4 ×), then the series is flat (each quantity spans ≤ 65,536 B) or, under a plant, signals (last − first peak over it);
  an invalid cell is never flat and never a signal; the repeated cell passes the same validity.
- `bash tests/store/model/n26-memory-plants.sh` (≈ 25 min) = three planted drivers (MP1 whole reply held, MP2 row list held, MP3
  acknowledgment copy at the terminal page): each signals in its own series, stays flat in the others, then byte-identical restore.
- Firing record on 99ba4fc1: registered run 19 / 19 flat, the repeat identical (peaks: observe-cap 627,575 B, stop-bodies 165,367,
  cstop-rows 120,229, start-rows 111,261, page-cap 93,768, terminal page 1,804; kept 450–17,405; stack 0); plants pass: MP1 7 series
  signal (peak spans 1.7–9.4 MB) + 5 flat, resident form 5 signal (5.9–26.5 MB); MP2 4 signal (0.49–1.57 MB) + 6 flat; MP3 1 signal
  (491,520 B) + 7 flat; `selftest` 41 cases (2 wrong before the repeat had its own validity).
- Why the exact form: resident growth cannot see an allocation served from memory an import freed earlier; the observer counts
  requested bytes. Per attachment an inline reply holds one index entry + digest (≈ 620 B, ≤ 1,024 attachments), so each files
  series keeps its count fixed.
- Change law: an edit to `ObserveStart`, `DevCapture.startObservation` or its call sites reruns S1–S12 + n26-pages P1–P4; an edit to
  the reply writers (`ObservePage.write`, `ObserveReply`, `ObserveEmit`), the start or `DevRuntime.serve` reruns every memory
  series + the plants; an edit to the grade reruns `selftest` + the plants. A driver whose sha256 is unchanged reruns nothing.
