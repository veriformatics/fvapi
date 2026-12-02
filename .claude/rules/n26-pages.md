---
paths:
  - "tests/store/model/n26-pages.py"
  - "Fvapi/Store/ObservePage.lean"
---

# SW-N26b page pairs (`tests/store/model/n26-pages.py`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/n26-pages.py FROZEN NEW .lake/blind [P1 P2 P3]`; rc 0 = every selected case matched +
  reached its cap, 1 = a case failed (its error printed), 2 = usage. FROZEN = the last eager driver
  `~/gate/fvapi-n26sb-c99d4ccf` (sha256 c99d4ccf96d19865…, built from lane 8b5f3736); NEW = the driver under test.
- Each case runs one session on both drivers (import, paged observe, every page of every section, ack release) and
  compares stdout sha256 + length, rc, stderr, frame sizes + the page logs; NEW must also reach the case's cap: P1 =
  1,024 blobs (a frame carries ≤ 1,024 attachments: 1,100 stops at setup, rc 2) ⇒ a 1,024-item page; P2 = 40 KiB
  files under a 192 KiB limit ⇒ a data page cut by bytes; P3 = one 64 KiB file under a 48 KiB limit ⇒ the data page
  refuses rc70 `observation_limit`.
- Why: B1/B2 are proved against the contract's count rule (`N26Lazy.contractPage`); the frozen `DevTransfer.fitPage`
  ends in a partial loop no proof opens ⇒ lazy page = eager page on the wire rests on this pair.
- Firing record (lane 3286f1c1, `.scratch/u4/w3/n26/n26w1-plant-1.log`): plant `~/gate/fvapi-n26w1plant-0a76ed6e`
  (ObservePage: item cap 1,023 + a 32,768 B byte margin + a no-fit page of 1 item) ⇒ P1 FAIL (stdout sha256), P2 FAIL
  (stdout sha256), P3 FAIL (stage), rc 1; NEW `~/gate/fvapi-n26w1-bcb94718` ⇒ P1–P3 PASS.
- Coverage limit: the model backend through a plain paged observe; the pure backend and the compact-stop start
  (`pausedFrameWith` → `startLazy`) are not paired at a cap.
- Change law: an edit to n26-pages.py or to the lazy page path (`ObservePage.pageCount` / `windowPage` /
  `sourcePage`, `DevRuntime.lazyPage`, the `ObservePages` windows) reruns P1–P3 against FROZEN; a change to the
  script's comparison or cap checks also reruns the plant (P1–P3 FAIL). A driver whose sha256 is unchanged reruns
  nothing.
