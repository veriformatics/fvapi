---
paths:
  - "tests/store/model/n26-pages.py"
  - "Fvapi/Store/ObservePage.lean"
  - "Fvapi/Store/ObserveEmit.lean"
  - "Fvapi/Store/DevRuntime.lean"
---

# SW-N26b/s page pairs (`tests/store/model/n26-pages.py`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/n26-pages.py FROZEN NEW .lake/blind [P1 P2 P3 P4]`; rc 0 = every selected case
  matched + reached its cap, 1 = a case failed (its error printed), 2 = usage. FROZEN = the last eager driver
  `~/gate/fvapi-n26sb-c99d4ccf` (sha256 c99d4ccf96d19865…, built from lane 8b5f3736); NEW = the driver under test.
- Each case runs one session on both drivers (import, paged observe, every page of every section, ack release) and
  compares stdout sha256 + length, rc, stderr, frame sizes + the page logs; NEW must also reach the case's cap: P1 =
  1,024 blobs (a frame carries ≤ 1,024 attachments: 1,100 stops at setup, rc 2) ⇒ a 1,024-item page; P2 = 40 KiB
  files under a 192 KiB limit ⇒ a data page cut by bytes; P3 = one 64 KiB file under a 48 KiB limit ⇒ the data page
  refuses rc70 `observation_limit`; P4 = blobs of 0, 255, 257, 40,961 + 150,001 B ⇒ an empty part, short final
  256 B blocks + a three-chunk file whose parts' source lists run past their lengths (the streamed bodies + digests).
- Why: B1/B2 are proved against the contract's count rule (`N26Lazy.contractPage`); the frozen `DevTransfer.fitPage`
  ends in a partial loop no proof opens; `N26Emit.dispatchStreamed_bytes` equates pure models of the two IO writers
  (`planBytes` ↔ `ObserveEmit.write`, `frameBytes` ↔ `DevProtocol.writeFrame`) ⇒ lazy streamed page = eager page
  on the wire rests on this pair + the blind suite.
- Firing record (lane 8c84b966, `.scratch/u4/w3/n26/n26c1-verify-1.log`): NEW `~/gate/fvapi-n26c1-ef4bae94` ⇒ P1–P4
  PASS. Plant A (`~/gate/fvapi-n26c1plantA-648071b8`; `Fvapi/Store/ObservePage.lean`: item cap 1,023, a 32,768 B
  byte margin, a no-fit page of 1 item = `sed -i 's/(items.take (min (total - position) DevTransfer.pageItems)) parts/(items.take (min (total - position) (DevTransfer.pageItems - 1))) parts/; s/header + bytes ≤ limit then some k/header + bytes + 32768 ≤ limit then some k/; s/(!parts.isEmpty) 1 0 0 0 none/(!parts.isEmpty) 1 0 0 0 (some 1)/'`) ⇒ P1 + P2
  FAIL (stdout sha256), P3 FAIL (stage), P4 PASS, rc 1. Plant B (`~/gate/fvapi-n26c1plantB-ac425a40`;
  `Fvapi/Store/ObserveEmit.lean`: the streamed body ignores its length = `sed -i '/| .body l n :: ps =>/,+1 s/nextBlock l n/nextBlock l DevProtocol.blockBytes/'`) ⇒ P4 FAIL (stage), P1–P3 PASS, rc 1 ⇒ P4 = the one
  case whose parts' source lists run past their lengths.
- Coverage limit: the model backend through a plain paged observe; the pure backend and the compact-stop start
  (`pausedFrameWith` → `startLazy`) are not paired at a cap; the writer's block-buffer size is not measured here.
- Change law: an edit to n26-pages.py or to the lazy page path (`ObservePage.pageCount` / `windowPage` /
  `sourcePage` / `sourcedAtts` / `windowPlan` / `sourcePlan`, `DevRuntime.lazyPage` / `pageRoute` /
  `lazyPagePlan` / `diagnosticPagePlan` / `dispatchStreamed` / the session loop, `ObserveEmit`, the
  `ObservePages` windows) reruns P1–P4 against FROZEN; a change to the script's comparison or cap checks also reruns
  both plants (A: P1–P3 FAIL; B: P4 FAIL). A driver whose sha256 is unchanged reruns nothing.
