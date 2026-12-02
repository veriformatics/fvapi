---
paths:
  - "tests/store/model/n26-cases.py"
  - "Fvapi/Store/DevCapture.lean"
---

# SW-N26 driver cases (`tests/store/model/n26-cases.py`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/n26-cases.py DRIVER .lake/blind [T1 … T6]`; rc 0 = every selected case passed, 1 = a
  case failed (its error printed), 2 = usage. Cases = the N26 contract's pairs (`docs/contracts/U4A-storewalk-n26.md`),
  so far N26-H's held limits: R4-a = T1 forced paged + T2 inline observe after windows = 1 + an empty import (4 model
  windows) ⇒ rc70 `observation_limit`; T3 control windows = 4 ⇒ capture + aborted release. R4-b = T4 inline mode + T5
  epoch-paged after one queued command (the blind `World`), close and a closed reconfigure to events = retained − 1
  (the count read from a paged capture, aborted first) ⇒ rc70; T6 control at the retained count ⇒ capture + aborted
  release. A refusal case passes only when setup completed, the observe send got no reply, the session's recorded rc
  = 70 and the driver's stderr diagnostic reads `store: unavailable observation_limit` (TestsU4 transport
  `evidence.invocations`; a bare rc70 check also accepted a setup failure — scientist-28).
- Firing record (lane 08049dbb, `.scratch/u4/w3/n26/nh-pair-3.log`; first record lane 821511a2, nh-pair-2.log):
  frozen `~/gate/fvapi-n26a-714bf6de` (before N26-H) = T1 T2 T4 T5 FAIL (stage = a reply: descriptor | inline
  value), T3 T6 PASS; `~/gate/fvapi-n26h-a5a6b946` = T1–T6 PASS.
- Change law: an edit to n26-cases.py, or to the held check it covers (`heldFits` / `heldRefuses` in DevCapture.lean,
  their call sites in `DevRuntime.observe` + `ModelOps.pausedFrame`), reruns it on 714bf6de (T1 T2 T4 T5 still FAIL)
  and on the new driver (T1–T6 PASS). An edit that leaves the driver's sha256 unchanged reruns nothing: the cases
  grade compiled behavior alone. Later N26 pairs (R1–R3, close-drain) join this file with their own firing rows.
