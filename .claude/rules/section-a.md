---
paths:
  - "tests/store/model/a[1235678]-cases.py"
  - "tests/store/model/A[1578]Seam.lean"
  - "tests/store/model/section-a-mutants.py"
  - "Fvapi/Store/{A3Overlay,PointSidecars,AttemptPositions,AttemptFacts,BasisIndex,DescriptorPoints,GraphBy,GraphValues,ProposalBy,Prepare,Seal,Startup,DevRuntime}.lean"
---

# Section A decision twins (SW-A1 … A8; A4 = `a4-seam.md`): targeted cases, seams, mutants

- Each twin = its frozen decision by proof (`FvapiProof.Store.FrozenDriver.dispatch_*` closes the driver) ⇒ the tests pass
  on pre-twin drivers too: their credit = the planted variants they kill.
- Cases `tests/store/model/aN-cases.py` (a1 a2 a3 a5 a6 a7 a8) = the `| SW-AN |` test clauses the blind suite of record leaves
  partial or undriven; each case's commands + expected tags = the file's docstring. Accepted commands go through the blind
  suite's oracle-checked World, refusals = raw sends with contract-derived expectations (its SerialOracle ranks caller + CAS
  before attempt evolution + ignores an admit's attempt). A TestsU4 draft stamps the next generation at creation ⇒ draft
  right before its batch.
- Seams `A1Seam` `A5Seam` `A7Seam` `A8Seam` = the clauses no native route reaches (malformed receipt tuples + attempts, which the
  codecs refuse first; twin identities; values at 2^53 - 1 + past it; malformed groups; C09 alias refs), in process on
  hand-built states: twin = frozen = the expectation read off the contract. A5's 4 malformed-group rows + A8's 3 invalid-state
  rows assert the violated validity premise, the twin's verdict on them = INFO (the twins' domain = valid serial prestates).
- Run (vflab, repo root, blind tree at `.lake/blind`): `python3 -I tests/store/model/aN-cases.py DRIVER .lake/blind [T…]`;
  `lake build fvapi-store-aN-seam && .lake/build/bin/fvapi-store-aN-seam`; rc 0 = every row passed, 1 = a red, 2 = usage.
- Mutants: `python3 -I tests/store/model/section-a-mutants.py list | clean [FAMILY …] | run [FAMILY | NAME …]` = 81 single-site
  source variants, each patched into the workspace, built (driver + seam), run against its family's cases + seam, restored
  (≈ 1 min each, all ≈ 80 min). `KILLS` = the exact failing set per variant: DIFF = another set (a missing kill = lost
  coverage; an extra one = explain, then pin), ANCHOR = the text moved (re-derive the variant by its meaning), BUILD = it no
  longer compiles.
- Firing record: lane 58ba7fbe, driver 90697e0b: clean a1 53, a2 3, a3 3, a5 40, a6 3, a7 44, a8 33 rows; 81 of 81 as pinned.
- Read a kill set with these: a5 `nohead` = equivalent (the head group's point is in the map on every positive committed
  group), kills nothing. a2 `sealnone` + `noidem` pass here; the blind cases
  `D06-shared-committed-staged-namespace` | `C21-batch-created-replay-reject-following-success` kill them; a8 `c06new`
  | `c09nogens` also fail `C06-same-batch-C09-not-yet-committed` | `C09-provision-orphan-selection-exact-noop` there. a7
  `noshapeU` + `noordU` change no driver outcome (the update + admit guards conjoin `attemptAppend` on the same event): the
  seam alone kills them. a6 T2 = the control (R′ valid alone, so T1's refusal = the binding): no variant kills it.
- Change law: an edit to a family's cases, its seam or the code its variants patch (`list` names the files) → `clean` + `run`
  of that family, + the blind cases above when a2 or a8 is one; an edit that is comment-only, or that leaves the clean
  driver's + seams' sha256 unchanged → nothing: they grade compiled behavior alone.
