---
paths:
  - "tests/store/model/n26-readers.py"
  - "tests/store/model/N26ReaderProbe.lean"
  - "Fvapi/Store/ObserveRows.lean"
  - "Fvapi/Store/ObservePages.lean"
  - "Fvapi/Store/ObserveWindow.lean"
  - "Fvapi/Json/Size.lean"
  - "FvapiProof/Store/N26Charge.lean"
---

# SW-N26s section readers (`tests/store/model/n26-readers.py` + `N26ReaderProbe.lean`)

- Run on vflab from the repo root, with no build beside it (sudo bpftrace through `fresh-observe.py`,
  `.claude/rules/observer.md`): `python3 -I tests/store/model/n26-readers.py grid PROBE` (the green run of record, ≈ 5 h)
  | `sweep PROBE N1,… SHAPE TARGET K SECTIONS --expect flat|grow [--grow S,…] [--matched] [--repeat]` | `controls PROBE
  N1,…` | `regrade LOG… [--expect …] [--grow …] [--matched] [--sections … --sizes …]` | `red LOGDIR` (the red arm of record: 88
  registered cells by name, each regraded against its prediction; a missing log fails) | `plants LOGDIR` (the planted
  regrade inputs rebuilt from two red cells: each must fail) | `layout LOG…` (each warm return = L8 × rows + 24: the
  native evidence for `FvapiProof.Store.N26Charge`'s tariff, never a fit); regrade / red / plants / layout read logs
  alone (any host); rc 0 = pass, 1 = a failed
  expectation, a problem or an incomplete / unmatched cell, 2 = usage. PROBE = `lake build fvapi-store-n26-reader-probe`,
  frozen per arm as `~/gate/fvapi-n26rd-<sha8>/` + SHA256SUMS + SOURCE (the tree it was built from).
- What it grades = contract v2.3 Readers at the unit level: each section's page rows (`ObserveRows.sectionRows` +
  `widthSum` = the shipped page read) as one observed region over a WF fixture (`ModelTables.Tables.step`; histories
  of N entries; shapes a + b), the warm call's (live at return, peak, alloc). Outside the regions: rows → the frozen
  window's items (+ data parts), row marks without ordinals. flat = identical marks + live + each step's peak growth ≤
  24 B × the slice's printed-width growth (`Json.Size.intSize` builds one 24 B list cell per printed digit) = a coarse
  witness against history copies; matched cells (`--matched`: identical widths across N) = exact flat; grow = peak
  strictly increasing past the allowance. alloc = descriptive (a bounded-live walk may allocate per visit).
- Firing record — red arm = lane afe07529 (the c2a readers), probe `~/gate/fvapi-n26rd-fe794c1a` (sha256 fe794c1a98dc3f66…),
  logs `~/gate/fvapi-n26rd-red-logs-fe794c1a.tgz`: controls copy (0, 24·N, 24·N) / churn (0, 100, 100·N) / none (0, 0, 0);
  directory_pending_bindings + data GROW at every cell whose slice overlaps the long bucket — peak slope 56 | 48 B
  per history entry (exact from N = 10³ on; at N = 10² some cells peak elsewhere), the other 13 sections FLAT | FLAT-W; slices that never reach it stay flat (K = 1 newest: dpb + data; K = 1
  oldest: data — 3 registered prediction errors on shape a, predicted for shape b); matched C (shapes a + b, middle, K 1,024, N 30,004 + 90,004; logs `~/gate/fvapi-n26rd-C-red-logs-fe794c1a.tgz`): dpb + data GROW (+56 | +48 B per entry), the other 13 identical (live, peak) at identical widths; v2's exact
  flat fired on 52 width-only series = grade v3 (lane a282bdd6). Green arm (c2b): `grid` on the frozen c2b probe `~/gate/fvapi-n26rd-e8d4dcb7` (harness 208e3530) PASSED — runs 52, failed 0 (controls as designed; its 51 sweeps regraded one by one: 614 FLAT + 151 FLAT-W, the matched C cells exact; `layout` over all 142 green + red logs: 5,070 warm returns = rows × L8 + 24); the 18 shape-b 13-section red cells on the red probe all FLAT ⇒ the red set is complete (86 registered sweeps + C a + b, regrade bad 0). Logs `~/gate/fvapi-n26rd-green-logs-fvapi-n26rd-e8d4dcb7.tgz`, `~/gate/fvapi-n26rd-red-logs-fe794c1a.tgz` (87 files). Checkpoint 1 (lane d831d6a0, harness 930d4ecb…): `red` over the red logs + C a + b = 88 cells bad 0 (output = the old manifest script's); `plants` 3/3 fired (a removed log → MISSING, rc 1); `layout` over the 142 logs = 5,070 warm returns bad 0.
- Coverage limit: the readers on a WF core, not driver sessions (the driver-level native cells = review row "SW-N26
  acceptance"); requested bytes inside the region, not RSS; the warm call; visits not graded (counted work, contract
  v2.3); chunk size 4; 3 files + 3 directories (key iteration is not the claim); FLAT-W admits ≤ 24 B per printed
  digit (≤ 0.0043 | 0.273 B per history entry at K = 16 | 1,024) ⇒ exact flatness is tested only where the widths
  stay equal: C (middle, K = 1,024, both shapes), every data cell (its printed width never changes with N), oldest,
  long+1, other + end; dpb at middle, middle+1, middle+2 + newest and the other sections' width-growing cells =
  coarse witnesses; the
  reported width = the frozen items' printed size by `N26Rows.width_eq` (E-A28) + the identity check, not recomputed
  natively; the all-input bound = the proofs (`N26Window.spineMeet_length`, `N26Rows.pendingBindingsPartB_eq` /
  `pendingChunksB_eq`), the observable = their native witness on the registered cells.
- Change law: an edit to a section reader (`ObserveRows` row windows, `ObservePages` history helpers,
  `ObserveWindow.flat*` / `spineMeet`) or to `Json.Size` rebuilds + freezes the probe and reruns `grid` (rc 0);
  an edit to the runner's grade or cell logic reruns `red LOGDIR` over the red logs (`~/gate/fvapi-n26rd-red-logs-fe794c1a.tgz` + C-red-a /
  C-red-b from `~/gate/fvapi-n26rd-C-red-logs-fe794c1a.tgz`: dpb + data GROW where the slice overlaps the long bucket,
  the rest FLAT | FLAT-W, C as recorded; rc 0) + `plants LOGDIR` (rc 0) + `layout` over the 142 logs of record (bad 0);
  an edit to the L8 tariff (`N26Charge`) or to a `Row` constructor's fields moves the runner's `L8` table with it
  (= `N26Charge.charge` per section) + reruns `layout`; an edit to the probe's fixture,
  positions or regions rebuilds BOTH arms from their trees and reruns their records. A probe binary that changes
  only because its closure links a changed non-reader module (cp2 df47075a: `DevProtocol` ⇒ b272a14b…) reruns nothing.
