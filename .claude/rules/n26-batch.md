---
paths:
  - "tests/store/model/N26BatchProbe.lean"
  - "tests/store/model/n26-batch-plants.sh"
  - "Fvapi/Store/ObservePage.lean"
  - "Fvapi/Store/ObserveEmit.lean"
---

# SW-N26s batched page plan vs the wide oracle (`tests/store/model/N26BatchProbe.lean`)

- Run on vflab from the repo root: `lake build fvapi-store-n26-batch-probe &&
  .lake/build/bin/fvapi-store-n26-batch-probe [n]` (n = the fixture's history length, default 1,100); rc 0 = every case
  passed (`n26-batch n=… cases=N none=… uncached=… uncached_parts=… failed=0`), 1 = a failure
  (`n26-batch FAIL <section>-p<p>-c<limit>-b<b>: …`), 2 = the fixture refused.
- Checks contract v2.4 K3 at forced batch sizes: `ObservePage.sourceBatchPlan` at b ∈ {0, 1, 2, 3, 16, 128, w − 1, w,
  pageItems} (w = the window) against the wide row plan `sourceRowsPlan` on a model source with all 15 sections (tables
  built by `ModelTables.Tables.step`; 10-byte images in 4-byte chunks = 3 parts each; acknowledgment generations + event
  values of differing widths), positions {0, 1, total / 2, 1,024, total − 1, total} × byte limits {16 MiB, 32 KiB,
  4 KiB, 300}: both plans absent, or the same k, H, m, D; `ObservePage.write` of the batched plan = the frozen
  `writeFrame` of the wide reply, every block ≤ `blockBytes`; the batched plan's denoted reply, written by `writeFrame`,
  = the same bytes. Coverage counts printed: cells without the cache (b < w) + those with attachments.
- Why: `N26Batch` + `N26Dispatch` prove batched = wide at the model level (S + E-A28 + the held invariant); the session
  loop runs b = pageItems (the cache case) until w2, so the uncached arms (`countRest`, `itemsSrc`, `metasSrc`,
  `attsSrc`, the denotation's re-read) run only under a forced b: this probe + the seam arms carry their IO + their
  transcription.
- Firing record (n = 1,100): clean = 2,324 cases, 114 both absent, 955 uncached, 84 uncached with parts, 0 failed
  (≈ 139 s); plants (`n26-batch-plants.sh`, sha256 19d1215d…): failed cases BP1 460, BP2 737, BP3 84, BP4 955, BP5 604,
  BP6 72, BP7 84 (each rc 1); restored: files byte-identical, rc 0.
- Plants = `tests/store/model/n26-batch-plants.sh` (on vflab from the repo root; rc 0 = every plant fired, the files
  restored + the restored probe passed): BP1 `countRest` skips a row per batch, BP2 the rest folds from `Carry.init`,
  BP3 `batchFrame`'s uncached attachment ids start at p + 2, BP4 the denotation re-reads from p + 1, BP5 `itemsSrc`'s
  later batches start one row late, BP6 `metasSrc`'s next ordinal + 1, BP7 `attsSrc` scans m − 1 rows per batch.
- Coverage limit: one fixture shape (chunk 4, n = 1,100, one model source); the frontier + the dispatch route =
  `N26Dispatch` (model) + the driver suites at b = pageItems; IO faults = the writer probe's.
- Change law: an edit to the batched plan (`sourceBatchPlan`, `countRest`, `Carry.step`, `batchFrame`, the batch arms
  of `FramePlan.denote` + `write`) or to ObserveEmit's batched pieces (`memberPieceB`, `objB`, `membersB`, `itemsB`,
  `itemsSrc`, `blobsB`, `metasSrc`, `attsSrc`, `readRows`, `BatchSrc.size`) reruns this probe + C2 (`N26Batch`,
  `N26Dispatch`); an edit to the probe's cases or checks reruns the plants. The probe + the plants join the U4A close
  store-control stage (rc 0).
