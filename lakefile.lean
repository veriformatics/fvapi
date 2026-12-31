import Lake
open Lake DSL System

package fvapi where
  version := v!"0.1.0"
  description :=
    "An API for formal verification: library lookups, bundles the caller re-checks, " ++
    "proven checkers."
  keywords := #["formal-verification", "lean", "api"]
  license := "Apache-2.0 WITH LLVM-exception"
  licenseFiles := #["LICENSE"]
  testDriver := "«fvapi-tests»"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩]

/-! ## Native code: HACL*'s verified SHA-256 + fvapi's shim (`docs/contracts/U3-codecs.md` S2) -/

def haclDist : FilePath := "vendor" / "hacl-star" / "dist"

/-- `-I` roots + the toolchain compiler's own flags: host paths, so weak (a moved checkout must
not rebuild); their content is traced through `cTrace`. The toolchain's clang ships no libc
headers (`-nostdinc`) and HACL's headers need some (`string.h`, `endian.h`): the system's glibc
headers (`libc6-dev`) follow clang's builtin ones. -/
def cWeakArgs (pkg : Package) : FetchM (Array String) := do
  let roots := #[haclDist / "gcc-compatible", haclDist / "karamel" / "include",
    haclDist / "karamel" / "krmllib" / "dist" / "minimal"]
  return (roots.flatMap fun r => #["-I", (pkg.dir / r).toString]) ++
    #["-I", (← getLeanIncludeDir).toString] ++ (← getLeanInstall).ccFlags ++
    #["-isystem", "/usr/include/x86_64-linux-gnu", "-isystem", "/usr/include"]

/-- Lake traces a C source + its flags alone: every header (vendored + fvapi's) and the toolchain
(compiler + `lean.h`) join the trace, so a changed header or toolchain rebuilds the objects.
`computeFileHash`, not `fetchFileTrace`: the latter caches `<file>.hash` beside each header,
littering the byte-checked vendored tree. -/
def cTrace (pkg : Package) : JobM BuildTrace := do
  let headers := (← (pkg.dir / haclDist).walkDir) ++ (← (pkg.dir / "c").walkDir)
  let mut trace ← getLeanTrace
  for h in headers.qsort (·.toString < ·.toString) do
    if h.extension == some "h" then
      trace := trace.mix (.ofHash (← computeFileHash h) h.toString)
  return trace

input_file hacl_sha2.c where
  path := haclDist / "gcc-compatible" / "Hacl_Hash_SHA2.c"

input_file fvapi_sha256_core.c where
  path := "c" / "fvapi_sha256_core.c"

input_file fvapi_sha256.c where
  path := "c" / "fvapi_sha256.c"

/-- HACL's upstream build flags; the shim adds warnings as errors (HACL's generated C keeps its
own warning policy). -/
target hacl_sha2.o pkg : FilePath := do
  buildO (pkg.buildDir / "c" / "hacl_sha2.o") (← hacl_sha2.c.fetch) (← cWeakArgs pkg)
    #["-std=gnu11", "-O3", "-fPIC"] (← getLeanCc) (cTrace pkg)

target fvapi_sha256_core.o pkg : FilePath := do
  buildO (pkg.buildDir / "c" / "fvapi_sha256_core.o") (← fvapi_sha256_core.c.fetch)
    (← cWeakArgs pkg) #["-std=gnu11", "-O3", "-fPIC", "-Wall", "-Wextra", "-Werror"] (← getLeanCc)
    (cTrace pkg)

target fvapi_sha256.o pkg : FilePath := do
  buildO (pkg.buildDir / "c" / "fvapi_sha256.o") (← fvapi_sha256.c.fetch) (← cWeakArgs pkg)
    #["-std=gnu11", "-O3", "-fPIC", "-Wall", "-Wextra", "-Werror"] (← getLeanCc) (cTrace pkg)

input_file fvapi_fsync.c where
  path := "c" / "fvapi_fsync.c"

target fvapi_fsync.o pkg : FilePath := do
  buildO (pkg.buildDir / "c" / "fvapi_fsync.o") (← fvapi_fsync.c.fetch) (← cWeakArgs pkg)
    #["-std=gnu11", "-O3", "-fPIC", "-Wall", "-Wextra", "-Werror"] (← getLeanCc) (cTrace pkg)

input_file fvapi_store.c where
  path := "c" / "fvapi_store.c"

target fvapi_store.o pkg : FilePath := do
  buildO (pkg.buildDir / "c" / "fvapi_store.o") (← fvapi_store.c.fetch) (← cWeakArgs pkg)
    #["-std=gnu11", "-O3", "-fPIC", "-Wall", "-Wextra", "-Werror"] (← getLeanCc) (cTrace pkg)

input_file fvapi_net.c where
  path := "c" / "fvapi_net.c"

target fvapi_net.o pkg : FilePath := do
  buildO (pkg.buildDir / "c" / "fvapi_net.o") (← fvapi_net.c.fetch) (← cWeakArgs pkg)
    #["-std=gnu11", "-O3", "-fPIC", "-Wall", "-Wextra", "-Werror"] (← getLeanCc) (cTrace pkg)

input_file fvapi_fixture.c where
  path := "c" / "fvapi_fixture.c"

target fvapi_fixture.o pkg : FilePath := do
  buildO (pkg.buildDir / "c" / "fvapi_fixture.o") (← fvapi_fixture.c.fetch) (← cWeakArgs pkg)
    #["-std=gnu11", "-O3", "-fPIC", "-Wall", "-Wextra", "-Werror"] (← getLeanCc) (cTrace pkg)

target libfvapinative pkg : FilePath := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "fvapinative")
    #[← hacl_sha2.o.fetch, ← fvapi_sha256_core.o.fetch, ← fvapi_sha256.o.fetch,
      ← fvapi_fsync.o.fetch, ← fvapi_store.o.fetch, ← fvapi_fixture.o.fetch,
      ← fvapi_net.o.fetch]

/-! ## Lean targets -/

/-- `include_str` alone is not a Lake-traced input: replay must embed the current checker. -/
input_file inventory_source where
  path := "tools" / "lean" / "Inventory.lean"

lean_lib Fvapi where
  needs := #[`@/inventory_source]
  moreLinkObjs := #[libfvapinative]

/-- fva's shared multi-kernel re-check (D131): the released package's library, vendored byte-exact
(`vendor/fvaRecheck/lock.json`, `tools/vendor-fvarecheck.py`) and built in this package, so
replay's frozen snapshot holds its sources (a Lake `require` would fetch inside challenge
builds). -/
lean_lib FvaRecheck where
  srcDir := "vendor" / "fvaRecheck"

/-- The package's own proofs (`Policy.eval` ↔ `Pass`, `classify` satisfies `Classify`, the fvapi
bridge), rebuilt here on the vendored bytes. -/
lean_lib FvaRecheckProof where
  srcDir := "vendor" / "fvaRecheck"
  roots := #[`FvaRecheck.Proof]

/-- What a checker of the library is made of (`docs/contracts/U10-check.md` A): imports `Init`
alone; an entry's package holds this very file, elaborated there under Lean's default options. -/
lean_lib FvapiKit

/-- What specifications, proofs + native controls name of the store beyond what a program needs:
versions that a proved equality replaced, relations, cost models. `Fvapi/Store/X.lean`'s part =
`FvapiRef/Store/X.lean`; never imported by shipped code (gate stage `imports`). -/
lean_lib FvapiRef where
  globs := #[.submodules `FvapiRef]

/-- Audit tree (never imported by shipped code): reviewed vocabulary, closed claims, proofs. -/
lean_lib FvapiProofs where
  globs := #[.one `FvapiProofs, .submodules `FvapiSpec, .submodules `FvapiSelf,
    .submodules `FvapiProof]

/-- Coverage-guided fuzz targets (`docs/contracts/U3-codecs.md` "Fuzz", `tools/fuzz.sh`): one
`@[export]` entry each, its IR C + import closure compiled into the engine + replay builds; never
shipped (gate stage `imports`). -/
lean_lib FvapiFuzz where
  globs := #[.submodules `FvapiFuzz]

@[default_target]
lean_exe fvapi where
  root := `Main

/-- The caller-side component that links the Lean elaborator (`docs/contracts/U5-lookup.md` D8):
nothing under `Fvapi/` or `Main.lean` imports it (gate stage `imports`). -/
lean_lib FvapiLean where
  globs := #[.one `FvapiLean, .one `FvapiLean.Challenge, .submodules `FvapiLean.Digest,
    .andSubmodules `FvapiLean.Certificate]

/-- `fvapi digest`'s helper, needed beside `fvapi`: elaborates the caller's file, so it interprets +
exports symbols. -/
@[default_target]
lean_exe «fvapi-digest» where
  root := `FvapiLean.DigestMain
  supportInterpreter := true
  moreLinkArgs := #["-lLeanExport"]

lean_exe «fvapi-tests-digest» where
  root := `tests.digest.Vectors

lean_exe «fvapi-tests» where
  root := `Tests

lean_exe «fvapi-tests-host» where
  root := `tests.verify.Host

lean_exe «fvapi-tests-regex» where
  root := `tests.verify.Regex

lean_exe «fvapi-tests-replay» where
  root := `tests.replay.Io

/-- Blind U2 suite: the shipped kernel policy vs an independent oracle. -/
lean_lib TestsU2 where
  globs := #[.submodules `TestsU2]

lean_exe «fvapi-tests-u2» where
  root := `TestsU2.Policy

/-- Blind U3 suite (contract + independent oracle); `TestsU3.Api` is its only implementation
import. -/
lean_lib TestsU3 where
  globs := #[.submodules `TestsU3]

lean_exe «fvapi-tests-u3» where
  root := `TestsU3.Main

/-- The oracle's crosscheck, built without the implementation adapter. -/
lean_exe «fvapi-tests-u3-oracle» where
  root := `TestsU3.OracleMain

/-- Blind U3 part B: `TestsU3B.Api` is the sole public Fsync import. -/
lean_lib TestsU3B where
  globs := #[.submodules `TestsU3B]

lean_exe «fvapi-tests-u3b» where
  root := `TestsU3B.Main

lean_lib TestsStoreFormats where
  globs := #[.submodules `tests.store.formats]

lean_exe «fvapi-store-formats» where
  root := `tests.store.formats.Smoke

/-- Controls of the store's reviewed relations (a fixture each side of a rule): build = check. -/
lean_lib TestsStoreControls where
  globs := #[.one `tests.store.model.IssueEntry, .one `tests.store.model.Current,
    .one `tests.store.model.ExpiryOrder, .one `tests.store.model.ResolveOnce,
    .one `tests.store.model.WorldShape]

/-- The native test driver beside a witness: every libc call + answer steps through
`FvapiSpec/StoreNative.lean`. The driver's command line, so any suite runs on it. -/
lean_exe «fvapi-store-native-conform» where
  root := `tests.store.native.Conform

/-- The engine under many callers + a kernel in the test's hand, the pure backend its oracle. -/
lean_exe «fvapi-store-engine-probe» where
  root := `tests.store.native.Engine

/-- What the engine's operations cost: CPU, time, memory. -/
lean_exe «fvapi-store-bench» where
  root := `tests.store.cost.Bench

/-- A store under the load of two years. -/
lean_exe «fvapi-store-load» where
  root := `tests.store.cost.Load

/-- The lookup over a running engine: its replies, its records, what comes between. -/
lean_exe «fvapi-lookup-probe» where
  root := `tests.lookup.Cases

/-- The nearest entry over WebAssembly files. -/
lean_exe «fvapi-code-near» where
  root := `tests.code.Near

/-- A bundle's functions over files. -/
lean_exe «fvapi-bundle-probe» where
  root := `tests.bundle.Probe

/-- The service's loops over a scripted system. -/
lean_exe «fvapi-serve-loops» where
  root := `tests.serve.Loops

/-- What a lookup costs, by the shape of the library. -/
lean_exe «fvapi-lookup-bench» where
  root := `tests.lookup.Bench

lean_exe «fvapi-store-engine-host» where
  root := `TestsU4N.EngineHost

/-- Random histories: the engine's steps over the reviewed kernel text, faults + power loss. -/
lean_exe «fvapi-store-native-walk» where
  root := `tests.store.native.Walk

/-- What several store tests share. -/
lean_lib TestsStoreShared where
  roots := #[`tests.store.model.LiveCheck, `tests.store.native.Commands, `tests.store.native.Kernel,
    `tests.store.native.Library, `tests.store.native.Rig, `tests.store.cost.Gauge,
    `tests.store.cost.Limits]

lean_exe «fvapi-store-model-smoke» where
  root := `tests.store.model.Smoke

lean_exe «fvapi-store-a4-seam» where
  root := `tests.store.model.A4Seam

lean_exe «fvapi-store-a7-seam» where
  root := `tests.store.model.A7Seam

lean_exe «fvapi-store-a1-seam» where
  root := `tests.store.model.A1Seam

lean_exe «fvapi-store-a5-seam» where
  root := `tests.store.model.A5Seam

lean_exe «fvapi-store-a8-seam» where
  root := `tests.store.model.A8Seam

lean_exe «fvapi-store-resolve-smoke» where
  root := `tests.store.startup.RetainedResolution

lean_exe «fvapi-store-startup-smoke» where
  root := `tests.store.startup.Smoke

lean_exe «fvapi-store-snapshot-smoke» where
  root := `tests.store.model.SnapshotSurface

/-- E-A40 measurement probe: compiled allocation counts (runtime heartbeats) vs `Store.Cost`. -/
lean_exe «fvapi-store-cost-probe» where
  root := `tests.store.model.CostProbe

/-- E-A40 slice 1b probe: the typed proposal region + its guards (heartbeats vs `Store.Cost`). -/
lean_exe «fvapi-store-cost-probe-typed» where
  root := `tests.store.model.CostProbeTyped

/-- E-A40 observer controls: known allocation shapes for `alloc-observe.sh`. -/
lean_exe «fvapi-store-alloc-controls» where
  root := `tests.store.model.AllocControls

/-- E-A40 C6 controls: Lean allocation routes as `fresh-observe.py` regions. -/
lean_exe «fvapi-store-fresh-controls» where
  root := `tests.store.model.FreshControls

/-- E-A40 C2 probe: the μ input charge vs the legacy counter + decode/source bounds. -/
lean_exe «fvapi-store-input-probe» where
  root := `tests.store.model.CostProbeInput

/-- E-A40 slice 2a probe: graph seam (TreeMap inserts, JSON decode, DFS) vs twins. -/
lean_exe «fvapi-store-cost-probe-graph» where
  root := `tests.store.model.CostProbeGraph

/-- E-A40 slice 2b probe: a request-ticket prefix vs its folded envelope. -/
lean_exe «fvapi-store-cost-probe-compose» where
  root := `tests.store.model.CostProbeCompose

/-- E-A40 slice 2a probe: the DFS seam (`visitListFast` over staged blobs) + its primitives. -/
lean_exe «fvapi-store-cost-probe-dfs» where
  root := `tests.store.model.CostProbeDfs

/-- E-A40 slice 2a probe: the record read path (scalars, schema, print, decode, payloads). -/
lean_exe «fvapi-store-cost-probe-record» where
  root := `tests.store.model.CostProbeRecord

/-- E-A40 slice 2a probe: `visitListFast` over staged record closures (corpus + synthetic). -/
lean_exe «fvapi-store-cost-probe-closure» where
  root := `tests.store.model.CostProbeClosure

/-- Store walks SW-K2 property probe: index sidecar edits vs a sorted-list model + P23 shape. -/
lean_exe «fvapi-store-index-parts-probe» where
  root := `tests.store.model.IndexPartsProbe

/-- E-A40 slice 2a, model-only: the record read charge on adversarial record bytes per byte. -/
lean_exe «fvapi-store-cost-adversary» where
  root := `tests.store.model.CostAdversary

/-- Tier B G2-M-R: history readers + writer on a synthesized history,
as `fresh-observe.py` regions. -/
lean_exe «fvapi-store-hist-reader-probe» where
  root := `tests.store.model.HistReaderProbe

/-- SW-N26s c2b observable: every observation section's page rows (`ObserveRows.sectionRows`) on
long histories, as `fresh-observe.py` regions (`tests/store/model/n26-readers.py`). -/
lean_exe «fvapi-store-n26-reader-probe» where
  root := `tests.store.model.N26ReaderProbe

/-- SW-N26s checkpoint 2 (contract v2.4 Writer): the streamed writers' block bound, bytes + fault
prefixes into a recording sink (`tests/store/model/N26WriterProbe.lean`; rc 0 = every case
passed). -/
lean_exe «fvapi-store-n26-writer-probe» where
  root := `tests.store.model.N26WriterProbe

/-- SW-N26s c4 (contract v2.4 K3): the batched page plan at forced batch sizes against the wide row
plan on a model source with every section — k, H, m, D, the written bytes + the denoted reply
(`tests/store/model/N26BatchProbe.lean`; rc 0 = every case passed). -/
lean_exe «fvapi-store-n26-batch-probe» where
  root := `tests.store.model.N26BatchProbe

/-- Tier B M4 §3: nested-attempt readers, synthetic overflow + the refreshViews error exit as
`fresh-observe.py` regions (`tests/store/tierb/m4-probe.py rp`). -/
lean_exe «fvapi-store-m4-reader-probe» where
  root := `tests.store.tierb.M4ReaderProbe

/-- Store walks SW-A6: the construction checker's NEW-root meaning per family on a synthetic step
(`tests/store/tierb/m4-probe.py mp`: the frozen scan's false tail, counted at each loop pin). -/
lean_exe «fvapi-store-m4-meaning-probe» where
  root := `tests.store.tierb.M4MeaningProbe

/-- E-A40: the shipped session loop printing each writer frame's envelope before it runs
(`tests/store/model/active-work.py`). -/
lean_exe «fvapi-store-active-probe» where
  root := `tests.store.model.ActiveProbe
