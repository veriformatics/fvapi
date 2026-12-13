import Fvapi.Verify.Replay.Decision
import Fvapi.Verify.Replay.Process

/-! P3: independent frozen challenge → bounded exports → comparator → each pinned kernel.
Only the embedded P4 tooling imports Lean; the shipped runner is Std-only. -/

namespace Fvapi.Verify.Replay

open Fvapi.Json

private def inventoryChecker : String := include_str "../../tools/lean/Inventory.lean"

structure KernelRun where
  result : KernelResult
  wallMs : Nat := 0
  /-- The exit code of an `exited` end (none: deadline). -/
  rc : Option Nat := none
  config : Option String := none
  cause : Option String := none
  /-- The sizes of the kernel's stdout + stderr files (the package keeps `caps.keep_bytes` of each;
  `caps.output_bytes` = `prlimit --fsize`: a write past it fails, in any file the kernel
  writes). -/
  outBytes : Option Nat := none
  errBytes : Option Nat := none

private def statusName : KernelStatus → String
  | .accept => "accept"
  | .reject => "reject"
  | .decline _ => "decline"
  | .crash => "crash"
  | .timeout => "timeout"

private def rcJson (rc : Option Nat) : Value :=
  (rc.map (fun n => Value.int n)).getD .null

private def KernelRun.toJson (k : KernelRun) : Value :=
  .object <| [("name", .str k.result.kernel.name),
    ("lineage", .str (match k.result.kernel.lineage with
      | .lean => "lean" | .nanoda => "nanoda" | .con => "con")),
    ("status", .str (statusName k.result.status)), ("wall_ms", .int k.wallMs),
    ("rc", rcJson k.rc)] ++
    (match k.result.status with | .decline f => [("feature", .str f)] | _ => []) ++
    (k.config.toList.map fun c => ("config", .str c)) ++
    (k.outBytes.toList.map fun n => ("stdout_bytes", .int n)) ++
    (k.errBytes.toList.map fun n => ("stderr_bytes", .int n))

structure Record where
  claim : Claim
  profile : String := ""
  snapshot : String := ""
  snapshotTree : String := ""
  config : String := ""
  exports : Value := .object []
  comparator : Value := .object [("status", .str "not_run"), ("rc", .null)]
  kernels : List KernelRun := []
  facts : Facts := {}
  diagnostics : List String := []

private def Record.toJson (expected : List KernelId) (r : Record) : Value :=
  let (causes, verdict) := judge expected r.facts (r.kernels.map (·.result))
  .object [("claim", .str r.claim.id), ("profile", .str r.profile),
    ("snapshot", .str r.snapshot), ("snapshot_tree", .str r.snapshotTree),
    ("config", .str r.config), ("exports", r.exports), ("comparator", r.comparator),
    ("kernels", .arr (r.kernels.map KernelRun.toJson)),
    ("causes", .arr (causes.map .str)),
    ("verdict", .str (if verdict == .pass then "pass" else "fail")),
    ("diagnostics", .arr (r.diagnostics.map .str))]

private def emit (json : Bool) (v : Value) : IO Unit :=
  if json then IO.println (String.fromUTF8! (print v))
  else IO.println (s!"{(v.get? "claim" >>= Value.asStr?).getD "replay"}: " ++
    s!"{(v.get? "verdict" >>= Value.asStr?).getD "fail"}")

private def invalidInventory (json : Bool) (detail : String) : IO UInt32 := do
  emit json (.object [("error", .str "inventory_invalid"), ("verdict", .str "fail"),
    ("causes", .arr []), ("diagnostics", .arr [.str detail])])
  return 1

private def failure (opts : Options) (inv : Inventory) (cause detail : String)
    (profile : String := "") (more : List String := []) : IO UInt32 := do
  for claim in inv.claims do
    let r : Record := {
      claim, profile, facts := { setupCauses := cause :: more }
      diagnostics := [detail] }
    emit opts.json (r.toJson [])
  return 1

private def stillFrozen (root : System.FilePath) (f : Frozen) (exact : Bool) : IO Bool := do
  try unchanged root f exact catch _ => pure false

private def config (c : Claim) (axioms : List String) : Value :=
  .object [("challenge_module", .str c.proofModule), ("solution_module", .str c.proofModule),
    ("theorem_names", .arr [.str c.proof]), ("definition_names", .arr []),
    ("permitted_axioms", .arr (axioms.map .str))]

private def identity (v : Value) : String := "sha256:" ++ Hash.hex (Hash.sha256 (print v))

private def digestMatches (path : System.FilePath) (expected : String) : IO Bool := do
  try return Hash.hex (← Hash.sha256File path) == expected catch _ => return false

/-- One package attempt as fvapi's run record (the exit code of an `exited` end, else none). -/
private def runOf (k : KernelSpec) (fallback : List Nat) (a : FvaRecheck.Attempt) :
    Option KernelRun :=
  match a.origin, a.status, a.provenance with
  | .run o, some s, some pv =>
    let (status, cause) := Recheck.judged fallback s pv
    some { result := ⟨k.id, status⟩, wallMs := o.wallMs
           rc := match o.end with
             | .exited n => some n
             | _ => none
           outBytes := some o.out.total, errBytes := some o.err.total
           config := a.configSha.map ("sha256:" ++ ·), cause }
  | _, _, _ => none

private def runClaim (opts : Options) (pre directory challenge : System.FilePath)
    (p : Profile) (tools : FvaRecheck.Tools) (claim : Claim) (progress : IO.Ref Record) :
    IO Record := do
  IO.FS.createDirAll directory
  let cfg := config claim opts.axioms
  let configPath := directory / "comparator.json"
  IO.FS.writeBinFile configPath (print cfg)
  makeReadOnly configPath
  let record ← progress.get
  let targets := ([claim.proof] ++ opts.axioms ++ p.comparatorTargets).eraseDups
  let args := #["env", (resolve pre p.exporter.executable).toString, claim.proofModule, "--"] ++
    targets.toArray
  let c ← runProcess challenge directory "challenge-export" p.exportMs p.memoryBytes
    (pre / "bin/lake").toString args
  let s ← runProcess opts.packagePath directory "solution-export" p.exportMs p.memoryBytes
    (pre / "bin/lake").toString args
  unless c.ok && s.ok do
    return { record with facts := { exportsOk := false }, diagnostics := [c.stderr, s.stderr] }
  let challengeHash := Hash.hex (← Hash.sha256File c.stdoutPath)
  let solutionHash := Hash.hex (← Hash.sha256File s.stdoutPath)
  if (← c.stdoutPath.metadata).byteSize == 0 || (← s.stdoutPath.metadata).byteSize == 0 then
    return { record with facts := { exportsOk := false }, diagnostics := ["empty export"] }
  makeReadOnly c.stdoutPath
  makeReadOnly s.stdoutPath
  progress.set { record with exports := .object [("challenge_sha256", .str challengeHash),
    ("solution_sha256", .str solutionHash)] }
  let comp ← runProcess opts.packagePath directory "comparator" p.comparatorMs p.memoryBytes
    (resolve pre p.comparator.executable).toString #["comparator", "--config", configPath.toString,
      "--challenge-from-export", c.stdoutPath.toString,
      "--solution-from-export", s.stdoutPath.toString]
  let cause := comparatorCause comp.rc comp.timedOut comp.stderr
  let record ← progress.get
  progress.set { record with
    comparator := .object [("status", .str (if comp.ok then "accept" else
      if comp.timedOut then "timeout" else "error")), ("rc", rcJson comp.rc),
      ("wall_ms", .int comp.wallMs)]
    facts := { comparatorCause := cause }
    diagnostics := if cause.isSome then [comp.stderr] else [] }
  let record ← progress.get
  unless (← digestMatches c.stdoutPath challengeHash) &&
      (← digestMatches s.stdoutPath solutionHash) do
    return { record with facts := { record.facts with exportsOk := false } }
  if cause.isSome then return record
  -- D131: each kernel alone through the package, so its pins are hashed right before its launch
  -- (a later kernel's pin change stops the run with the earlier results kept).
  for k in p.kernels do
    let record ← progress.get
    let fallback := (Recheck.kernelOf p opts.axioms k).2
    let outcome ← Recheck.run p opts.axioms pre (directory / "recheck") s.stdoutPath solutionHash
      tools k
    let (attempts, causes) := match outcome with
      | .checked as _ _ _ => (as, [])
      | .infra cs as _ => (as, cs)
      | .invalid _ => ([], [])
    if let .invalid ps := outcome then
      return { record with
        facts := { record.facts with
          setupCauses := record.facts.setupCauses ++ ["profile_mismatch"] }
        diagnostics := record.diagnostics ++ ps.map fun x => s!"{x.scope} {x.code} {x.subject}" }
    let pins := causes.filter (·.kind == .pin)
    unless pins.isEmpty do
      -- Every applicable cause: one kernel's pins can hold a missing file and a changed one.
      let gone ← pins.mapM fun c => do return !(← System.FilePath.pathExists (c.path.getD ""))
      return { record with
        facts := { record.facts with
          setupCauses := record.facts.setupCauses ++
            (if gone.any id then ["kernel_missing"] else []) ++
            (if gone.any (!·) then ["kernel_identity_mismatch"] else []) }
        diagnostics := record.diagnostics ++ pins.map fun c => s!"{c.path.getD ""}: {c.msg}" }
    if causes.any (·.kind == .staging) then
      return { record with
        facts := { record.facts with exportsOk := false }
        diagnostics := record.diagnostics ++ causes.map fun c => s!"{c.kind.name}: {c.msg}" }
    let runs := attempts.filterMap (runOf k fallback)
    let record := { record with
      kernels := record.kernels ++ runs
      facts := { record.facts with
        setupCauses := record.facts.setupCauses ++ runs.filterMap (·.cause) }
      diagnostics := record.diagnostics ++ causes.map fun c => s!"{c.kind.name}: {c.msg}" }
    progress.set record
    unless (← digestMatches s.stdoutPath solutionHash) &&
        (← digestMatches c.stdoutPath challengeHash) do
      return { record with facts := { record.facts with exportsOk := false } }
  -- The package's proven fvapi preset must agree with P1's verdict on the same runs.
  let record ← progress.get
  let rs := record.kernels.map (·.result)
  if (complete (p.kernels.map (·.id)) rs && Fvapi.Verify.verdict rs == .pass) !=
      Recheck.policyPass p rs then
    let record := { record with
      facts := { record.facts with
        setupCauses := record.facts.setupCauses ++ ["profile_mismatch"] }
      diagnostics := record.diagnostics ++ ["the package's fvapi policy disagrees with P1"] }
    progress.set record
  progress.get

/-- Every applicable host-preflight cause (P3): per differing pinned kernel file (a library is the
kernel's as much as its executable: the package's own rule) `kernel_missing` when it is gone, else
`kernel_identity_mismatch`; any other host problem → `profile_mismatch`. -/
private def hostCauses (pre : System.FilePath) (p : Profile) (problems : List Problem) :
    IO (List String) := do
  let mut causes : List String := []
  let mut pinned : List String := []
  for (k, i) in p.kernels.zipIdx do
    let files := (s!"kernels[{i}].sha256", k.pinned) ::
      k.libraries.zipIdx.map fun (l, j) => (s!"kernels[{i}].libraries[{j}].sha256", l)
    for (field, f) in files do
      if problems.any (·.field == field) then
        pinned := field :: pinned
        let c := if (← (resolve pre f.executable).pathExists) then "kernel_identity_mismatch"
          else "kernel_missing"
        unless causes.contains c do causes := causes ++ [c]
  if problems.any (fun x => !pinned.contains x.field) then causes := causes ++ ["profile_mismatch"]
  return causes

private def executeWith (opts : Options) (directory : System.FilePath) (inv : Inventory) :
    IO UInt32 := do
  let p ← match ← (readJson opts.profilePath).toBaseIO with
    | .error e => return ← failure opts inv "profile_mismatch" s!"{e}"
    | .ok v => match checkProfile .caller v with
      | .error e => return ← failure opts inv "profile_mismatch" s!"{e.field}: {e.detail}"
      | .ok p => pure p
  unless p.exportMs > 0 && p.comparatorMs > 0 && p.memoryBytes > 0 do
    return ← failure opts inv "profile_mismatch" "caps must be positive" p.id
  let pre ← leanPrefix
  let problems ← checkHost pre p false
  unless problems.isEmpty do
    let causes ← hostCauses pre p problems
    return ← failure opts inv (causes.headD "profile_mismatch")
      ("\n".intercalate (problems.map fun x => s!"{x.field}: {x.detail}")) p.id causes.tail
  let pinned := Recheck.pinProblems p opts.axioms
  unless pinned.isEmpty do
    return ← failure opts inv "profile_mismatch"
      ("\n".intercalate (pinned.map fun x => s!"{x.field}: {x.detail}")) p.id
  let tools ← match ← FvaRecheck.Tools.resolve (Recheck.modeOf p.recheck.mode) with
    | .ok t => pure t
    | .error e => return ← failure opts inv "kernel_missing" s!"kernel launcher: {e}" p.id
  -- D131 R3: a sandbox's /tmp is sized (the package runs an unsized one with a note alone).
  unless tools.notes.isEmpty do
    return ← failure opts inv "kernel_missing" s!"kernel launcher: {"; ".intercalate tools.notes}"
      p.id
  let (snapshotId, frozen) ← match ← (snapshot opts.expectedSource inv.claims).toBaseIO with
    | .error e => return ← failure opts inv "challenge_mismatch" s!"{e}" p.id
    | .ok x => pure x
  let challenge := directory / "challenge"
  IO.FS.createDirAll challenge
  let challengeFrozen ← materialize opts.expectedSource challenge frozen inv.claims
  let lake := (pre / "bin/lake").toString
  let built ← runProcess opts.packagePath directory "solution-build" p.exportMs p.memoryBytes
    lake (#["build"] ++ inv.roots.toArray)
  unless (← stillFrozen opts.expectedSource frozen true) &&
      (← stillFrozen challenge challengeFrozen true) do
    return ← failure opts inv "challenge_mismatch"
      "frozen inputs changed during solution build" p.id
  unless built.ok do return ← failure opts inv "export_failed" built.stderr p.id
  let checker := directory / "Inventory.lean"
  IO.FS.writeFile checker inventoryChecker
  let checked ← runProcess opts.packagePath directory "inventory" p.exportMs p.memoryBytes
    lake #["env", "lean", "--run", checker.toString, opts.inventoryPath.toString,
      (opts.packagePath / "docs/obligations.md").toString]
  unless checked.ok do return ← invalidInventory opts.json checked.stderr
  let got ← runtimeDigest pre
  unless got == p.runtimeSha256 do
    return ← failure opts inv "profile_mismatch" s!"runtime.sha256: {got} != {p.runtimeSha256}" p.id
  let builtChallenge ← runProcess challenge directory "challenge-build" p.exportMs p.memoryBytes
    lake (#["build"] ++ (inv.claims.map (·.proofRoot)).eraseDups.toArray)
  unless builtChallenge.ok do
    let output ← IO.FS.readFile builtChallenge.stdoutPath
    return ← failure opts inv "export_failed" (builtChallenge.stderr ++ output) p.id
  let mut records := []
  for (claim, i) in inv.claims.zipIdx do
    -- Exception boundaries retain committed observations, not the stack's last local snapshot.
    let progress ← IO.mkRef ({
      claim, profile := p.id, snapshot := snapshotId, snapshotTree := frozen.identity
      config := identity (config claim opts.axioms) } : Record)
    let r ← try
      runClaim opts pre (directory / s!"claim-{i}") challenge p tools claim progress
    catch e => do
      let record ← progress.get
      pure { record with
        facts := { record.facts with exportsOk := false }
        diagnostics := record.diagnostics ++ [s!"{e}"] }
    records := records ++ [r]
  let inputsOk := (← stillFrozen opts.expectedSource frozen true) &&
    (← stillFrozen challenge challengeFrozen true)
  let mut allPass := !records.isEmpty && records.length == inv.claims.length
  let expected := p.kernels.map (·.id)
  for r in records do
    let r := { r with facts := { r.facts with snapshotOk := inputsOk } }
    allPass := allPass && (judge expected r.facts (r.kernels.map (·.result))).2 == .pass
    emit opts.json (r.toJson expected)
  return if allPass then 0 else 1

private def execute (opts : Options) (directory : System.FilePath) : IO UInt32 := do
  let raw ← match ← (IO.FS.readBinFile opts.inventoryPath).toBaseIO with
    | .error e => return ← invalidInventory opts.json s!"{e}"
    | .ok raw => pure raw
  let value ← match decode raw with
    | .error e => return ← invalidInventory opts.json s!"{repr e}"
    | .ok value => pure value
  let inv ← match readInventory value with
    | .error e => return ← invalidInventory opts.json s!"{e.field}: {e.detail}"
    | .ok inv => pure inv
  try
    -- Build hooks can rewrite package metadata; P4 checks the exact bytes that supplied our rows.
    let inventoryPath := directory / "inventory.json"
    IO.FS.writeBinFile inventoryPath raw
    makeReadOnly inventoryPath
    executeWith { opts with inventoryPath } directory inv
  catch e => failure opts inv "export_failed" s!"{e}"

/-- Cleanup owns one private tree; every child process is supervised by its own finite deadline. -/
def run (opts : Options) : IO UInt32 := do
  let directory ← temporaryDirectory
  try
    execute opts directory
  catch e =>
    emit opts.json (.object [("error", .str "replay_error"), ("verdict", .str "fail"),
      ("causes", .arr [.str "export_failed"]), ("diagnostics", .arr [.str s!"{e}"])])
    return 1
  finally
    IO.FS.removeDirAll directory

end Fvapi.Verify.Replay
