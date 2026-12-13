import FvaRecheck.Bundle
import FvaRecheck.Policy
import FvaRecheck.Regex
import FvaRecheck.SourceKey

/-! The re-check (contract C6): validate → pin preflight (every selected kernel's pinned files
hashed once, before any process or cache read) → staging (the export + canaries copied into the
caller's work dir, each copy hashed) → the proof attempts (groups of `proofJobs`, each awaited),
then the canary attempts (cache first, `canaryJobs` side by side), every attempt to its end
whatever another's → statuses (`classify`, lineage from the profile) → `Policy.eval` + `covered`,
or the causes of an infrastructure failure (no verdict). `matrix` = every listed kernel × specimen.
-/

namespace FvaRecheck

/-- What a re-check does to the world; tests count + script it. -/
structure Effects where
  hash : System.FilePath → IO (Except String String)
  copy : System.FilePath → System.FilePath → IO (Except String Unit)
  cacheRead : System.FilePath → IO (Option ByteArray)
  cacheWrite : System.FilePath → ByteArray → IO Unit
  launch : Invocation → IO (Except String Observation)

/-- Copy `src` to `dst` in chunks (an export can hold gigabytes). -/
def copyFile (src dst : System.FilePath) : IO (Except String Unit) := do
  try
    let hi ← IO.FS.Handle.mk src .read
    IO.FS.withFile dst .write fun ho => do
      repeat
        let chunk ← hi.read 1048576
        if chunk.isEmpty then break
        ho.write chunk
      ho.flush
    return .ok ()
  catch e => return .error (toString e)

/-- The real effects. -/
def Effects.real (t : Tools) : Effects where
  hash := hashWith t.hash.path
  copy := copyFile
  cacheRead p := do
    try return some (← IO.FS.readBinFile p) catch _ => return none
  cacheWrite p b := do
    try Cache.writeAtomic p b catch _ => pure ()
  launch := FvaRecheck.launch t

/-- The runner's version in every identity: the Lean toolchain that compiled it (its sources:
`sourceKey`). -/
def runnerVersion : String := s!"fvaRecheck/{Lean.versionString}"

/-- `k`'s identity fields for a run kind's limits. -/
def prepare (mode : Mode) (t : Tools) (k : Kernel) (l : Limits) : Prepared :=
  let (ep, cp) := paths k.id none
 { runnerVersion, sourceKey, kernel := k.id, lineage := k.lineage, exe := k.exe.symbolic,
   pins := k.pins.map fun (loc, d) => (loc.symbolic, d), argv := k.argv.map (render ep cp),
   configBytes := k.config.map fun c => (render ep cp c).toUTF8, env := k.env, limits := l,
   capture := k.capture, mode, launcher := t.launcher, rules := k.rules }

/-- Run `acts` on at most `jobs` dedicated threads, each pulling the next index; results in
order. -/
def parallel {α : Type} [Inhabited α] (jobs : Nat) (acts : Array (IO α)) : IO (Array α) := do
  let next ← IO.mkRef 0
  let worker : IO (List (Nat × α)) := do
    let mut done := []
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      match acts[i]? with
      | some act => done := (i, ← act) :: done
      | none => break
    return done
  let tasks ← (List.range (min jobs acts.size)).mapM fun _ => IO.asTask worker .dedicated
  let mut out := Array.replicate acts.size default
  for t in tasks do
    for (i, a) in ← IO.ofExcept (← IO.wait t) do
      out := out.set! i a
  return out

/-- `acts` in consecutive groups of `jobs` (at least 1), each group side by side and awaited before
the next: the kernels that run together are then a function of the selection alone, so a memory
envelope measured once holds (fva's sequential groups of three, Decisions D28 + U35's 14.2 GB batch
on CppEH's export); a pool groups by timing (P3b: CppEH paranoid ran leanchecker-paranoid +
con-leche + con-ron, a group the fixed batches never form). -/
def batched {α : Type} [Inhabited α] (jobs : Nat) (acts : Array (IO α)) : IO (Array α) := do
  let n := max jobs 1
  let mut out := #[]
  for b in [0:(acts.size + n - 1) / n] do
    out := out ++ (← parallel n (acts.extract (b * n) (b * n + n)))
  return out

/-- Pins: every pinned file of `ks` hashed once (by host path); per kernel its (symbolic path,
expected, observed) rows + the causes (mismatch, missing file, failed hash). -/
def checkPins (fx : Effects) (sysroot : System.FilePath) (ks : List Kernel) :
    IO (List Cause × List (String × List (String × String × String))) := do
  let mut memo : List (String × Except String String) := []
  let mut causes : Array Cause := #[]
  let mut rows := []
  for k in ks do
    let mut obs := []
    for (loc, want) in k.pins do
      let p := (loc.host sysroot).toString
      let got ← match memo.lookup p with
        | some g => pure g
        | none => fx.hash p
      if (memo.lookup p).isNone then memo := (p, got) :: memo
      match got with
      | .ok d =>
        obs := obs ++ [(loc.symbolic, want, d)]
        if d != want then
          causes := causes.push { kind := .pin, kernel := k.id, path := p,
                                  msg := s!"sha256 {d}, pinned {want}" }
      | .error e =>
        obs := obs ++ [(loc.symbolic, want, "-")]
        causes := causes.push { kind := .pin, kernel := k.id, path := p, msg := e }
    rows := rows ++ [(k.id, obs)]
  return (causes.toList, rows)

private def staging (path msg : String) : Cause := { kind := .staging, path := some path, msg }

/-- Copy `src` into the stage + hash the copy: `.ok true` = it matches `sha`, `.ok false` = it
does not, `.error` = an IO failure (infrastructure). -/
def stageFile (fx : Effects) (src dst : System.FilePath) (sha : String) :
    IO (Except Cause Bool) := do
  match ← fx.copy src dst with
  | .error m => return .error (staging src.toString m)
  | .ok () =>
    match ← fx.hash dst with
    | .error m => return .error (staging src.toString m)
    | .ok d => return .ok (d == sha)

/-- Each canary file staged: present + matching ones with their staged copy; the names of
missing or altered ones; an IO failure on a present file → its cause. -/
def stageCanaries (fx : Effects) (stage : System.FilePath) (files : List CanaryFile) :
    IO (Except Cause (List (CanaryFile × System.FilePath) × List String)) := do
  let mut present := []
  let mut missing := []
  for (c, i) in files.zipIdx do
    let src : System.FilePath := c.path
    unless ← src.pathExists do
      missing := missing ++ [c.name]
      continue
    let dst := stage / s!"canary-{i}"
    match ← stageFile fx src dst c.sha256 with
    | .error cause => return .error cause
    | .ok true => present := present ++ [(c, dst)]
    | .ok false => missing := missing ++ [c.name]
  return .ok (present, missing)

/-- The run's private directory: `<work>/fvaRecheck`, replaced, mode 0700 (nothing else under the
caller's `work` is touched). -/
def freshBase (work : System.FilePath) : IO System.FilePath := do
  let base := work / "fvaRecheck"
  if ← base.pathExists then IO.FS.removeDirAll base
  IO.FS.createDirAll base
  IO.setAccessRights base { user := { read := true, write := true, execution := true } }
  IO.FS.createDirAll (base / "stage")
  return base

/-- An attempt from its invocation + launch result: the status by `classifyWhy` over the kernel's
rules, the lineage from the profile. -/
def toAttempt (inv : Invocation) (inputSha : String) (pins : List (String × String × String))
    (r : Except String Observation) : Attempt :=
  let a : Attempt :=
    { phase := inv.phase, kernel := inv.kernel.id, lineage := inv.kernel.lineage, origin := .cached,
      status := none, provenance := none, prepared := inv.prepared, identity := inv.identity,
      configSha := inv.configBytes.map Sha256.hexDigest, inputSha, pins }
  match r with
  | .error m => { a with origin := .failed m }
  | .ok o =>
    let (st, pv) := classifyWhy Regex.searchBytes inv.kernel.rules
      { «end» := o.end, out := o.out.stream, err := o.err.stream }
    { a with origin := .run o, status := st, provenance := some pv }

/-- The causes an attempt carries: a failed launch, a setup or protocol end. -/
def Attempt.cause (a : Attempt) : Option Cause := match a.origin with
  | .failed m => some { kind := .launch, kernel := a.kernel, phase := a.phase, msg := m }
  | .run o => match o.end with
    | .setup m => some { kind := .setup, kernel := a.kernel, phase := a.phase, msg := m }
    | .protocol m => some { kind := .protocol, kernel := a.kernel, phase := a.phase, msg := m }
    | _ => none
  | .cached => none

/-- The invocations' context shared by `recheck` + `matrix`. -/
structure Plan where
  req : Request
  tools : Tools
  base : System.FilePath
  kernels : List Kernel
  pins : List (String × List (String × String × String))
  /-- Per kernel id: its rendered config file + bytes. -/
  configs : List (String × System.FilePath × ByteArray)

/-- Pins, then the run directory + configs (`error`: the causes). -/
def Plan.make (req : Request) (tools : Tools) (fx : Effects) : IO (Except (List Cause) Plan) := do
  let kernels := req.selected.filterMap fun id => req.profile.kernels.find? (·.id == id)
  let (causes, pins) ← checkPins fx req.sysroot kernels
  unless causes.isEmpty do return .error causes
  try
    let base ← freshBase req.work
    let mut configs := []
    for k in kernels do
      if let some tmpl := k.config then
        let (ep, cp) := paths k.id (some req.mode)
        let bytes := (render ep cp tmpl).toUTF8
        let p := base / "stage" / s!"{k.id}.config"
        IO.FS.writeBinFile p bytes
        configs := configs ++ [(k.id, p, bytes)]
    return .ok { req, tools, base, kernels, pins, configs }
  catch e => return .error [staging req.work (toString e)]

/-- The invocation of `k` on `input`, attempt number `n`. -/
def Plan.invocation (p : Plan) (phase : Phase) (k : Kernel) (input : System.FilePath) (n : Nat) :
    Invocation :=
  let l := match phase with
    | .proof => k.proof
    | .canary _ => k.canary
  let prep := prepare p.req.mode p.tools k l
  let (ep, cp) := paths k.id (some p.req.mode)
  let cfg := p.configs.lookup k.id
 { phase, kernel := k, limits := l, prepared := prep, identity := prep.identity,
   sysroot := p.req.sysroot, mode := p.req.mode, input, config := cfg.map (·.1),
   configBytes := cfg.map (·.2), argv := k.argv.map (render ep cp),
   dir := p.base / "runs" / toString n }

/-- Every (canary, kernel) pair, canary-major, kernels in selection order: cache reads first,
then the misses launched (`canaryJobs` side by side), completed statuses written back. -/
def Plan.canaryAttempts (p : Plan) (fx : Effects) (present : List (CanaryFile × System.FilePath))
    (cache : Option System.FilePath) (offset : Nat) : IO (Array Attempt) := do
  let pairs := present.flatMap fun (c, dst) => p.kernels.map fun k => (c, dst, k)
  let mut slots : Array Attempt := #[]
  let mut toRun : Array (Nat × Invocation × CanaryFile) := #[]
  for ((c, dst, k), j) in pairs.zipIdx do
    let inv := p.invocation (.canary c.name) k dst (offset + j)
    let pins := (p.pins.lookup k.id).getD []
    let key := cacheKey inv.identity c.sha256
    let hit ← match cache with
      | some d => do pure ((← fx.cacheRead (Cache.path d key)).bind (Cache.decode key))
      | none => pure none
    match hit with
    | some s =>
      slots := slots.push
        { toAttempt inv c.sha256 pins (.error "") with origin := .cached, status := some s }
    | none =>
      slots := slots.push default
      toRun := toRun.push (j, inv, c)
  let ran ← parallel p.req.profile.canaryJobs (toRun.map fun (j, inv, c) => do
    let pins := (p.pins.lookup inv.kernel.id).getD []
    return (j, c, toAttempt inv c.sha256 pins (← fx.launch inv)))
  for (j, c, a) in ran do
    slots := slots.set! j a
    if let (some d, some s, .run _) := (cache, a.status, a.origin) then
      if Cache.cacheable s then
        let key := cacheKey a.identity c.sha256
        fx.cacheWrite (Cache.path d key) (Cache.encode key s)
  return slots

/-- Re-check the export (contract Interface). -/
def recheck (req : Request) (tools : Tools) (fx : Effects) : IO Outcome := do
  let problems := validate req
  unless problems.isEmpty do return .invalid problems
  let p ← match ← Plan.make req tools fx with
    | .error causes => return .infra causes [] []
    | .ok p => pure p
  let stage := p.base / "stage"
  let exportCopy ← match req.exportFile with
    | none => pure none
    | some e =>
      match ← stageFile fx e.path (stage / "export") e.sha256 with
      | .error cause => return .infra [cause] [] []
      | .ok false => return .infra [staging e.path "the staged copy is off its sha256"] [] []
      | .ok true => pure (some (stage / "export", e.sha256))
  let (present, missing) ← match req.canaries with
    | none => pure ([], [])
    | some c => match ← stageCanaries fx stage c.files with
      | .error cause => return .infra [cause] [] []
      | .ok r => pure r
  let proof ← match exportCopy with
    | none => pure #[]
    | some (copy, sha) =>
      batched req.profile.proofJobs <| (p.kernels.zipIdx.map fun (k, n) => do
        let inv := p.invocation .proof k copy n
        return toAttempt inv sha ((p.pins.lookup k.id).getD []) (← fx.launch inv)).toArray
  let cache := (req.canaries.bind (·.cache)).map (↑·)
  let canary ← p.canaryAttempts fx present cache p.kernels.length
  let attempts := proof.toList ++ canary.toList
  let causes := attempts.filterMap (·.cause)
  unless causes.isEmpty do return .infra causes attempts missing
  let runs : List Run := proof.toList.filterMap fun a =>
    a.status.map fun s => { kernel := a.kernel, lineage := a.lineage, status := s }
  let pass := req.exportFile.isSome && Policy.eval req.policy req.selected runs
  let covered := req.canaries.map fun c =>
    FvaRecheck.covered req.selected (c.files.map (·.name)) c.known <|
      canary.toList.filterMap fun a =>
      match a.phase, a.status with
      | .canary n, some s => some { kernel := a.kernel, canary := n, status := s }
      | _, _ => none
  return .checked attempts pass covered missing

/-- Every selected kernel × every specimen (bad + good; no export, no policy): rows with a
status, `missing` (the file missing or off its sha256) or an infrastructure end. -/
def matrix (req : Request) (specimens : List Specimen) (tools : Tools) (fx : Effects) :
    IO MatrixOutcome := do
  let files := specimens.map fun s => (
    { name := s.name, sha256 := s.sha256, path := s.path } : CanaryFile)
  let cache := req.canaries.bind (·.cache)
  let req := { req with
    exportFile := none, policy := { required := [], independentOf := none, declines := .allow },
    canaries := some { files, known := [], cache } }
  let problems := validate req
  unless problems.isEmpty do return .invalid problems
  let p ← match ← Plan.make req tools fx with
    | .error causes => return .infra causes
    | .ok p => pure p
  let (present, missing) ← match ← stageCanaries fx (p.base / "stage") files with
    | .error cause => return .infra [cause]
    | .ok r => pure r
  let attempts ← p.canaryAttempts fx present (cache.map (↑·)) 0
  return .rows <| specimens.flatMap fun s => p.kernels.map fun k =>
    let row : Row := { kernel := k.id, canary := s.name, kind := s.kind, cell := .missing }
    if missing.contains s.name then row
    else
      match attempts.find? (fun a => a.kernel == k.id && a.phase == .canary s.name) with
      | some a => match a.cause, a.status with
        | some c, _ => { row with cell := .failed c, attempt := a }
        | none, some st => { row with cell := .status st, attempt := a }
        | none, none => row
      | none => row

end FvaRecheck
