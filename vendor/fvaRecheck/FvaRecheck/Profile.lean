import FvaRecheck.Spec.Rules
import FvaRecheck.Regex

/-! A re-check request + its validation (contract `docs/contracts/U38-recheck.md` C5 + v2.1): the
caller's profile (kernels as data), selection, policy, export + canaries. `validate` lists every
problem before any file is read or process started; any problem → `Outcome.invalid`. -/

namespace FvaRecheck

/-- A file the profile names: below the caller's sysroot, or an absolute host path. -/
inductive Loc where
  | sysroot (rel : String)
  | absolute (path : String)
deriving Repr, DecidableEq, Inhabited

/-- Where `l` is on the host. -/
def Loc.host (sysroot : System.FilePath) : Loc → System.FilePath
  | .sysroot rel => sysroot / rel
  | .absolute p => p

/-- `l` as an identity names it: `<sysroot>/…` or its absolute path. -/
def Loc.symbolic : Loc → String
  | .sysroot rel => "<sysroot>/" ++ rel
  | .absolute p => p

/-- A piece of an argument or of the config template: rendered paths hold ASCII letters, digits,
`.`, `_`, `-` and `/` alone (C5 v2.1), so no template needs escaping. -/
inductive Piece where
  | lit (s : String)
  | exportPath
  | configPath
deriving Repr, DecidableEq, Inhabited

/-- The stack limit: the host's default, or unlimited (nanoda: deep recursion on its main
thread). -/
inductive Stack where
  | default
  | unlimited
deriving Repr, DecidableEq, Inhabited

/-- One run kind's limits. `graceMs = none`: SIGKILL at the deadline. `outputBytes` = the output
file's size cap; `keepBytes` = what is read + kept of each stream. -/
structure Limits where
  deadlineMs : Nat
  graceMs : Option Nat
  asBytes : Nat
  stack : Stack
  outputBytes : Nat
  keepBytes : Nat
  tmpBytes : Nat
deriving Repr, DecidableEq, Inhabited

/-- Where the kernel's stdout + stderr go: two files, or one. -/
inductive Capture where
  | split
  | merged
deriving Repr, DecidableEq, Inhabited

/-- A kernel as the profile describes it. -/
structure Kernel where
  id : String
  lineage : String
  exe : Loc
  /-- The executable + the libraries it loads from the sysroot, with their sha256. -/
  pins : List (Loc × String)
  argv : List (List Piece)
  config : Option (List Piece)
  env : List (String × String)
  capture : Capture
  proof : Limits
  canary : Limits
  rules : List Rule
deriving Repr, Inhabited

/-- A tool's kernels + how many attempts run side by side. -/
structure Profile where
  kernels : List Kernel
  proofJobs : Nat
  canaryJobs : Nat
deriving Repr, Inhabited

/-- How a kernel runs: `full` = bwrap with every namespace + `--disable-userns`; `nested` = inside
another sandbox (no user namespace of its own); `noNet` = the network shared; `off` = no sandbox
(user ruling: `--no-sandbox`; pins, caps, deadline + a cleared environment kept). -/
inductive Mode where
  | full
  | nested
  | noNet
  | off
deriving Repr, DecidableEq, Inhabited

/-- A file the caller hands over, with the sha256 it must have. -/
structure Given where
  path : String
  sha256 : String
deriving Repr, DecidableEq, Inhabited

/-- One canary file. -/
structure CanaryFile where
  name : String
  sha256 : String
  path : String
deriving Repr, DecidableEq, Inhabited

/-- The known-false exports to run: their files, the documented accepts, the status cache. -/
structure Canaries where
  files : List CanaryFile
  known : List (String × String)
  cache : Option String
deriving Repr, Inhabited

/-- A re-check request (contract Interface). `exportFile = none`: canary attempts alone (the
caller's exporter failed). `work` = the caller's private directory. -/
structure Request where
  sysroot : String
  profile : Profile
  selected : List String
  exportFile : Option Given
  policy : Policy
  canaries : Option Canaries
  mode : Mode
  work : String
deriving Repr, Inhabited

/-- A validation problem: its group (`profile`, `kernel`, `selection`, `policy`, `export`,
`canaries`), what is wrong, and where. -/
structure Problem where
  scope : String
  code : String
  subject : String
deriving Repr, DecidableEq, Inhabited

/-- `timeout`'s range: its alarm fallback takes whole seconds below 2^32. -/
def maxMs : Nat := 4294967295 * 1000

/-- rlimits + tmpfs sizes: a signed 64-bit count. -/
def maxBytes : Nat := 2 ^ 63 - 1

/-- A kernel id usable as a file-name component. -/
def safeId (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." &&
    s.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

/-- 64 lowercase hex digits. -/
def isSha256 (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

private def hasNul (s : String) : Bool := s.contains (Char.ofNat 0)

private def kp (code subject : String) : Problem := { scope := "kernel", code, subject }

private def limitProblems (id kind : String) (l : Limits) : List Problem :=
  let at_ (f : String) := s!"{id}:{kind}.{f}"
  let sized : List (String × Nat × Nat) :=
    [("deadlineMs", l.deadlineMs, maxMs), ("asBytes", l.asBytes, maxBytes),
      ("outputBytes", l.outputBytes, maxBytes), ("keepBytes", l.keepBytes, maxBytes),
      ("tmpBytes", l.tmpBytes, maxBytes)]
  sized.flatMap (fun (f, v, m) =>
      if v == 0 then [kp "limit-zero" (at_ f)]
      else if m < v then [kp "limit-past-host" (at_ f)] else []) ++
    (match l.graceMs with
      | some 0 => [kp "grace-zero" (at_ "graceMs")]
      | some g => if maxMs < g then [kp "limit-past-host" (at_ "graceMs")] else []
      | none => []) ++
    if l.outputBytes < l.keepBytes then [kp "keep-exceeds-output" s!"{id}:{kind}"] else []

/-- The stream + selection a test reads, for the tests that select. -/
private def Test.selection : Test → Option (Which × Select)
  | .eq s sel _ | .prefixAny s sel _ | .digitsBetween s sel _ _ => some (s, sel)
  | _ => none

private def Which.name : Which → String
  | .out => "out"
  | .err => "err"

/-- One rule's problems, each code once. -/
private def ruleProblems (subject : String) (r : Rule) : List Problem :=
  let compiles (p : String) := (Regex.compile p).toBool
  let detail : Option Detail := match r.yields with
    | .decline d => some d
    | _ => none
  let source : Source := (detail.map (·.source)).getD .none
  let sels : List (Which × Select) := r.tests.filterMap (·.selection) ++
    match source with
    | .select s sel => [(s, sel)]
    | _ => []
  let pats : List String := r.tests.filterMap (fun | .regex _ p => some p | _ => none) ++
    match source with
    | .capture _ p => [p]
    | _ => []
  let emptyPrefix := sels.any (fun | (_, .lastWith [] _) => true | _ => false) ||
    r.tests.any fun
      | .prefixAny _ _ lits => lits.contains []
      | .digitsBetween _ _ [] _ => true
      | _ => false
  let flags : List (Bool × String) :=
    [(pats.any (!compiles ·), "regex-invalid"),
      (match source with
        | .capture s p => !r.tests.contains (.regex s p)
        | _ => false, "capture-without-test"),
      (match detail.bind (·.cap) with
        | some n => n < 3
        | none => false, "cap-too-small"),
      (emptyPrefix, "empty-prefix"),
      (sels.any (fun | (_, .lastWith _ (some [])) => true | _ => false), "empty-marker"),
      (detail.bind (·.cutLast) == some "", "empty-cut")]
  flags.filterMap (fun (b, code) => if b then some (kp code subject) else none) ++
    if detail.isNone then [] else
      [Which.out, Which.err].filterMap fun s =>
        if sels.any (fun | (w, .lastWith _ _) => w == s | _ => false) &&
            !r.tests.contains (.complete s) then
          some (kp "decline-last-without-complete" s!"{subject}:{s.name}")
        else none

private def kernelProblems (k : Kernel) (dup : Bool) : List Problem := Id.run do
  let id := k.id
  let mut ps : Array Problem := #[]
  unless safeId id do ps := ps.push (kp "kernel-id" id)
  if dup then ps := ps.push (kp "kernel-id-duplicate" id)
  if k.lineage.isEmpty then ps := ps.push (kp "lineage-empty" id)
  unless (k.pins.filter (·.1 == k.exe)).length == 1 do
    ps := ps.push (kp "exe-not-pinned-exactly-once" id)
  for ((_, d), i) in k.pins.zipIdx do
    unless isSha256 d do ps := ps.push (kp "sha256" s!"{id}:pins[{i}]")
  ps := ps ++ (limitProblems id "proof" k.proof).toArray ++
    (limitProblems id "canary" k.canary).toArray
  let mut keys : List String := []
  let mut dups : List String := []
  for ((key, v), i) in k.env.zipIdx do
    if key.isEmpty || key.contains '=' || hasNul key then
      ps := ps.push (kp "env-key" s!"{id}:env[{i}]")
    else
      if keys.contains key && !dups.contains key then
        ps := ps.push (kp "env-key-duplicate" s!"{id}:{key}")
        dups := key :: dups
      if hasNul v then ps := ps.push (kp "nul" s!"{id}:env[{i}]")
      keys := key :: keys
  let litNul (ps : List Piece) := ps.any fun
    | .lit s => hasNul s
    | _ => false
  for (a, i) in k.argv.zipIdx do
    if litNul a then ps := ps.push (kp "nul" s!"{id}:argv[{i}]")
  if (k.config.map litNul).getD false then ps := ps.push (kp "nul" s!"{id}:config")
  let argvConfig := k.argv.any (·.contains .configPath)
  let argvExport := k.argv.any (·.contains .exportPath)
  let tmplExport := (k.config.map (·.contains .exportPath)).getD false
  if argvConfig && k.config.isNone then ps := ps.push (kp "config-reference-without-template" id)
  if !argvConfig && k.config.isSome then ps := ps.push (kp "template-without-config-reference" id)
  unless argvExport || (argvConfig && tmplExport) do
    ps := ps.push (kp "export-reference-missing" id)
  for (r, i) in k.rules.zipIdx do
    ps := ps ++ (ruleProblems s!"{id}:rules[{i}]" r).toArray
  return ps.toList

/-- Every problem of `r` in order: profile, kernels in profile order, selection, policy, export,
canaries. -/
def validate (r : Request) : List Problem := Id.run do
  let p := r.profile
  let mut ps : Array Problem := #[]
  if p.proofJobs == 0 then ps := ps.push { scope := "profile", code := "jobs-zero",
                                           subject := "proofJobs" }
  if p.canaryJobs == 0 then
    ps := ps.push { scope := "profile", code := "jobs-zero", subject := "canaryJobs" }
  let mut ids : List String := []
  for k in p.kernels do
    ps := ps ++ (kernelProblems k (ids.contains k.id)).toArray
    ids := k.id :: ids
  let sp (code subject : String) : Problem := { scope := "selection", code, subject }
  if r.selected.isEmpty then ps := ps.push (sp "selection-empty" "selected")
  let mut seen : List String := []
  let mut repeated : List String := []
  for k in r.selected do
    if seen.contains k then
      unless repeated.contains k do
        ps := ps.push (sp "selection-repeated" k)
        repeated := k :: repeated
    else if !ids.contains k then ps := ps.push (sp "selection-unknown" k)
    seen := k :: seen
  for k in r.policy.required.eraseDups do
    unless r.selected.contains k do
      ps := ps.push { scope := "policy", code := "required-unselected", subject := k }
  if let some l := r.policy.independentOf then
    let ls := r.selected.filterMap fun k => (p.kernels.find? (·.id == k)).map (·.lineage)
    if !ls.isEmpty && ls.all (· == l) then
      ps := ps.push { scope := "policy", code := "independence-unsatisfiable", subject := l }
  if let some e := r.exportFile then
    unless isSha256 e.sha256 do ps := ps.push { scope := "export", code := "sha256",
                                                subject := "export" }
  if let some c := r.canaries then
    let mut names : List String := []
    let mut dupNames : List String := []
    for f in c.files do
      unless isSha256 f.sha256 do
        ps := ps.push { scope := "canaries", code := "sha256", subject := f.name }
      if names.contains f.name && !dupNames.contains f.name then
        ps := ps.push { scope := "canaries", code := "canary-name-duplicate", subject := f.name }
        dupNames := f.name :: dupNames
      names := f.name :: names
  return ps.toList

end FvaRecheck
