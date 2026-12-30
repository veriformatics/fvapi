import FvaRecheck
import Fvapi.Json
import Fvapi.Verify.Profile

/-! D131: fvapi's kernel phase through fva's shared re-check package (`vendor/fvaRecheck`, the
release the profile's `recheck` pins). A schema-2 profile kernel → the package's kernel data
(U38 contract C13's fvapi table), one package re-check per kernel (its pins hashed right before its
launch), the package's classification → fvapi's status + cause, and the package's proven policy
evaluator over the runs. Kept out of `Fvapi.Verify.Profile`'s import closure (fva's self-audit
surface). -/

namespace Fvapi.Verify.Recheck

open Fvapi.Json
open FvaRecheck (Piece)

/-- The kill grace after a kernel's deadline: `runProcess`'s `timeout -k 2`. -/
def graceMs : Nat := 2000

def lineageName : Lineage → String
  | .lean => "lean"
  | .nanoda => "nanoda"
  | .con => "con"

def modeOf : RecheckMode → FvaRecheck.Mode
  | .full => .full
  | .off => .off

/-- `s` split at `{export}` + `{config}` into the package's path pieces, each literal run mapped
by `f` (empty runs dropped by `f`). -/
def splitWith (f : String → List Piece) (s : String) : List Piece :=
  let onConfig (t : String) : List Piece :=
    ((t.splitOn "{config}").map f).intersperse [.configPath] |>.flatten
  ((s.splitOn "{export}").map onConfig).intersperse [.exportPath] |>.flatten

private def lit (s : String) : List Piece := if s.isEmpty then [] else [.lit s]

/-- Bytes the printer emitted (UTF-8 by construction) as a literal piece. -/
private def litBytes (b : ByteArray) : List Piece := lit (String.fromUTF8! b)

/-- An argument: `{axioms}` alone = one argument per axiom; inside text = comma-joined, in each
literal run after the path split (2b5a9525's order: `{export}`, `{config}`, then `{axioms}`, so
axiom text never becomes a path). -/
def argPieces (axioms : List String) (args : List String) : List (List Piece) :=
  args.flatMap fun a =>
    if a == "{axioms}" then axioms.map fun x => [.lit x]
    else [splitWith (fun t => lit (t.replace "{axioms}" (",".intercalate axioms))) a]

mutual
/-- `print` of the template with `{axioms}` rendered and `{export}`/`{config}` left as path
pieces in string values (keys untouched); escaping is per scalar, so literal runs escape alone. -/
def templatePieces (axioms : List String) : Value → List Piece
  | .str "{axioms}" => litBytes (print (.arr (axioms.map .str)))
  | .str s => [.lit "\""] ++ splitWith (fun t =>
      litBytes ((t.replace "{axioms}" (",".intercalate axioms)).foldl pushChar .empty)) s ++
      [.lit "\""]
  | .arr xs => [.lit "["] ++ templateList axioms xs ++ [.lit "]"]
  | .obj ms => [.lit "{"] ++ templateMembers axioms ms ++ [.lit "}"]
  | v => litBytes (print v)
def templateList (axioms : List String) : List Value → List Piece
  | [] => []
  | [v] => templatePieces axioms v
  | v :: vs => templatePieces axioms v ++ [.lit ","] ++ templateList axioms vs
def templateMembers (axioms : List String) : List (String × Value) → List Piece
  | [] => []
  | [(k, v)] => litBytes ((pushStr .empty k).push 0x3A) ++ templatePieces axioms v
  | (k, v) :: ms =>
    litBytes ((pushStr .empty k).push 0x3A) ++ templatePieces axioms v ++ [.lit ","] ++
      templateMembers axioms ms
end

/-- U38 C13's fvapi table: per status-map entry, in order. `fallback` = the rules that read a
decline-mapped exit without its feature (fvapi's `unnamed_unsupported`). The decline rule needs the
whole stderr kept (`caps.keep_bytes`): a cut stream falls to the fallback (fail-closed) unless a
crash rule matched its kept prefix first. A crash rule reads either stream (U2 L3: leanchecker tells
its reason on stdout). -/
def rulesOf (k : KernelSpec) : List FvaRecheck.Rule × List Nat := Id.run do
  let mut rules : Array FvaRecheck.Rule := #[]
  let mut fallback : List Nat := []
  for (code, m) in k.statusMap do
    let crash : List FvaRecheck.Rule := k.crashPatterns.flatMap fun c =>
      [FvaRecheck.Which.err, .out].map fun stream =>
        { exits := [code], tests := [.regex stream c], yields := .crash }
    match m with
    | .accept => rules := rules.push { exits := [code], tests := [], yields := .accept }
    | .reject =>
      rules := rules ++ crash.toArray |>.push { exits := [code], tests := [], yields := .reject }
    | .decline =>
      rules := rules ++ crash.toArray
      if let some d := k.declinePattern then
        rules := rules.push { exits := [code], tests := [.complete .err, .regex .err d],
                              yields := .decline { source := .capture .err d } }
      fallback := rules.size :: fallback
      rules := rules.push { exits := [code], tests := [], yields := .crash }
  return (rules.toList, fallback)

/-- The feature that a decline names: on the first line of stderr alone (U2 L4). A kernel prints the
names of an export as they are, + a name may hold a line feed: any later line can be the export's.
-/
def declined (spec : KernelSpec) (stderr : ByteArray) : Option String := do
  let text ← String.fromUTF8? stderr
  FvaRecheck.Regex.search (← spec.declinePattern) ((text.splitOn "\n").headD "")

def toStatus : KernelStatus → FvaRecheck.Status
  | .accept => .accept
  | .reject => .reject
  | .decline d => .decline d
  | .crash => .crash
  | .timeout => .timeout

/-- fvapi's status + cause for a run that the package classified: `unnamed_unsupported` where a
decline has no feature on the first line of stderr, or a blank one. -/
def judged (spec : KernelSpec) (fallback : List Nat) (stderr : ByteArray) :
    FvaRecheck.Status → FvaRecheck.Provenance → KernelStatus × Option String
  | .accept, _ => (.accept, none)
  | .reject, _ => (.reject, none)
  | .timeout, _ => (.timeout, none)
  | .crash, .rule i => (.crash, if fallback.contains i then some "unnamed_unsupported" else none)
  | .crash, _ => (.crash, none)
  | .decline _, _ => match declined spec stderr with
    | some feature =>
      (.decline feature, if feature.trimAscii.isEmpty then some "unnamed_unsupported" else none)
    | none => (.crash, some "unnamed_unsupported")

/-- The package's classification of one ended run, as fvapi reads it: the deadline flag first, a
missing exit code = crash. -/
def statusOf (spec : KernelSpec) (rc : Option Nat) (timedOut : Bool) (out err : FvaRecheck.Stream) :
    KernelStatus × Option String :=
  if timedOut then (.timeout, none) else
  match rc with
  | none => (.crash, none)
  | some n =>
    let (rules, fallback) := rulesOf spec
    match FvaRecheck.classifyWhy FvaRecheck.Regex.searchBytes rules
        { «end» := .exited n, out, err } with
    | (some s, pv) => judged spec fallback ⟨err.bytes.toArray⟩ s pv
    | (none, _) => (.crash, none)

/-- A profile path as the package locates it: `{lean_prefix}/…` = below the sysroot. -/
def loc (path : String) : FvaRecheck.Loc :=
  if path.startsWith "{lean_prefix}/" then .sysroot ("{lean_prefix}/".length |> path.drop).toString
  else .absolute path

/-- The package's data for profile kernel `k`. -/
def kernelOf (p : Profile) (axioms : List String) (k : KernelSpec) : FvaRecheck.Kernel :=
  let limits : FvaRecheck.Limits :=
    { deadlineMs := k.timeoutMs, graceMs := some graceMs, asBytes := p.memoryBytes,
      stack := if k.unlimitedStack then .unlimited else .default, outputBytes := p.outputBytes,
      keepBytes := p.keepBytes, tmpBytes := p.tmpBytes }
  { id := k.id.name, lineage := lineageName k.id.lineage, exe := loc k.pinned.executable,
    pins := (k.pinned :: k.libraries).map fun l => (loc l.executable, l.sha256),
    argv := argPieces axioms k.args, config := k.configTemplate.map (templatePieces axioms),
    env := k.env, capture := .split, proof := limits, canary := limits, rules := (rulesOf k).1 }

/-- One attempt on a claim as fvapi reads it: what was seen, the status, a cause of its own; none
where the run left no status (it did not start). -/
def readAttempt (spec : KernelSpec) (attempt : FvaRecheck.Attempt) :
    Option (FvaRecheck.Observation × KernelStatus × Option String) :=
  match attempt.origin, attempt.status, attempt.provenance with
  | .run seen, some status, some why =>
    some (seen, judged spec (rulesOf spec).2 seen.err.bytes status why)
  | _, _, _ => none

/-- One kernel alone: no policy of its own (fvapi judges the runs together), no canaries. -/
def request (p : Profile) (axioms : List String) (sysroot work : System.FilePath)
    (export? : Option FvaRecheck.Given) (ks : List KernelSpec) : FvaRecheck.Request :=
  { sysroot := sysroot.toString
    profile := { kernels := ks.map (kernelOf p axioms), proofJobs := 1, canaryJobs := 1 }
    selected := ks.map (·.id.name), exportFile := export?
    policy := { required := [], independentOf := none, declines := .allow }, canaries := none
    mode := modeOf p.recheck.mode, work := work.toString }

/-- The profile against the linked package: its source key, and every kernel's package data
valid. -/
def pinProblems (p : Profile) (axioms : List String) : List Problem :=
  let key := p.recheck.sourceKey
  let zero := String.ofList (List.replicate 64 '0')
  (if key == FvaRecheck.sourceKey then [] else
    [⟨"recheck.source_key", s!"{key} != the linked package's {FvaRecheck.sourceKey}"⟩]) ++
  (FvaRecheck.validate (request p axioms "/" "/" (some ⟨"export", zero⟩) p.kernels)).map
    fun x => ⟨s!"kernels ({x.scope} {x.subject})", x.code⟩

/-- `k` through the package on the staged export (its pins checked first, before any launch). -/
def run (p : Profile) (axioms : List String) (sysroot work exportPath : System.FilePath)
    (exportSha : String) (tools : FvaRecheck.Tools) (k : KernelSpec) : IO FvaRecheck.Outcome :=
  FvaRecheck.recheck (request p axioms sysroot work (some ⟨exportPath.toString, exportSha⟩) [k])
    tools (FvaRecheck.Effects.real tools)

/-- The package's evaluator (`Policy.eval` ↔ `Pass`, proven) under its fvapi preset, over runs in
the profile's kernel order. -/
def policyPass (p : Profile) (rs : List KernelResult) : Bool :=
  FvaRecheck.Policy.eval .fvapi (p.kernels.map (·.id.name)) (rs.map fun r =>
    { kernel := r.kernel.name, lineage := lineageName r.kernel.lineage
      status := toStatus r.status })

end Fvapi.Verify.Recheck
