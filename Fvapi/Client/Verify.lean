import Fvapi.Client.Helper
import Fvapi.Client.Objects
import Fvapi.Verify.Replay.Decision

/-! The re-check (contract U9 D2–D9): one statement of the caller's against one bundle. -/
namespace Fvapi.Client

open Fvapi.Bundle (Bundle Bytes Manifest)
open Fvapi.Json (Value)
open Fvapi.Verify

def textAt (value : Value) (name : String) : String :=
  ((value.get? name).bind Value.asStr?).getD ""

/-- The certificate that a checker's answer rests on, by its SHA-256 (U10 G3). -/
def certificateOf (answer : Value) : Option String :=
  (((answer.get? "verification").bind (·.get? "certificate")).bind (·.get? "export_sha256")).bind
    Value.asStr?

def targetsOf (entry : Value) : List Value := ((entry.get? "targets").bind Value.asArr?).getD []

/-- The first target of the entry with this digest + its place (D2). -/
def target? (manifest : Manifest) (digest : String) : Option (Value × Nat) :=
  (targetsOf manifest.entry).zipIdx.find? fun (target, _) =>
    textAt target "statement_digest" == digest

/-- What the bundle says of itself (F1). -/
def saidOf (bundle : Bundle) (sha256 : String) (target : Option Value) (axioms : List String) :
    Said where
  bundle := sha256
  id := (bundle.manifest.entry.get? "id").getD .null
  revision := (bundle.manifest.entry.get? "revision").getD .null
  target
  axioms

/-- How a kernel's run ended, by the profile's rules for it (U2 P3): its status, a cause for a
decline without a name. None where the kernel did not start (D7): the launcher says so, by `env`'s
status 126 | 127 that no rule of the profile knows, or by no status at all. -/
def ending (spec : KernelSpec) (seen : FvaRecheck.Observation) :
    Option (KernelStatus × Option String) :=
  match seen.end with
  | .timedOut => some (.timeout, none)
  | .exited code =>
    if (code = 126 ∨ code = 127) ∧ (spec.statusMap.lookup code).isNone = true then none
    else some (Recheck.statusOf spec (some code) false seen.out.stream seen.err.stream)
  | .setup _ | .protocol _ => none

/-- A kernel's run as P3 reads it, out of what was seen alone. -/
def reading (profile : Profile) (attempt : FvaRecheck.Attempt) : Option (Kernel × Option String) :=
  match attempt.origin, profile.kernels.find? (·.id.name = attempt.kernel) with
  | .run seen, some spec => (ending spec seen).map fun (status, cause) => (⟨spec.id, status⟩, cause)
  | _, _ => none

/-- P3's cause for what kept the package from a verdict. A sandbox that stands but cannot start the
kernel in it says so (`execvp`). -/
def infraCause (cause : FvaRecheck.Cause) : String :=
  match cause.kind with
  | .pin => "kernel_identity_mismatch"
  | .staging => "export_failed"
  | .setup =>
    if cause.msg.startsWith "bwrap: " && !cause.msg.startsWith "bwrap: execvp " then
      "sandbox_failed"
    else "kernel_missing"
  | .protocol | .launch => "kernel_missing"

/-- What the kernels' runs on the false theorem say against them (D6): each has to have one, which
ends in time + is no yes. -/
def canaryCauses (profile : Profile) (attempts : List FvaRecheck.Attempt) : List String :=
  let runs := attempts.filter (·.phase ≠ .proof)
  let read := (runs.filterMap (reading profile)).map (·.1)
  (if runs.all (fun one => (reading profile one).isSome) &&
      Replay.complete (profile.kernels.map (·.id)) read then [] else ["kernel_missing"]) ++
    (if read.any accepted then ["canary_accepted"] else []) ++
    (if read.any (·.status == .timeout) then ["kernel_timeout"] else [])

/-- What the kernels' phase says beside their runs on the export: causes, words for a person. -/
def phaseCauses (profile : Profile) : FvaRecheck.Outcome → List String × List String
  | .invalid problems =>
    (["profile_mismatch"], problems.map fun one => s!"{one.scope} {one.code} {one.subject}")
  | .infra causes _ _ =>
    ("kernel_missing" :: causes.map infraCause,
      causes.map fun one => s!"{one.kind.name}: {one.msg}")
  | .checked attempts .. =>
    let causes := canaryCauses profile attempts
    (causes, if causes.isEmpty then [] else ["a kernel did not refuse a false theorem"])

def attemptsOf : FvaRecheck.Outcome → List FvaRecheck.Attempt
  | .invalid _ => []
  | .infra _ attempts _ | .checked attempts _ _ _ => attempts

/-- The comparator has to refuse the false theorem (D6). -/
def canaryCause (ran : Ran) : Option String :=
  match Replay.comparatorCause ran.exit ran.late ran.stderr with
  | some "forbidden_axiom" => none
  | none => some "canary_accepted"
  | some _ => some "comparator_error"

/-- Did every kernel read the export that was asked about (D6)? -/
def kept (checks : Checks) (whole : String × Nat) : Bool :=
  match checks.kernels with
  | .checked .. => Decidable.decide (checks.copy = some whole)
  | _ => true

/-- D9: every cause that the checks give, + the kernels' runs. -/
def weigh (profile : Profile) (checks : Checks) (unchanged : Bool) :
    List String × List Kernel × List String :=
  let proofs := (attemptsOf checks.kernels).filter (·.phase = .proof)
  let runs := proofs.filterMap (reading profile)
  let lost := proofs.filter fun one => (reading profile one).isNone
  let kernels := runs.map (·.1)
  let (phase, words) := phaseCauses profile checks.kernels
  let compared := Replay.comparatorCause checks.comparator.exit checks.comparator.late
    checks.comparator.stderr
  let facts : Replay.Facts := {
    setupCauses := phase ++ (if lost.isEmpty then [] else ["kernel_missing"]) ++
      runs.filterMap (·.2) ++ (canaryCause checks.canary).toList
    exportsOk := unchanged
    comparatorCause := compared }
  let expected := profile.kernels.map (·.id)
  let (causes, verdict) := Replay.judge expected facts kernels
  -- The package's proved policy has to agree with P1's on the same runs (D131 R5).
  let agreed := (Replay.complete expected kernels && Verify.verdict kernels == .pass) ==
    Recheck.policyPass profile kernels
  let causes := if agreed then causes else (causes ++ ["profile_mismatch"]).eraseDups
  let causes := if causes.isEmpty && verdict != .pass then ["kernel_missing"] else causes
  (causes, kernels, lost.map (fun one => s!"{one.kernel} could not be started") ++ words ++
    (if compared.isSome then [checks.comparator.stderr] else []) ++
    (if (canaryCause checks.canary).isSome then [checks.canary.stderr] else []))

/-- D5: the export lies in the run's directory, X or the caller's own: its SHA-256 + size; or why
not. -/
def laid (hash : Bytes → String) (settings : Settings) (sha256 : String) (each : Bundle.Export) :
    Option String → Flow (Except String (String × Nat))
  | none => do
    match ← exported hash settings sha256 each with
    | .error why => return .error why
    | .ok sum =>
      if sum = some (each.sha256, each.bytes) then return .ok (each.sha256, each.bytes)
      else return .error "the pieces do not make the export"
  | some path => do
    match ← Flow.put (.borrow path) with
    | .ok whole => return .ok whole
    | .error why => .stop (.usage s!"--export: {why}")

/-- The Lean installation that all of it runs on (A1): the one that he names, else the usual one. -/
def installed (settings : Settings) : Flow String :=
  match settings.release with
  | some release => return release
  | none => do
    match ← Flow.put (.release none) with
    | .ok release => return release
    | .error why => .stop (.usage why)

/-- The caller's side of a re-check: what he asks for, the installation, his statement as it reads
it. -/
structure Own where
  challenge : Challenge
  release : String
  stated : Stated

/-- D3, D6, D7, D9, behind the challenge + the look at the host (`ready`): the checkers, what they
say. The theorem asked for has this name, its proof may rest on these axioms; `whole` = the SHA-256
+ size of the export that lies there. The service holds its own certificates by it too (U10 D1). -/
def judging (profile : Profile) (jobs : Option Nat) (release name : String)
    (permitted : List String) (whole : String × Nat) (start : Judged) (ready : Ready) :
    Flow Judged := do
  let words := ready.problems.map fun one => s!"{one.field}: {one.detail}"
  -- A problem without a cause of its own is none the less one.
  let hindered := (if ready.problems.isEmpty ∨ ready.causes ≠ [] then ready.causes
    else ["profile_mismatch"]).eraseDups
  match ready.made with
  | .error (.taken, why) => .stop (.taken why)
  | .error (cause, why) =>
    return { start with
      causes := (cause.text :: hindered).eraseDups
      diagnostics := why :: words }
  | .ok made =>
    let start := { start with
      permitted := made.permitted
      modules := made.modules }
    unless hindered.isEmpty do
      return { start with
        causes := hindered
        diagnostics := words }
    -- The comparator reads the name with `String.toName`: it has to be the same one (D3).
    unless made.name = name ∧ readName name = some name.toName ∧
        made.permitted.all permitted.contains = true do
      return { start with
        causes := ["challenge_failed"]
        diagnostics := ["the helper made another challenge than the one asked for"] }
    -- D6: the files, the checkers, the same files.
    let before ← Flow.put .sums
    let (some challenge, some _) := (before.challenge, before.canary) |
      return { start with
        causes := ["challenge_failed"]
        diagnostics := ["an export is not there"] }
    let order (name : String) := some (Helper.line (Helper.configuration name made.permitted))
    unless before.orders = (order made.name, order made.canary) do
      return { start with
        causes := ["challenge_failed"]
        diagnostics := ["the comparator would be asked for something else"] }
    unless before.whole = some whole do
      return { start with
        causes := ["export_failed"]
        diagnostics := ["the export has changed since it was put there"] }
    let checks ← Flow.put (.check {
      profile
      release
      axioms := declared made.permitted
      sha256 := whole.1
      jobs })
    let after ← Flow.put .sums
    let atMs ← Flow.put .now
    let (causes, kernels, words) :=
      weigh profile checks (Decidable.decide (after = before) && kept checks whole)
    return { start with
      causes
      kernels
      atMs
      challenge := some challenge.1
      diagnostics := words }

/-- The caller's statement against this bundle, whose archive has the name `sha256`. -/
def verifying (hash : Bytes → String) (settings : Settings) (bundle : Bundle) (sha256 : String)
    (own : Own) (borrowed : Option String) : Flow Judged := do
  let start : Judged := {
    causes := []
    statement := some own.stated
    borrowed := borrowed.isSome
    profile := some (settings.profile.id, "sha256:" ++ settings.profile.comparator.sha256)
    said := some (saidOf bundle sha256 none []) }
  let some (target, place) := target? bundle.manifest own.stated.digest |
    return { start with
      causes := ["challenge_mismatch"]
      diagnostics := ["no target of this entry has the digest of the statement"] }
  let some proof := bundle.manifest.proofs[place]? |
    return { start with causes := ["bundle_mismatch"] }
  let some each := bundle.manifest.exports[proof.place]? |
    return { start with causes := ["bundle_mismatch"] }
  let name := textAt target "declaration"
  let start := { start with
    name := some name
    said := some (saidOf bundle sha256 (some target) proof.axioms) }
  match ← laid hash settings sha256 each borrowed with
  | .error why =>
    return { start with
      causes := ["bundle_mismatch"]
      diagnostics := [why] }
  | .ok whole =>
    let wanted : Wanted := {
      name
      axioms := if borrowed.isSome then none else some each.axioms
      permitted := own.challenge.axioms
      targets := settings.profile.comparatorTargets
      paths := bundle.manifest.files.map (·.path) }
    let ready ← Flow.put (.ready wanted settings.profile own.release)
    judging settings.profile settings.jobs own.release name own.challenge.axioms whole
      { start with whole := some whole } ready

end Fvapi.Client
