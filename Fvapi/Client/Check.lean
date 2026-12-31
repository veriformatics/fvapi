import Fvapi.Check.Text
import Fvapi.Client.Offered

/-! `check` (contract U10 G): the service's checker is asked about the caller's bytes; where he
wants it, the certificate behind the answer is held against those very bytes here. -/
namespace Fvapi.Client

open Fvapi.Bundle (Bundle Bytes Export archiveCounts hitAgrees)
open Fvapi.Json (Value)

/-- The most bytes that a checker is asked about. -/
def inputLimit : Nat := 65536

/-- The caller's bytes (G1). -/
def inputOf (path : String) : Flow Bytes := do
  match ← Flow.put (.input path) with
  | .missing => .stop (.usage s!"{path} is not there")
  | .unreadable why => .stop (.usage s!"{path}: {why}")
  | .bytes bytes =>
    if inputLimit < bytes.size then
      .stop (.usage s!"{path} has more than {inputLimit} bytes")
    else return bytes

/-- The checker of the bundle for this specification, with this coverage: its name + the export that
all targets of the specification share. What the checker is worth = those targets, what it is = its
definition: both have to come out of one export (G3). -/
def checkerOf (bundle : Bundle) (spec coverage : String) : Except String (String × Export) :=
  match bundle.manifest.entry.get? "checker" with
  | none => .error "the entry has no checker"
  | some checker =>
    if textAt checker "spec_id" ≠ spec ∨ textAt checker "coverage" ≠ coverage then
      .error "the entry's checker is another one than the answer speaks of"
    else
      let places := (targetsOf bundle.manifest.entry).zipIdx.filterMap fun (target, place) =>
        if textAt target "spec_id" = spec then
          some ((bundle.manifest.proofs[place]?).map (·.place))
        else none
      match places.eraseDups with
      | [some place] =>
        match bundle.manifest.exports[place]? with
        | some each => .ok (textAt checker "declaration", each)
        | none => .error "the entry has no export for the specification"
      | _ => .error "the targets of the specification do not share one export"

/-- The certificate lies in the run's directory now: its SHA-256 + size; or why not. -/
def laidCertificate (hash : Bytes → String) (settings : Settings) (sha256 : String) :
    Flow (Except String (String × Nat)) := do
  match ← archive settings true sha256 (short := true) fun bytes =>
      archiveCounts hash bytes.size sha256 bytes with
  | .error why => return .error why
  | .ok bytes =>
    if (← Flow.put (.join [sha256])) = some (sha256, bytes.size) then
      return .ok (sha256, bytes.size)
    else return .error "the certificate's copy is another one"

/-- A certificate's theorem (U10 C2). -/
def certificateName : String := "FvapiCertificate.answer"

/-- G3: this answer's certificate against the caller's own bytes. The archive's place, where it was
taken, + what came of it. -/
def rechecking (hash : Bytes → String) (settings : Settings) (release : String)
    (axioms : List String) (one : Checking) (input : Bytes) (answer : Value)
    (verdict : FvapiKit.Verdict) (sha256 : String) : Flow (Option String × Rechecked) := do
  let output := (answer.get? "output").getD .null
  let told : Rechecked := {
    judged := {
      causes := ["bundle_mismatch"]
      profile := some (settings.profile.id, "sha256:" ++ settings.profile.comparator.sha256) }
    input := hash input
    verdict := Check.word verdict
    output := hash (Json.print output) }
  let lacking (told : Rechecked) (why : String) : Rechecked :=
    { told with judged.diagnostics := [why] }
  match ← offered hash settings answer fun bytes bundle => hitAgrees hash bytes bundle answer with
  | .error why => return (none, lacking told why)
  | .ok (bundle, archive) =>
    let path := some (objectPath settings.cache archive)
    let told := { told with judged.said := some (saidOf bundle archive none []) }
    match checkerOf bundle one.spec (textAt answer "coverage") with
    | .error why => return (path, lacking told why)
    | .ok (checker, each) =>
      let told := { told with checker := some (checker, each.sha256) }
      if let some why ← gathered hash settings archive each then return (path, lacking told why)
      unless (← Flow.put (.source each.pieces)) = some (each.sha256, each.bytes) do
        return (path, lacking told "the pieces do not make the export")
      match ← laidCertificate hash settings sha256 with
      | .error why => return (path, lacking told why)
      | .ok whole =>
        let ready ← Flow.put (.answering {
          checker, input, verdict, output
          permitted := axioms
          targets := settings.profile.comparatorTargets } settings.profile release)
        let judged ← judging settings.profile settings.jobs release certificateName axioms whole
          { told.judged with
            causes := []
            name := some certificateName
            whole := some whole } ready
        return (path, { told with judged })

/-- One question to a checker. -/
def Checking.request (one : Checking) (input : Bytes) : Request :=
  { route := .check
    path := s!"/v1/check/{one.id}?spec={one.spec}&revision={one.revision}"
    body := some input }

/-- What a check without a certificate tells: enough, or a failure where he wants one. -/
def uncertified (hash : Bytes → String) (one : Checking) (input : Bytes) (answer : Value)
    (cause : String) (causes : List String) : Checked :=
  { answer, causes
    recheck := one.axioms.map fun _ => {
      judged := { causes := [cause] }
      input := hash input
      verdict := textAt answer "verdict"
      output := hash (Json.print ((answer.get? "output").getD .null)) } }

/-- What a re-check here needs beside the answer, where he wants one: the Lean installation, the
axioms that he permits. -/
def ownSide (settings : Settings) : Option (List String) → Flow (Option (String × List String))
  | none => return none
  | some axioms => return some (← installed settings, axioms)

def check (hash : Bytes → String) (settings : Settings) (one : Checking) : Flow Told := do
  let service ← settings.needs
  let own ← ownSide settings one.axioms
  let input ← inputOf one.file
  let heard ← ask service (one.request input)
  match heard with
  | .answer 200 (.json answer) =>
    unless answer.get? "entry" = some (.str one.id) ∧
        answer.get? "revision" = some (.int one.revision) do
      .stop (.badResponse "an answer about another entry than the one asked for")
    let some verdict := Check.verdict? (textAt answer "verdict") |
      .stop (.badResponse "an answer without a verdict")
    if answer.get? "input_sha256" ≠ some (.str (hash input)) then
      return .checked (uncertified hash one input answer "input_mismatch" ["input_mismatch"])
    match certificateOf answer with
    | none =>
      return .checked (uncertified hash one input answer "no_certificate"
        (if one.certified then ["no_certificate"] else []))
    | some sha256 =>
      match own with
      | none => return .checked { answer }
      | some (release, axioms) =>
        let (path, recheck) ←
          rechecking hash settings release axioms one input answer verdict sha256
        return .checked { answer, path, recheck := some recheck, causes := recheck.judged.causes }
  | _ => .stop (heard.told service)

end Fvapi.Client
