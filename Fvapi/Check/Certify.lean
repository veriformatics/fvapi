import Fvapi.Check.Order
import Fvapi.Client.Check

/-! One certificate of a running service (`docs/contracts/U10-check.md` C, D, F2) as a flow: the
maker's work, comparator + kernels, the certificate's place. `Fvapi.Check.Worker` runs it in a
process of its own; the claims speak of it under every answer. -/
namespace Fvapi.Check

open Fvapi.Client
open Fvapi.Json (Value)
open Fvapi.Verify (Profile)

/-- The most bytes of a certificate (C5): a client takes no longer one. -/
def certificateLimit : Nat := 16777216

/-- D1: the release's own profile, but for what is left of the time + for the room: con-ron starts
no second thread in less. -/
def within (profile : Profile) (left : Nat) : Profile :=
  { profile with
    comparatorMs := min profile.comparatorMs left
    memoryBytes := 8589934592
    kernels := profile.kernels.map fun one => { one with timeoutMs := min one.timeoutMs left } }

/-- What a certificate may rest on. -/
def usualAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- For this answer of this checker: the name under which its certificate lies in its place, or what
spoke against it. -/
def certifying (state : String) (profile : Profile) (errand : Errand) (input : ByteArray)
    (verdict : FvapiKit.Verdict) (output : Value) : Flow (Except (List String) String) := do
  let (ready, whole) ← Flow.put (.certify {
    checker := errand.checker, input, verdict, output
    permitted := usualAxioms
    targets := profile.comparatorTargets } s!"{state}/programs/{errand.archive}/export" profile
      errand.release)
  match ready.made with
  -- The maker refuses nothing: none of its words is one of D4's.
  | .error (cause, _) =>
    return .error [if cause = .mismatch then "challenge_failed" else cause.text]
  | .ok _ =>
    unless ready.problems.isEmpty ∧ ready.causes = [] do return .error ["sandbox_failed"]
    let some whole := whole | return .error ["export_failed"]
    if certificateLimit < whole.2 then return .error ["export_failed"]
    let now ← Flow.put .clock
    -- A limit of 0 would be none to `timeout`.
    if errand.until' ≤ now then return .error ["late"]
    let judged ← judging (within profile (errand.until' - now)) (some (profile.kernels.length + 1))
      errand.release certificateName usualAxioms whole {
        causes := []
        name := some certificateName
        whole := some whole
        profile := some (profile.id, "sha256:" ++ profile.comparator.sha256) } ready
    unless judged.causes.isEmpty do return .error judged.causes
    match ← Flow.put (.place state whole.1) with
    | .error why => return .error ["certificate_" ++ why]
    | .ok there =>
      if there = some whole then return .ok whole.1 else return .error ["certificate_changed"]

end Fvapi.Check
