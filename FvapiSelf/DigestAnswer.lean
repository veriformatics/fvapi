import FvapiSpec.DigestAnswer

/-! Closed claims about the answer that `fvapi digest`'s helper hands to the CLI
(`docs/contracts/U5-lookup.md` D9). -/

namespace FvapiSelf.DigestAnswer

open Fvapi.DigestAnswer (Answer Cause)
open FvapiSpec.DigestAnswer

/-- The CLI takes the answer `a` from its helper exactly when the helper wrote `a`'s one record,
ended with `a`'s exit status, and `a` is well formed. -/
def ReadExact : Prop :=
  ∀ (bytes : ByteArray) (exit : UInt32) (a : Answer),
    Fvapi.DigestAnswer.read bytes exit = some a ↔
      bytes = record a ∧ exit = status a ∧ WellFormed a

/-- For every answer, `Answer.print` is its one record and `Answer.exit` its status. -/
def PrintExact : Prop :=
  ∀ a : Answer, a.print = record a ∧ a.exit = status a

/-- Every text becomes a well-formed detail. -/
def DetailExact : Prop :=
  ∀ (cause : Cause) (text : String), WellFormed (.failure cause (Fvapi.DigestAnswer.detail text))

end FvapiSelf.DigestAnswer
