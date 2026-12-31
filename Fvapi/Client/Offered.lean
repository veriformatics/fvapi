import Fvapi.Client.Verify

/-! The archive that an answer of the service speaks of (contract U9 E1). -/
namespace Fvapi.Client

open Fvapi.Bundle (Bundle Bytes archiveCounts)
open Fvapi.Json (Value)

/-- An answer's reference to a bundle: its name + its size. -/
def reference (answer : Value) : String × Nat :=
  let bundle := (answer.get? "bundle").getD .null
  (textAt bundle "sha256", ((bundle.get? "packed_bytes").bind Value.asInt?).getD 0 |>.toNat)

/-- A bundle that is not what it is said to be: no verdict on anything else (E1). -/
def mismatched (why : String) : Told :=
  .verdict { causes := ["bundle_mismatch"], diagnostics := [why] }

/-- The archive's bytes as a bundle. What does not hold leaves the cache again (E1). -/
def opened (hash : Bytes → String) (sha256 : String) (agrees : Bytes → Bundle → Bool) :
    Except String Bytes → Flow (Except String (Bundle × String))
  | .error why => return .error why
  | .ok bytes =>
    match Bundle.read hash bytes with
    | .error cause => do
      Flow.put (.forget sha256)
      return .error s!"the archive keeps not the rules of a bundle: {repr cause}"
    | .ok bundle => do
      if agrees bytes bundle then return .ok (bundle, sha256)
      Flow.put (.forget sha256)
      return .error "the bundle is not the one that the service told of"

/-- The archive that an answer speaks of, held against that answer (`Take`). -/
def offered (hash : Bytes → String) (settings : Settings) (answer : Value)
    (agrees : Bytes → Bundle → Bool) : Flow (Except String (Bundle × String)) := do
  let (sha256, size) := reference answer
  opened hash sha256 agrees (← archive settings true sha256 (archiveCounts hash size sha256))

end Fvapi.Client
