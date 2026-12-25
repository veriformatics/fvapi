import FvapiSpec.StoreCoherence
import FvapiProof.Json.Corollaries

namespace FvapiProof.Store.Formats

open Fvapi.Json FvapiSpec.Store

theorem envelope_success_exact : FvapiSpec.StoreCoherence.EnvelopeSuccessExact := by
  intro kind payload bytes
  constructor
  · intro h
    cases h with
    | ok generic supported admissible => exact ⟨_, generic, supported, rfl, admissible⟩
  · rintro ⟨value, generic, supported, same, admissible⟩
    cases same
    exact .ok generic supported admissible

theorem blob_model_exact : FvapiSpec.StoreCoherence.BlobModelExact := by
  intro hash ref bytes valid
  constructor
  · have sound : ∀ result, ObjectRead hash (.blob ref) (.bytes bytes) result →
        result = .ok (.blob bytes) → bytes.length = ref.bytes ∧ hash bytes = ref.digest := by
      intro result h
      cases h with
      | invalid invalid => exact False.elim (invalid valid)
      | length => intro same; cases same
      | digest => intro same; cases same
      | blob same _ length digest =>
        cases same
        intro _
        exact ⟨length, digest⟩
      | record same => cases same
    intro h
    exact sound _ h rfl
  · rintro ⟨length, digest⟩
    exact .blob rfl valid length digest

#print axioms envelope_success_exact
#print axioms blob_model_exact

end FvapiProof.Store.Formats
