import Fvapi.Store.Candidates
import FvapiProof.Json.Valid
import FvapiProof.Store.StartupProject

/-! The writer's shortcut past its own text = the decoder on that text. -/
namespace FvapiProof.Store.BuiltRecord

open Fvapi.Store Fvapi.Json

theorem decodeBuilt_eq (kind : Kind) (payload : Value) :
    decodeBuilt kind payload (encodeRecord kind payload) =
      decodeRecord kind (encodeRecord kind payload) := by
  unfold decodeBuilt
  dsimp only
  split
  · rename_i ok
    obtain ⟨valid, shape, admissible⟩ := ok
    have generic : GenericValue (encodeRecord kind payload) (makeEnvelope kind payload) :=
      ⟨rfl, shape, by
        simp [makeEnvelope, arrayAt, stringList, FvapiProof.Store.StartupProject.member_object]⟩
    have read : decode (encodeRecord kind payload) = .ok (makeEnvelope kind payload) :=
      FvapiProof.Json.decode_print valid
    unfold decodeRecord
    rw [read]
    simp only [generic, ↓reduceIte]
    simp [decodePayload, makeEnvelope, textAt, numberAt, arrayAt, stringList, field,
      FvapiProof.Store.StartupProject.member_object, admissible]
  · rfl

end FvapiProof.Store.BuiltRecord
