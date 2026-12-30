import Fvapi.Store.Texts
import FvapiProof.Store.SurfacePrivate

open private Fvapi.Store.objectAddress from Fvapi.Store.Candidates
open private Fvapi.Store.same from Fvapi.Store.Texts

/-! C5: what hands out a held text in place of an equal one is the identity. -/
namespace FvapiProof.Store.Texts

open Fvapi.Store Fvapi.Json

mutual
theorem mapTexts_same {f : String → String} (same : ∀ text, f text = text) :
    ∀ value, mapTexts f value = value
  | .null | .bool _ | .int _ => rfl
  | .str text => by rw [mapTexts, same]
  | .arr xs => by rw [mapTexts, mapItems_same same xs]
  | .obj ms => by rw [mapTexts, mapMembers_same same ms]

theorem mapItems_same {f : String → String} (same : ∀ text, f text = text) :
    ∀ xs, mapItems f xs = xs
  | [] => rfl
  | x :: xs => by rw [mapItems, mapTexts_same same x, mapItems_same same xs]

theorem mapMembers_same {f : String → String} (same : ∀ text, f text = text) :
    ∀ ms, mapMembers f ms = ms
  | [] => rfl
  | (name, x) :: ms => by
    rw [mapMembers, same, mapTexts_same same x, mapMembers_same same ms]
end

@[simp] theorem share_eq (texts : Texts) (text : String) : texts.share text = text := by
  unfold Texts.share
  split
  · split
    · assumption
    · rfl
  · rfl

@[simp] theorem mapTexts_eq (texts : Texts) (value : Value) :
    mapTexts texts.share value = value := mapTexts_same (share_eq texts) value

@[simp] theorem shareActor_eq (texts : Texts) (actor : Actor) : texts.shareActor actor = actor := by
  simp only [Texts.shareActor, share_eq]

private theorem same_eq {α : Type} [DecidableEq α] (held value : α) :
    Fvapi.Store.same held value = value := by
  unfold Fvapi.Store.same
  split
  · assumption
  · rfl

@[simp] theorem heldActor_eq (state : State) (actor : Actor) : state.heldActor actor = actor := by
  unfold State.heldActor
  split
  · rfl
  · dsimp only
    split
    · assumption
    · simp only [same_eq]

@[simp] theorem shareRef_eq (data : CandidateData) (reference : ObjectRef) :
    data.shareRef reference = reference := by
  unfold CandidateData.shareRef
  dsimp only
  split
  · rfl
  · rename_i held _
    split
    · rename_i same
      cases reference <;> simp [same, Fvapi.Store.objectAddress, objectKey]
    · rfl

theorem map_shareRef (data : CandidateData) (refs : List ObjectRef) :
    refs.map data.shareRef = refs := by
  rw [show data.shareRef = id from funext (shareRef_eq data), List.map_id]

end FvapiProof.Store.Texts
