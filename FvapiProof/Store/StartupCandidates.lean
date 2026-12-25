import FvapiProof.Store.StartupEnvelope
import FvapiProof.Store.SurfacePrivate
import Std.Data.TreeMap.Lemmas

open private Fvapi.Store.objectCompare Fvapi.Store.objectAddress Fvapi.Store.insertObject
  from Fvapi.Store.Candidates

namespace FvapiProof.Store.Startup

open Fvapi.Store Fvapi.Json

private instance : Ord (Bool × String) := lexOrd

theorem object_compare_pair (first second : Bool × String) :
    Fvapi.Store.objectCompare first second = compare first second := by
  obtain ⟨first, a⟩ := first
  obtain ⟨second, b⟩ := second
  cases first <;> cases second <;> rfl

private instance : Std.TransCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => object_compare_pair first second
  rw [same]
  infer_instance

private instance : Std.LawfulEqCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => object_compare_pair first second
  rw [same]
  infer_instance

private theorem map_insert_get (data : Std.TreeMap (Bool × String) Bytes Fvapi.Store.objectCompare)
    (inserted selected : Bool × String) (bytes : Bytes) :
    (data.insert inserted bytes).get? selected =
      if Fvapi.Store.objectCompare inserted selected = .eq then some bytes
      else data.get? selected :=
  Std.TreeMap.getElem?_insert

theorem object_address_injective (first second : ObjectKey) :
    Fvapi.Store.objectAddress first = Fvapi.Store.objectAddress second ↔ first = second := by
  obtain ⟨first, ⟨a⟩⟩ := first
  obtain ⟨second, ⟨b⟩⟩ := second
  cases first <;> cases second <;> simp [Fvapi.Store.objectAddress]

theorem insert_object_observe (before after : CandidateData) (reference : ObjectRef) (bytes : Bytes)
    (inserted : Fvapi.Store.insertObject before reference bytes = .ok after) (key : ObjectKey) :
    after.observe key =
      if key = objectKey reference then .bytes bytes else before.observe key := by
  unfold Fvapi.Store.insertObject at inserted
  dsimp only at inserted
  split at inserted
  next existing found =>
    split at inserted
    next same =>
      cases inserted
      subst existing
      unfold CandidateData.observe
      by_cases selected : key = objectKey reference
      · subst key
        simp only [found, Option.map_some, Option.getD_some, reduceIte]
      · simp only [selected, reduceIte]
    next different => cases inserted
  next missing =>
    cases inserted
    unfold CandidateData.observe
    simp only [map_insert_get, Std.LawfulEqCmp.compare_eq_iff_eq,
      object_address_injective]
    by_cases selected : key = objectKey reference
    · subst key
      simp
    · simp [selected, Ne.symm selected]

theorem put_blob_observe (before after : CandidateData) (hash : Hash) (bytes : Bytes)
    (reference : BlobRef) (stored : before.putBlob hash bytes = .ok (after, reference))
    (key : ObjectKey) : reference = ⟨hash bytes, bytes.length⟩ ∧
      after.observe key = if key = objectKey (.blob reference) then .bytes bytes
        else before.observe key := by
  unfold CandidateData.putBlob at stored
  dsimp only at stored
  split at stored
  next invalid =>
    change (Except.error (.corrupt .reference) : Except ReadError (CandidateData × BlobRef)) =
      .ok (after, reference) at stored
    cases stored
  next valid =>
    change (Fvapi.Store.insertObject before (.blob ⟨hash bytes, bytes.length⟩) bytes).map
      (fun result => (result, (⟨hash bytes, bytes.length⟩ : BlobRef))) =
      .ok (after, reference) at stored
    cases inserted : Fvapi.Store.insertObject before (.blob ⟨hash bytes, bytes.length⟩) bytes with
    | error error => rw [inserted] at stored; cases stored
    | ok result =>
      rw [inserted] at stored
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at stored
      obtain ⟨sameData, sameRef⟩ := stored
      subst result
      subst reference
      exact ⟨rfl, insert_object_observe before after _ bytes inserted key⟩

theorem put_record_observe (before after : CandidateData) (hash : Hash) (kind : Kind)
    (payload : Value) (reference : AnyRecordRef)
    (stored : before.putRecord hash kind payload = .ok (after, reference)) (key : ObjectKey) :
    let bytes := encodeRecord kind payload
    reference = ⟨kind, hash bytes, bytes.length⟩ ∧
      after.observe key = if key = objectKey (.record reference) then .bytes bytes
        else before.observe key := by
  dsimp only
  unfold CandidateData.putRecord at stored
  dsimp only at stored
  split at stored
  next invalid =>
    change (Except.error (.corrupt .reference) : Except ReadError (CandidateData × AnyRecordRef)) =
      .ok (after, reference) at stored
    cases stored
  next valid =>
    change Except.bind (decodeRecord kind (encodeRecord kind payload)) (fun _ =>
      (Fvapi.Store.insertObject before
        (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).length⟩)
        (encodeRecord kind payload)).map (fun result =>
          (result, (⟨kind, hash (encodeRecord kind payload),
            (encodeRecord kind payload).length⟩ : AnyRecordRef)))) =
      .ok (after, reference) at stored
    cases decoded : decodeRecord kind (encodeRecord kind payload) with
    | error error => rw [decoded] at stored; cases stored
    | ok value =>
      simp only [decoded, Except.bind] at stored
      cases inserted : Fvapi.Store.insertObject before
          (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).length⟩)
          (encodeRecord kind payload) with
      | error error => rw [inserted] at stored; cases stored
      | ok result =>
        rw [inserted] at stored
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at stored
        obtain ⟨sameData, sameRef⟩ := stored
        subst result
        subst reference
        exact ⟨rfl, insert_object_observe before after _ _ inserted key⟩

#print axioms put_blob_observe
#print axioms put_record_observe
#print axioms object_compare_pair
#print axioms object_address_injective
#print axioms insert_object_observe

end FvapiProof.Store.Startup
