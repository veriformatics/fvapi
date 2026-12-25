import FvapiProof.Store.Formats.Schema

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats

open Fvapi.Json

theorem object_ref_of (v : Value) :
    (Fvapi.Store.objectRefOf v).map Convert.object = FvapiSpec.Store.objectRefOf v := by
  unfold Fvapi.Store.objectRefOf FvapiSpec.Store.objectRefOf
  simp only [member_equal]
  cases hs : Fvapi.Store.member v "sha256" with
  | none => rfl
  | some hash =>
    cases hash <;> try rfl
    rename_i hash
    cases hn : Fvapi.Store.member v "bytes" with
    | none => rfl
    | some size =>
      cases size <;> try rfl
      rename_i size
      cases hk : Fvapi.Store.member v "kind" with
      | none => rfl
      | some name =>
        cases name <;> try rfl
        rename_i name
        dsimp only
        rw [← kind_of_name]
        cases Fvapi.Store.kindOfName name <;> rfl

mutual
theorem references_exact (v : Value) :
    (Fvapi.Store.references v).map Convert.object = FvapiSpec.Store.references v := by
  have projected := object_ref_of v
  unfold Fvapi.Store.references FvapiSpec.Store.references
  cases h : Fvapi.Store.objectRefOf v with
  | some ref =>
    simp only [h, Option.map_some] at projected
    rw [← projected]
    rfl
  | none =>
    simp only [h, Option.map_none] at projected
    rw [← projected]
    cases v with
    | null | bool _ | int _ | str _ => rfl
    | arr items => exact references_list_exact items
    | obj members => exact references_members_exact members

theorem references_list_exact (values : List Value) :
    (Fvapi.Store.referencesList values).map Convert.object =
      FvapiSpec.Store.referencesList values := by
  cases values with
  | nil => rfl
  | cons value rest =>
    simp only [Fvapi.Store.referencesList, FvapiSpec.Store.referencesList, List.map_append,
      references_exact value, references_list_exact rest]

theorem references_members_exact (members : List (String × Value)) :
    (Fvapi.Store.referencesMembers members).map Convert.object =
      FvapiSpec.Store.referencesMembers members := by
  cases members with
  | nil => rfl
  | cons pair rest =>
    obtain ⟨name, value⟩ := pair
    simp only [Fvapi.Store.referencesMembers, FvapiSpec.Store.referencesMembers, List.map_append,
      references_exact value, references_members_exact rest]
end

theorem payload_edges_exact (kind : Fvapi.Store.Kind) (payload : Value) :
    (Fvapi.Store.payloadEdges kind payload).map Convert.object =
      FvapiSpec.Store.payloadEdges (Convert.kind kind) payload := by
  cases kind <;>
    simp [Fvapi.Store.payloadEdges, FvapiSpec.Store.payloadEdges, Convert.kind, references_exact]
  cases payload <;> simp [references_members_exact]

#print axioms object_ref_of
#print axioms references_exact
#print axioms payload_edges_exact

end FvapiProof.Store.Formats
