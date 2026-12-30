import FvapiProof.Store.A1Bind
import FvapiProof.Store.Matches
import FvapiProof.Store.SnapshotCollections
import FvapiProof.Store.SnapshotPure

/-! C7, the match collections as they are read: the shipped read of a stored match list = the
reference's, values + refusals, over any root + any staged data. The reference names the members
through a selector that first puts the filter together again; a valid filter comes back as it is. -/
namespace FvapiProof.Store.Matches

open Fvapi.Store Fvapi.Json
open FvapiProof.Store.ReadPages (listOf)
open private Fvapi.Store.matchedMembers from Fvapi.Store.Members
open private Fvapi.Store.matchCollection from FvapiRef.Store.ReadValues

theorem ordered_field {parent child : Value} {name : String} (valid : JsonValid parent)
    (found : member parent name = some child) : FvapiSpec.Json.keysAscend child = true :=
  Startup.member_keys_ascend parent child name
    ((Snapshot.jsonValidExact parent).mp valid).2.2.2
    (by rw [Formats.member_equal]; exact found)

/-- Keys taken apart + put together again. -/
theorem keys_again {value : Value} (shape : Denotes keysSchema value)
    (ordered : FvapiSpec.Json.keysAscend value = true) :
    keysValue ⟨(member value "spec_id").bind Value.asStr?,
      (member value "artifact_sha256").bind Value.asStr?,
      (member value "statement_digest").bind Value.asStr?⟩ = value :=
  (SnapshotCollections.keys_value_iff _ value ((Formats.schema_exact _ _).mp shape) ordered).mpr
    rfl

/-- An entry's name taken apart + put together again. -/
theorem entry_again {value : Value} (shape : Denotes entrySchema value)
    (ordered : FvapiSpec.Json.keysAscend value = true) : entryValue (entryId value) = value := by
  obtain ⟨id, idAt, idShape⟩ := K2Startup.required_present shape (List.mem_cons_self ..)
  obtain ⟨revision, revisionAt, revisionShape⟩ :=
    K2Startup.required_present shape (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  cases value with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj members =>
    have known := shape.2.1
    cases id <;> simp only [Denotes, atom, ScalarDenotes] at idShape
    rename_i text
    cases revision <;> simp only [Denotes, atom, ScalarDenotes] at revisionShape
    rename_i number
    have named : entryId (.obj members) = ⟨text, number.toNat⟩ := by
      simp [entryId, textAt, numberAt, idAt, revisionAt]
    rw [named, A1Bind.entryValue_obj]
    have whole : (number.toNat : Int) = number := Int.toNat_of_nonneg (by omega)
    refine Startup.sorted_object_ext [("id", .str text), ("revision", .int number.toNat)] members
      ?_ ordered ?_
    · simp [FvapiSpec.Json.keysAscend, FvapiSpec.Json.keysAscendMembers]
    · intro name
      by_cases first : name = "id"
      · subst first
        exact idAt.symm
      by_cases second : name = "revision"
      · subst second
        rw [← whole] at revisionAt
        exact revisionAt.symm
      · have absent : member (.obj members) name = none := by
          simp only [member, Option.map_eq_none_iff, List.find?_eq_none]
          intro pair inside same
          have listed : pair.1 ∈ ["id", "revision"] := known pair inside
          have here : pair.1 = name := by simpa using same
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with listed | listed
          · exact first (here.symm.trans listed)
          · exact second (here.symm.trans listed)
        show _ = member (.obj members) name
        rw [absent]
        simp [FvapiSpec.Store.member, Ne.symm first, Ne.symm second]

/-- A match collection: the shipped read = the reference's, refusals included. -/
theorem matched_exact (root : SealedRoot) (data : CandidateData) (caller collection : String)
    (filter : Value) (owner : Option BlobRef) (hash : Hash)
    (matched : collection ∈ ["other_matches", "key_matches"]) :
    readCollection root data caller collection filter owner hash =
      (readMembers root data caller collection filter owner hash).bind fun members =>
        (listOf members).mapM (PageItem.value root hash) := by
  unfold readCollection readMembers
  by_cases guard : ¬ ScalarDenotes .token (.str caller) ∨
      ¬ collectionFilterValid collection filter ∨ ¬ JsonValid filter
  · simp only [guard, ↓reduceIte]
    rfl
  simp only [guard, matched, ↓reduceIte, matched_eq, entry_lookup]
  cases found : Fvapi.Store.matchedMembers (entryAt root.state) data caller collection filter owner
      hash with
  | error error => rfl
  | ok members =>
    have back : (members.map entryValue).map entryId = members := by
      rw [List.map_map]
      refine (List.map_congr_left fun identity _ => ?_).trans (List.map_id _)
      rw [Function.comp_apply, A1Bind.entryValue_obj]
      simp [entryId, textAt, numberAt, member]
    show readCollectionWithSelector root caller collection filter
        (descriptorCollectionSelector root.state caller collection filter
          ((members.map entryValue).map entryId)) hash =
      (listOf (.matched members.toArray)).mapM (PageItem.value root hash)
    rw [back, matched_items]
    refine matched_read guard matched ?_ found
    simp only [not_or, Decidable.not_not] at guard
    obtain ⟨-, shape, json⟩ := guard
    simp only [List.mem_cons, List.not_mem_nil, or_false] at matched
    rcases matched with rfl | rfl
    · have shape : Denotes (.record [required "keys" keysSchema, required "hit" entrySchema])
          filter := by
        simp [collectionFilterValid, collectionFilterSchema, purposeOfCollection,
          purposeFilterSchema] at shape
        exact shape.1
      obtain ⟨keys, keysAt, keysShape⟩ := K2Startup.required_present shape (List.mem_cons_self ..)
      obtain ⟨hit, hitAt, hitShape⟩ :=
        K2Startup.required_present shape (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have keysIs : field filter "keys" = keys := by simp [field, keysAt]
      have hitIs : field filter "hit" = hit := by simp [field, hitAt]
      simp only [↓reduceIte, descriptorCollectionSelector, keysIs, hitIs, true_and,
        keys_again keysShape (ordered_field json keysAt),
        entry_again hitShape (ordered_field json hitAt)]
    · have shape : Denotes (.record [required "keys" keysSchema, required "key_name"
          (enumeration ["spec_id", "artifact_sha256", "statement_digest"])]) filter := by
        simp [collectionFilterValid, collectionFilterSchema, purposeOfCollection,
          purposeFilterSchema] at shape
        exact shape.1
      obtain ⟨keys, keysAt, keysShape⟩ := K2Startup.required_present shape (List.mem_cons_self ..)
      have keysIs : field filter "keys" = keys := by simp [field, keysAt]
      have other : ¬ ("key_matches" = "other_matches") := by decide
      simp only [other, ↓reduceIte, descriptorCollectionSelector, keysIs, true_and,
        keys_again keysShape (ordered_field json keysAt)]

end FvapiProof.Store.Matches
