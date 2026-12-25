import FvapiProof.Store.StartupCache
import FvapiProof.Store.Formats.Bounds
import FvapiProof.Json.Decode.Normalize

namespace FvapiProof.Store.Startup

open FvapiSpec.Store Fvapi.Json

theorem member_some_mem (members : List (String × Value)) (name : String) (value : Value)
    (found : member (.obj members) name = some value) : (name, value) ∈ members := by
  simp only [member, Option.map_eq_some_iff, List.find?_eq_some_iff_append] at found
  obtain ⟨⟨key, actual⟩, ⟨matched, before, after, membersAt, _⟩, same⟩ := found
  have keyAt : key = name := by simpa using matched
  change actual = value at same
  subst key
  subst actual
  rw [membersAt]
  simp

theorem member_keys_ascend (parent child : Value) (name : String)
    (ordered : FvapiSpec.Json.keysAscend parent = true)
    (found : member parent name = some child) : FvapiSpec.Json.keysAscend child = true := by
  cases parent with
  | null | bool _ | int _ | str _ | arr _ => cases found
  | obj members =>
    have present := member_some_mem members name child found
    simp only [FvapiSpec.Json.keysAscend, Bool.and_eq_true] at ordered
    rw [FvapiProof.Json.keysAscendMembers_all] at ordered
    exact (List.all_eq_true.mp ordered.2) (name, child) present

theorem required_member {fields : List Field} {parent : Value} {name : String} {schema : Schema}
    (shape : FieldsDenote fields parent) (included : required name schema ∈ fields) :
    ∃ child, member parent name = some child ∧ Denotes schema child := by
  induction fields with
  | nil => simp at included
  | cons head rest ih =>
    obtain ⟨headName, needed, headSchema⟩ := head
    simp only [FieldsDenote] at shape
    rcases List.mem_cons.mp included with same | later
    · cases same
      cases found : member parent name with
      | none => simp only [found, Bool.true_eq_false] at shape; exact False.elim shape.1
      | some child => exact ⟨child, rfl, by simpa only [found] using shape.1⟩
    · exact ih shape.2 later

theorem sorted_object_ext (left right : List (String × Value))
    (leftOrder : FvapiSpec.Json.keysAscend (.obj left) = true)
    (rightOrder : FvapiSpec.Json.keysAscend (.obj right) = true)
    (same : ∀ name, member (.obj left) name = member (.obj right) name) :
    Value.obj left = .obj right := by
  simp only [FvapiSpec.Json.keysAscend, Bool.and_eq_true, decide_eq_true_eq] at leftOrder rightOrder
  have leftUnique : (left.map Prod.fst).Nodup := leftOrder.1.imp String.ne_of_lt
  have rightUnique : (right.map Prod.fst).Nodup := rightOrder.1.imp String.ne_of_lt
  have leftPairs : left.Nodup := (List.pairwise_map.mp leftOrder.1).imp fun lt equal =>
    (String.ne_of_lt lt) (congrArg Prod.fst equal)
  have rightPairs : right.Nodup := (List.pairwise_map.mp rightOrder.1).imp fun lt equal =>
    (String.ne_of_lt lt) (congrArg Prod.fst equal)
  have permutation : left.Perm right := (List.perm_ext_iff_of_nodup leftPairs rightPairs).mpr (by
    intro item
    constructor
    · intro present
      have found := FvapiProof.Store.Formats.member_of_mem left leftUnique item present
      exact member_some_mem right item.1 item.2 ((same item.1).symm.trans found)
    · intro present
      have found := FvapiProof.Store.Formats.member_of_mem right rightUnique item present
      exact member_some_mem left item.1 item.2 ((same item.1).trans found))
  apply congrArg Value.obj
  apply List.Perm.eq_of_pairwise (le := fun a b : String × Value => a.1 < b.1) ?_
    (List.pairwise_map.mp leftOrder.1) (List.pairwise_map.mp rightOrder.1) permutation
  intro first second _ _ forward backward
  exact False.elim ((String.ne_of_lt (String.lt_trans forward backward)) rfl)

theorem reference_value (kind : Kind) (value : Value) (shape : Denotes (refSchema kind) value)
    (ordered : FvapiSpec.Json.keysAscend value = true) :
    ∃ reference : RecordRef kind, value = refValue reference.erase ∧ reference.erase.Valid := by
  cases value with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj members =>
    have fields := shape.2.2
    obtain ⟨tagValue, tagAt, tagShape⟩ := required_member fields
      (show required "kind" (FvapiSpec.Store.literal (kindName kind)) ∈ _ by simp)
    obtain ⟨hashValue, hashAt, hashShape⟩ := required_member fields
      (show required "sha256" (atom .sha256) ∈ _ by simp)
    obtain ⟨sizeValue, sizeAt, sizeShape⟩ := required_member fields
      (show required "bytes" (atom .positive) ∈ _ by simp)
    cases tagValue <;> simp only [FvapiSpec.Store.literal, atom, Denotes, ScalarDenotes] at tagShape
    rename_i tag
    cases hashValue <;> simp only [atom, Denotes, ScalarDenotes] at hashShape
    rename_i hash
    cases sizeValue <;> simp only [atom, Denotes, ScalarDenotes] at sizeShape
    rename_i size
    have tagAt' : member (.obj members) "kind" = some (.str (kindName kind)) := by
      simpa only [← tagShape] using tagAt
    let expected : List (String × Value) := [("bytes", .int size),
      ("kind", .str (kindName kind)), ("sha256", .str hash)]
    have expectedOrder : FvapiSpec.Json.keysAscend (.obj expected) = true := by
      simp only [expected, FvapiSpec.Json.keysAscend, FvapiSpec.Json.keysAscendMembers,
        List.map_cons, List.map_nil]
      decide
    have equality : Value.obj members = .obj expected := by
      apply sorted_object_ext members expected ordered expectedOrder
      intro name
      by_cases isKind : name = "kind"
      · subst name
        rw [tagAt']
        simp [expected, member, List.find?]
      by_cases isHash : name = "sha256"
      · subst name
        rw [hashAt]
        simp [expected, member, List.find?]
      by_cases isSize : name = "bytes"
      · subst name
        rw [sizeAt]
        simp [expected, member, List.find?]
      have absent : member (.obj members) name = none := by
        cases found : member (.obj members) name with
        | none => rfl
        | some child =>
          have present := member_some_mem members name child found
          have known := shape.2.1 (name, child) present
          simp only [required, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at known
          rcases known with same | same | same
          · exact False.elim (isKind same)
          · exact False.elim (isHash same)
          · exact False.elim (isSize same)
      rw [absent]
      have kindDifferent : ("kind" == name) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm isKind)
      have hashDifferent : ("sha256" == name) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm isHash)
      have sizeDifferent : ("bytes" == name) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm isSize)
      simp [expected, member, List.find?, kindDifferent, hashDifferent, sizeDifferent]
    refine ⟨⟨⟨hash⟩, size.toNat⟩, ?_, ?_⟩
    · rw [equality]
      have sizeAt' : (size.toNat : Int) = size := by omega
      simp [expected, refValue, jsonObject, RecordRef.erase, List.mergeSort, sizeAt']
    · change Hex 64 hash ∧ 1 ≤ size.toNat ∧ size.toNat ≤ maxNumber
      exact ⟨hashShape, by omega, by omega⟩

theorem current_generation (source : SourceRead) (current : Value)
    (accepted : CurrentRead source (.ok current)) :
    ∃ root : RecordRef .generation, field current "generation" = refValue root.erase ∧
      root.erase.Valid := by
  obtain ⟨ordered, shape⟩ : FvapiSpec.Json.keysAscend current = true ∧
      Denotes currentSchema current := by
    cases accepted with
    | bytes outcome =>
      cases outcome with
      | ok encoded => exact ⟨encoded.2.1.2.2.2, encoded.2.2.2⟩
  cases current with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj members =>
    obtain ⟨child, found, childShape⟩ := required_member shape.2.2
      (show required "generation" (refSchema .generation) ∈ _ by simp)
    obtain ⟨root, same, valid⟩ := reference_value .generation child childShape
      (member_keys_ascend (.obj members) child "generation" ordered found)
    refine ⟨root, ?_, valid⟩
    simpa only [field, found, Option.getD_some] using same

theorem run_after_success (hash : Hash) (limits : Limits) (observed : StartupObservations)
    (current : Value) (root : Fvapi.Store.SealedRoot) (reads : List ObjectKey)
    (before : observed.beforeRead = .ok ())
    (control : CurrentRead observed.current (.ok current))
    (after : Fvapi.Store.Startup.afterCurrent (C.hashBack hash)
      (FvapiSpec.StoreModel.fromLimits limits) current (C.observations observed).objects =
      (.ok root, reads.map FvapiSpec.Store.Formats.Convert.keyBack, true)) :
    run hash limits observed =
      (observed.adoption.map (fun _ => FvapiSpec.StoreModel.toState root.state),
        [.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++
          [.globalValidation, .adoption]) := by
  have beforeP : (C.observations observed).beforeRead = .ok () := by
    simp only [C.observations, before, Except.mapError]
  have decodedP : Fvapi.Store.startupCurrent (C.observations observed).current = .ok current :=
    current_success observed.current current control
  unfold run
  simp only [Fvapi.Store.startupObserved, beforeP, decodedP, after]
  cases adopted : observed.adoption with
  | error error =>
    simp only [C.observations, adopted, Except.mapError, C.result, Except.map, reduceIte,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, C.event, List.map_map, Function.comp_def,
      C.key, FvapiProof.Store.Formats.key_roundtrip_spec, C.error, C.errorBack,
      FvapiProof.Store.Formats.error_roundtrip_spec]
  | ok value =>
    cases value
    simp only [C.observations, adopted, Except.mapError, C.result, Except.map, reduceIte,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, C.event, List.map_map, Function.comp_def,
      C.key, FvapiProof.Store.Formats.key_roundtrip_spec]

#print axioms run_after_success
#print axioms member_some_mem
#print axioms member_keys_ascend
#print axioms required_member
#print axioms sorted_object_ext
#print axioms reference_value
#print axioms current_generation

end FvapiProof.Store.Startup
