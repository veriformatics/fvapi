import FvapiProof.Store.Model.Authority

namespace FvapiProof.Store.Model.Authority

open FvapiSpec.Store Fvapi.Json

private theorem filterConstant {α : Type} (items : List α) (keep : Bool) :
    items.filter (fun _ => keep) = if keep then items else [] := by
  cases keep <;> induction items <;> simp_all

theorem extendFamilyProjection (state : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Value)) (deliveries : List Value)
    (descriptors : List AnyRecordRef) (family : Nat) (member : family ∈ List.range 8) :
    let next := extend state tag caller audits origins rows entries answers admissions deliveries
      descriptors
    (logicalRefs next).filter (fun ref => logicalFamily ref == family) =
      (logicalRefs state).filter (fun ref => logicalFamily ref == family) ++
      ((next.authority.drop state.authority.length).flatMap Event.roots).filter
        (fun ref => logicalFamily ref == family) := by
  change family ∈ [0, 1, 2, 3, 4, 5, 6, 7] at member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [logicalRefs, extend, logicalFamily, List.map_append, List.map_map, List.filter_append,
      List.filter_map, Function.comp_def, List.append_assoc, filterConstant]

private theorem countFamily (reference : LogicalRef) (items : List LogicalRef) :
    (items.filter (fun item => logicalFamily item == logicalFamily reference)).count reference =
      items.count reference := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    by_cases same : head = reference
    · subst head
      simp [ih]
    · by_cases family : logicalFamily head = logicalFamily reference <;> simp [family, same, ih]

theorem permOfFamilies (left right : List LogicalRef)
    (same : ∀ family ∈ List.range 8,
      left.filter (fun ref => logicalFamily ref == family) =
        right.filter (fun ref => logicalFamily ref == family)) : left.Perm right := by
  apply List.perm_iff_count.mpr
  intro reference
  have bound : logicalFamily reference < 8 := by cases reference <;> simp [logicalFamily]
  have equal := congrArg (List.count reference)
    (same (logicalFamily reference) (List.mem_range.mpr bound))
  simpa only [countFamily] using equal

theorem extendAuthorityFamilies {state : State} (authority : AuthorityExact state)
    (tag caller : String) (audits : List Audit) (origins : List Origin) (rows : List Row)
    (entries : List Entry) (answers : List Answer) (admissions : List (EntryId × Value))
    (deliveries : List Value) (descriptors : List AnyRecordRef) :
    let next := extend state tag caller audits origins rows entries answers admissions deliveries
      descriptors
    ∀ family ∈ List.range 8,
      (logicalRefs next).filter (fun ref => logicalFamily ref == family) =
        (next.authority.flatMap Event.roots).filter (fun ref => logicalFamily ref == family) := by
  intro next family member
  rw [extendFamilyProjection state tag caller audits origins rows entries answers admissions
    deliveries descriptors family member, authority.2.2.2.1 family member]
  simp [next, extend, List.filter_append]

theorem extendAuthorityExactOfFresh {state : State} (authority : AuthorityExact state)
    (tag caller : String) (audits : List Audit) (origins : List Origin) (rows : List Row)
    (entries : List Entry) (answers : List Answer) (admissions : List (EntryId × Value))
    (deliveries : List Value) (descriptors : List AnyRecordRef) :
    let next := extend state tag caller audits origins rows entries answers admissions deliveries
      descriptors
    (next.authority.flatMap Event.roots).Nodup →
    (∀ event ∈ next.authority.drop state.authority.length, event.Valid) → AuthorityExact next := by
  intro next distinct addedValid
  have families := extendAuthorityFamilies authority tag caller audits origins rows entries answers
    admissions deliveries descriptors
  rcases authority with ⟨ordinals, _, _, _, events, operation, request, answer, change, catalog⟩
  refine ⟨?_, distinct, permOfFamilies _ _ families, families, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [next, extend, ordinals, operation, List.range'_1_concat, Nat.add_comm]
  · intro event member
    change event ∈ state.authority ++ _ at member
    rcases List.mem_append.mp member with old | added
    · exact events event old
    · apply addedValid event
      simpa [next, extend] using added
  · simp [next, extend, operation]
  · simp [next, extend, request]
  · simp [next, extend, answer]
  · simp [next, extend, change]
  · simp [next, extend, catalog]

theorem issueAuthorityExact (state : State) (caller : String) (receipt : Value)
    (valid : state.Valid) (callerValid : ScalarDenotes .token (.str caller)) :
    AuthorityExact (extend state "issue-reference" caller [] [] [] [] [] [] [receipt] []) := by
  apply extendAuthorityExactOfFresh valid.2.2.1
  · have distinct : (state.authority.flatMap Event.roots ++
        [LogicalRef.delivery (state.counters.operation + 1)]).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨valid.2.2.1.2.1, by simp, ?_⟩
      intro old member fresh freshMember equal
      have selected : fresh = .delivery (state.counters.operation + 1) :=
        List.mem_singleton.mp freshMember
      exact deliveryRootFresh valid (selected ▸ equal ▸ member)
    simpa [extend] using distinct
  · intro event member
    have selected : event = ⟨state.counters.operation + 1, state.generation + 1,
        "issue-reference", caller, [.delivery (state.counters.operation + 1)]⟩ := by
      simpa [extend] using member
    subst event
    exact ⟨by simp, callerValid, rfl⟩

end FvapiProof.Store.Model.Authority
