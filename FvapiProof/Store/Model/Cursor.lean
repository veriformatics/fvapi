import FvapiSpec.StoreModel
import FvapiProof.Store.Model.Basic

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

private theorem purposeInjective (first second : Fvapi.Store.Purpose) :
    toPurpose first = toPurpose second ↔ first = second := by
  constructor
  · intro equality
    have inverse := congrArg fromPurpose equality
    simpa only [purposeRoundTrip] using inverse
  · exact congrArg toPurpose

private theorem contextEquality (first second : Fvapi.Store.CursorContext) :
    ContextEqual (toCursorContext first) (toCursorContext second) ↔
      Fvapi.Store.ContextEqual first second := by
  rcases first with ⟨storeA, instanceA, collectionA, generationA, ⟨⟨hexA⟩, bytesA⟩,
    callerA, purposeA, routeA, filtersA, resourceA, orderA⟩
  rcases second with ⟨storeB, instanceB, collectionB, generationB, ⟨⟨hexB⟩, bytesB⟩,
    callerB, purposeB, routeB, filtersB, resourceB, orderB⟩
  simp [ContextEqual, Fvapi.Store.ContextEqual, toCursorContext, toRecordRef, toDigest,
    purposeInjective]
  repeat' intro
  constructor
  · intro equality
    cases equality
    exact ⟨rfl, rfl⟩
  · rintro ⟨hexEqual, bytesEqual⟩
    cases hexEqual
    cases bytesEqual
    rfl

private theorem mappedMember {table : List Fvapi.Store.Cursor} {cursor : Fvapi.Store.Cursor}
    (member : cursor ∈ table) : toCursor cursor ∈ table.map toCursor :=
  List.mem_map.mpr ⟨cursor, member, rfl⟩

private theorem cursorSound (table : List Fvapi.Store.Cursor) (now : Nat) (handle : String)
    (context : Fvapi.Store.CursorContext) (valid : CursorTableValid (table.map toCursor)) :
    CursorDecision (table.map toCursor) now handle (toCursorContext context)
      (cursor table now handle context) := by
  unfold cursor Fvapi.Store.cursor
  cases found : table.find? (fun cursor => cursor.handle == handle) with
  | none =>
    apply CursorDecision.invalid
    intro other member
    rcases List.mem_map.mp member with ⟨actual, actualMember, equality⟩
    subst other
    left
    change actual.handle ≠ handle
    have absent := List.find?_eq_none.mp found actual actualMember
    simpa only [beq_iff_eq] using absent
  | some selected =>
    have selectedMember := List.mem_of_find?_eq_some found
    have selectedHandle : selected.handle = handle := by
      simpa only [beq_iff_eq] using List.find?_some found
    by_cases matchesContext : Fvapi.Store.ContextEqual selected.context context ∧
        now < selected.expires
    · simp only [ite_eq_left matchesContext, toCursorResult]
      apply CursorDecision.valid (mappedMember selectedMember) selectedHandle
      · exact (contextEquality selected.context context).mpr matchesContext.1
      · exact matchesContext.2
    · simp only [ite_eq_right matchesContext, toCursorResult]
      apply CursorDecision.invalid
      intro other member
      rcases List.mem_map.mp member with ⟨actual, actualMember, equality⟩
      subst other
      by_cases sameHandle : actual.handle = handle
      · have sameCursor := FvapiProof.Store.uniqueHandle (table.map toCursor) valid.1
          (toCursor actual) (toCursor selected) (mappedMember actualMember)
          (mappedMember selectedMember) (sameHandle.trans selectedHandle.symm)
        have original := congrArg fromCursor sameCursor
        simp only [cursorRoundTrip] at original
        subst actual
        right
        by_cases sameContext : Fvapi.Store.ContextEqual selected.context context
        · right
          change selected.expires ≤ now
          have notLive : ¬ now < selected.expires := fun live => matchesContext ⟨sameContext, live⟩
          omega
        · left
          exact fun same => sameContext ((contextEquality selected.context context).mp same)
      · left
        exact sameHandle

theorem cursorExact :
  ∀ table now handle context result,
      FvapiSpec.Store.CursorTableValid (table.map FvapiSpec.StoreModel.toCursor) →
      (FvapiSpec.StoreModel.cursor table now handle context = result ↔
        FvapiSpec.Store.CursorDecision (table.map FvapiSpec.StoreModel.toCursor) now handle
          (FvapiSpec.StoreModel.toCursorContext context) result) := by
  intro table now handle context result valid
  constructor
  · intro equality
    rw [← equality]
    exact cursorSound table now handle context valid
  · intro relation
    rcases FvapiProof.Store.snapshotModelExact (table.map toCursor) now handle
        (toCursorContext context) valid with ⟨expected, _, unique⟩
    exact (unique _ (cursorSound table now handle context valid)).symm.trans (unique _ relation)

end FvapiProof.Store.Model
