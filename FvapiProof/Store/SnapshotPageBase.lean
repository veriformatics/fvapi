import FvapiProof.Store.SnapshotPure
import FvapiProof.Store.SnapshotAllocation

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.StoreModel

theorem pageUnique {collection : List Fvapi.Json.Value} {position limit budget : Nat}
    {size : List Fvapi.Json.Value → Bool → Nat} {first second : Page}
    (left : PageExact collection position limit budget size first)
    (right : PageExact collection position limit budget size second) : first = second := by
  obtain ⟨_, _, _, _, totalA, itemsA, limitA, lengthA, nextA, emptyA, nonemptyA⟩ := left
  obtain ⟨_, _, _, _, totalB, itemsB, limitB, lengthB, nextB, emptyB, nonemptyB⟩ := right
  have length : first.items.length = second.items.length := by
    by_cases empty : collection.drop position = []
    · have a := emptyA empty
      have b := emptyB empty
      omega
    · obtain ⟨positiveA, ruleA⟩ := nonemptyA empty
      obtain ⟨positiveB, ruleB⟩ := nonemptyB empty
      by_cases oversized : budget < size ((collection.drop position).take 1)
          (decide (1 < (collection.drop position).length))
      · simp only [ite_eq_left oversized] at ruleA ruleB
        omega
      · simp only [ite_eq_right oversized] at ruleA ruleB
        have fitA := ruleA.1
        have fitB := ruleB.1
        rw [itemsA] at fitA
        rw [itemsB] at fitB
        simp only [List.length_take, Nat.min_eq_left lengthA] at fitA
        simp only [List.length_take, Nat.min_eq_left lengthB] at fitB
        have noLess : ¬ first.items.length < second.items.length := by
          intro less
          have tooLarge := ruleA.2 second.items.length less limitB lengthB
          omega
        have noGreater : ¬ second.items.length < first.items.length := by
          intro less
          have tooLarge := ruleB.2 first.items.length less limitA lengthA
          omega
        omega
  have items : first.items = second.items := by rw [itemsA, itemsB, length]
  have next : first.next = second.next := by rw [nextA, nextB, length]
  have total : first.total = second.total := totalA.trans totalB.symm
  cases first
  cases second
  cases items
  cases next
  cases total
  rfl

theorem cursorDecisionUnique {table : List Cursor} {now : Nat} {handle : String}
    {context : CursorContext} {first second : CursorResult} (valid : CursorTableValid table)
    (left : CursorDecision table now handle context first)
    (right : CursorDecision table now handle context second) : first = second := by
  obtain ⟨_, _, unique⟩ := FvapiProof.Store.snapshotModelExact table now handle context valid
  exact (unique _ left).symm.trans (unique _ right)

theorem pinnedPageUnique {pin : PinnedCollection} {table : List Cursor} {now : Nat}
    {handle : Option String} {limit budget : Nat} {size : List Fvapi.Json.Value → Bool → Nat}
    {first second : Except PinError Page} (valid : CursorTableValid table)
    (left : PinnedPage pin table now handle limit budget size first)
    (right : PinnedPage pin table now handle limit budget size second) : first = second := by
  cases left <;> cases right <;> grind [cursorDecisionUnique, pageUnique, PageExact]

end FvapiProof.Store.Snapshot
