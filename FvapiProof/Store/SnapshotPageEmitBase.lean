import FvapiProof.Store.SnapshotPageBounds

open private FvapiProof.Store.Model.reservationDeterministic
  from FvapiProof.Store.Model.Reservation

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store

theorem reservationUnique {limits : Limits} {used add : Usage} {first second : Except Resource
    Usage}
    (left : Reservation limits used add first) (right : Reservation limits used add second) :
    first = second := FvapiProof.Store.Model.reservationDeterministic left right

theorem cursorInstallUnique {table : List Cursor} {cursor : Cursor}
    {first second : Except PinError (List Cursor)} (left : CursorInstall table cursor first)
    (right : CursorInstall table cursor second) : first = second := by
  cases left <;> cases right <;> grind

theorem cursorAllocationOverflowOnly {limits : Limits} {table : List Cursor} {now : Nat}
    {context : CursorContext} {position retained pinned : Nat} {entropy : List Entropy}
    {result : Except PinError (Cursor × List Entropy)} (contextValid : context.Valid)
    (positionBound : position ≤ maxNumber) (overflow : maxNumber < now + limits.cursorLifetime)
    (relation : CursorAllocation limits table now context position retained pinned entropy result) :
    result = .error .overflow :=
  cursorAllocationUnique relation (CursorAllocation.overflow contextValid positionBound overflow)

theorem cursorAllocationFresh {limits : Limits} {table : List Cursor} {now : Nat}
    {context : CursorContext} {position retained pinned : Nat} {entropy remaining : List Entropy}
    {cursor : Cursor}
    (relation : CursorAllocation limits table now context position retained pinned entropy
      (.ok (cursor, remaining))) : cursor.handle ∉ table.map Cursor.handle := by
  cases relation with
  | ok _ _ _ _ allocated =>
    obtain ⟨_, _, _, fresh⟩ := FvapiProof.Store.allocationConsumes allocated
    exact (fresh _ rfl).2

theorem pinnedPageOkPresent {pin : PinnedCollection} {table : List Cursor} {now : Nat}
    {handle : Option String} {limit budget : Nat} {size : List Fvapi.Json.Value → Bool → Nat}
    {page : Page} (relation : PinnedPage pin table now handle limit budget size (.ok page)) :
    pin.data.isSome = true := by
  cases relation <;> assumption

theorem pageContinuationBound {collection : List Fvapi.Json.Value} {start limit budget : Nat}
    {size : List Fvapi.Json.Value → Bool → Nat} {page : Page} {position : Nat}
    (relation : PageExact collection start limit budget size page)
    (next : page.next = some position) : position ≤ collection.length := by
  obtain ⟨_, _, _, startBound, _, _, _, countBound, continuation, _, _⟩ := relation
  by_cases more : page.items.length < (collection.drop start).length
  · rw [ite_eq_left more] at continuation
    have same := Option.some.inj (next.symm.trans continuation)
    simp only [List.length_drop] at countBound
    omega
  · rw [ite_eq_right more] at continuation
    rw [continuation] at next
    cases next

theorem pinnedContinuationBound {pin : PinnedCollection} {table : List Cursor} {now : Nat}
    {handle : Option String} {limit budget : Nat} {size : List Fvapi.Json.Value → Bool → Nat}
    {page : Page} {position : Nat}
    (relation : PinnedPage pin table now handle limit budget size (.ok page))
    (next : page.next = some position) (bound : pin.items.length ≤ maxNumber) :
    position ≤ maxNumber := by
  cases relation with
  | first _ _ page => exact Nat.le_trans (pageContinuationBound page next) bound
  | continued _ _ _ page => exact Nat.le_trans (pageContinuationBound page next) bound

theorem emitPageUnique {limits : Limits} {pin : PinnedCollection} {table : List Cursor} {now : Nat}
    {handle : Option String} {limit budget : Nat} {size : List Fvapi.Json.Value → Bool → Nat}
    {used : Usage} {retained pinned : Nat} {entropy : List Entropy}
    {first second : Except PinError EmittedPage} (valid : CursorTableValid table)
    (left : EmitPage limits pin table now handle limit budget size used retained pinned entropy
      first)
    (right : EmitPage limits pin table now handle limit budget size used retained pinned entropy
      second) :
    first = second := by
  cases left <;> cases right <;>
    grind [pinnedPageUnique, reservationUnique, cursorAllocationUnique, cursorInstallUnique,
      cursorAllocationOverflowOnly]

end FvapiProof.Store.Snapshot
