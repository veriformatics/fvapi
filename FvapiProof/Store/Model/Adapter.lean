import FvapiProof.Store.Model.Production
import FvapiProof.Store.Model.Page
import FvapiProof.Store.Model.Reservation
import FvapiProof.Store.Model.Cursor

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

theorem counterFieldExact (base : PureSurface) :
    ∀ old amount result, (bindModelFields base).counter old amount = result ↔
      CounterOutcome old amount result := counterExact

theorem reserveFieldExact (base : PureSurface) :
    ∀ limits used add result, (bindModelFields base).reserve limits used add = result ↔
      Reservation limits used add result := by
  intro limits used add result
  simpa only [bindModelFields, limitsSpecRoundTrip, usageSpecRoundTrip] using
    reservationExact (fromLimits limits) (fromUsage used) (fromUsage add) result

theorem pageFieldExact (base : PureSurface) :
    ∀ collection position limit budget encodedSize,
      position ≤ collection.length → 0 < limit → limit ≤ 1000 → 0 < budget →
      PageExact collection position limit budget encodedSize
        ((bindModelFields base).page collection position limit budget encodedSize) := pageExact

theorem cursorFieldExact (base : PureSurface) :
    ∀ table now handle context result, CursorTableValid table →
      ((bindModelFields base).cursor table now handle context = result ↔
        CursorDecision table now handle context result) := by
  intro table now handle context result valid
  have roundtrip : (table.map fromCursor).map toCursor = table := by
    clear valid
    induction table with
    | nil => rfl
    | cons head tail ih => simp only [List.map_cons, cursorSpecRoundTrip, ih]
  have mappedValid : CursorTableValid ((table.map fromCursor).map toCursor) := by
    rw [roundtrip]
    exact valid
  simpa only [bindModelFields, roundtrip, cursorContextSpecRoundTrip] using
    cursorExact (table.map fromCursor) now handle (fromCursorContext context) result mappedValid

end FvapiProof.Store.Model
