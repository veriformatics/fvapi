import FvapiSpec.Store

namespace StoreExpiryOrder

open FvapiSpec.Store Fvapi.Json

theorem overflow_before_capacity (hash : Hash) (limits : Limits) (policy : CollectionPolicy)
    (pin : PinnedCollection) (table : List Cursor) (now : Nat) (handle : Option String)
    (limit budget : Nat) (size : List Value → Bool → Nat) (used usage : Usage)
    (retained pinned : Nat) (entropy : List Entropy) (page : Page) (position : Nat)
    (resource : Resource) (valid : pin.Valid hash limits policy)
    (selected : PinnedPage pin table now handle limit budget size (.ok page))
    (next : page.next = some position)
    (reply : Reservation limits used (replyCharge (size page.items true)) (.ok usage))
    (full : Reservation limits usage ⟨0, 0, 0, 1, retained, pinned⟩ (.error resource))
    (context : pin.context.Valid) (bounded : position ≤ maxNumber)
    (overflow : maxNumber < now + limits.cursorLifetime) :
    pin.Valid hash limits policy ∧
      Reservation limits usage ⟨0, 0, 0, 1, retained, pinned⟩ (.error resource) ∧
      EmitPage limits pin table now handle limit budget size used retained pinned entropy
        (.error .overflow) := by
  exact ⟨valid, full, EmitPage.cursorOverflow selected next reply context bounded overflow⟩

#print axioms overflow_before_capacity

end StoreExpiryOrder
