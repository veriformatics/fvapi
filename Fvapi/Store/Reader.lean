import Fvapi.Store.Read

/-! What the readers of a running store do with what they share (contract
`docs/contracts/U4B-native.md` R8). A function here = one hold of the read lock, or the work between
two, which asks nothing of the shared state. `Engine.lean` brings the lock, the clock + the random
bytes; what a reader is told is decided here (claims: `FvapiSelf/StoreNative.lean`). -/
namespace Fvapi.Store

open Fvapi.Json

/-- What a page is asked for with. -/
structure PageQuery where
  caller : String
  collection : String
  filter : Value
  limit : Nat
  budget : Nat

/-- `expire`, which compares every collection with every cursor, only where one has expired. -/
def ReadState.at (reads : ReadState) (now : Nat) : ReadState :=
  if reads.cursors.all (now < ·.expires) then reads else reads.expire now

/-- A view of `root`, the `number`-th. -/
def ReadState.view (limits : Limits) (reads : ReadState) (instanceId : String) (number : Nat)
    (root : SealedRoot) : Except RuntimeError (ReadState × ReadPin) := do
  let id := fixedHex number
  let reads ← bindPin limits reads instanceId id root
  return (reads, ← readPin reads id)

/-- `position` = where a collection without cursors is read from (`changes` has its own filter for
that); `owner` = the stored members of a match collection. -/
def PageQuery.unfit (query : PageQuery) (position : Nat) (owner : Option BlobRef) : Bool :=
  let cursors := (purposeOfCollection query.collection).isSome
  maxNumber < query.budget || position ≠ 0 && (cursors || query.collection == "changes") ||
    owner.isSome && !["other_matches", "key_matches"].contains query.collection

/-- A page of a collection without cursors. -/
def ReadPin.list (hash : Hash) (pin : ReadPin) (query : PageQuery) (position : Nat)
    (owner : Option BlobRef) : Except RuntimeError Value :=
  if (purposeOfCollection query.collection).isSome || query.unfit position owner then
    .error (.semantic .invalid)
  else plainPage hash pin.root pin.root.data query.caller query.collection query.filter owner
    position query.limit query.budget

/-- The first page of a collection that cursors go through; its number comes when it is placed. -/
def ReadPin.first (hash : Hash) (pin : ReadPin) (query : PageQuery) (position : Nat)
    (owner : Option BlobRef) : Except RuntimeError (BoundCollection × Page) := do
  let some purpose := purposeOfCollection query.collection | throw (.semantic .invalid)
  if query.unfit position owner then throw (.semantic .invalid)
  let members ← readMembers pin.root pin.root.data query.caller query.collection query.filter owner
    hash
  let bound := pin.bound query.caller purpose query.filter members 1
  return (bound, ← bound.page hash 0 query.limit query.budget)

/-- A first page of a list that a lookup `found` over the view's root (U5). -/
def ReadPin.matched (hash : Hash) (pin : ReadPin) (query : PageQuery) (found : List EntryId) :
    Except RuntimeError (BoundCollection × Page) := do
  let some purpose := purposeOfCollection query.collection | throw (.semantic .invalid)
  let bound := pin.bound query.caller purpose query.filter (.matched found.toArray) 1
  return (bound, ← bound.page hash 0 query.limit query.budget)

/-- What the cursor `handle` goes through, where `route` goes on with it: the collection, its
filter. -/
def ReadState.about (reads : ReadState) (route handle : String) :
    Except RuntimeError (String × Value) := do
  let some found := reads.cursors.find? (·.handle == handle) | throw (.semantic .invalid)
  if found.context.consumingRoute ≠ route then throw (.semantic .invalid)
  return (collectionName found.context.purpose, found.context.filters)

/-- What a chosen page makes of the shared state: a first page's collection takes its number, a page
with more behind it its cursor, beside the one it continues: the first of the candidates `drawn`
that no live cursor has. `none`: all that is missing is one more; behind the eighth none is drawn.
-/
def ReadState.place (limits : Limits) (reads : ReadState) (continued : Option String)
    (bound : BoundCollection) (position : Nat) (selected : Page) (now : Nat)
    (drawn : List String) : Except RuntimeError (Option (ReadState × Value)) := do
  let (reads, bound) ← if continued.isSome then pure (reads, bound) else
    match counter reads.lastCollection 1 with
    | .error _ => throw (.semantic (.overflow "collection_id"))
    | .ok number => pure ({ reads with lastCollection := number }, { bound with
        context := { bound.context with collectionId := fixedHex number } })
  let some next := selected.next |
    return some (reads, cursorPageValue bound position selected.items none)
  -- One step at one time: the cursor it continues may have expired since, its handle drawn again.
  if let some held := continued then
    let .valid found := cursor reads.cursors now held bound.context | throw (.semantic .invalid)
    if found ≠ position then throw (.semantic .invalid)
  reads.room limits bound next now
  let some handle := drawn.find? fun handle => !reads.cursors.any (·.handle == handle) |
    if drawn.length < 8 then return none else throw (.semantic .collisionExhausted)
  let reads ← reads.install limits bound next now handle
  return some (reads, cursorPageValue bound position selected.items (some handle))

end Fvapi.Store
