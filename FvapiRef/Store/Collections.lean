import FvapiRef.Store.ReadValues
import FvapiRef.Store.Startup
import FvapiRef.Store.Snapshot

namespace Fvapi.Store

open Fvapi.Json

def Query.Valid (query : Query) : Prop :=
  ScalarDenotes .token (.str query.caller) ∧ JsonValid query.filters ∧
    collectionFilterValid query.collection.name query.filters = true

instance queryValidDecidable (query : Query) : Decidable query.Valid := by
  unfold Query.Valid
  infer_instance

private def snapshotSource (snapshot : SnapshotData) : ObjectObservations := fun key =>
  let reference := match key.space with
    | .blob => ObjectRef.blob ⟨key.digest, 0⟩
    | .record => .record ⟨.generation, key.digest, 1⟩
  ((snapshot.world.bytes reference).map SourceRead.bytes).getD .missing

/-- Backing makes byte selection key-indexed; representation still requires real closure replay,
state equality and every authoritative address binding, not a trusted caller Boolean. -/
private def validatedSnapshot (hash : Hash) (limits : Limits) (snapshot : SnapshotData) :
    Except PinError SealedRoot := do
  if ¬ limits.Valid ∨ ¬ snapshot.root.erase.Valid ∨ maxNumber < snapshot.state.generation then
    throw .invalid
  let current := encodeCurrent (.object [("format", .str "fvapi.store.current.v1"),
    ("generation", refValue snapshot.root.erase), ("number", .int snapshot.state.generation)])
  let root ← match (startup hash limits current (snapshotSource snapshot)).1 with
    | .error _ => throw PinError.invalid
    | .ok root => pure root
  if snapshot.state ≠ root.state ∨
      ¬ (snapshot.state.authority.flatMap Event.roots).all (fun logical =>
        Decidable.decide (snapshot.address logical = root.data.address logical)) then
    throw .invalid
  return root

private def readError : RuntimeError → PinError
  | .semantic .missingEntry => .missingEntry
  | .semantic .missingRow => .missingRow
  | .closed => .closed
  | _ => .invalid

private def selectedSnapshot (hash : Hash) (limits : Limits) (snapshot : SnapshotData)
    (query : Query) : Except PinError SealedRoot := do
  if ¬ query.Valid then throw .invalid
  let root ← validatedSnapshot hash limits snapshot
  if let some error := collectionMissingTarget root.state query.caller query.collection.name
      query.filters then throw error
  return root

def readSnapshot (hash : Hash) (limits : Limits) (select : CollectionSelector)
    (snapshot : SnapshotData) (query : Query) : Except PinError (List Value) := do
  let root ← selectedSnapshot hash limits snapshot query
  let result := readCollectionWithSelector root query.caller query.collection.name query.filters
    select hash
  result.mapError readError

def pageSnapshot (hash : Hash) (limits : Limits) (select : CollectionSelector)
    (snapshot : SnapshotData) (query : Query) (position limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) : Except PinError Page := do
  let items ← readSnapshot hash limits select snapshot query
  if items.length < position ∨ limit = 0 ∨ 1000 < limit ∨ budget = 0 then throw .invalid
  return page items position limit budget encodedSize

def ContextBinds (context : CursorContext) (query : Query) (snapshot : SnapshotData) : Prop :=
  context.Valid ∧ context.store = snapshot.state.store ∧ context.instanceId = snapshot.instanceId ∧
  context.root = snapshot.root ∧ context.generation = snapshot.state.generation ∧
  context.caller = query.caller ∧ context.filters = query.filters ∧
  purposeOfCollection query.collection.name = some context.purpose

instance contextBindsDecidable (context : CursorContext) (query : Query)
    (snapshot : SnapshotData) : Decidable (ContextBinds context query snapshot) := by
  unfold ContextBinds
  infer_instance

def bindCollection (hash : Hash) (limits : Limits) (select : CollectionSelector) (used : Usage)
    (snapshot : SnapshotData) (context : CursorContext) (query : Query)
    (retained pinned : Nat) : Except PinError PinnedCollection := do
  if ¬ ContextBinds context query snapshot then throw .invalid
  let root ← selectedSnapshot hash limits snapshot query
  match reserve limits used ⟨0, 0, 0, 1, retained, pinned⟩ with
  | .error resource => throw (.busy resource)
  | .ok _ => pure ()
  let items ← (readCollectionWithSelector root query.caller query.collection.name query.filters
    select hash).mapError readError
  return ⟨context, query, some snapshot, items, retained, pinned⟩

def PinnedCollection.release (pin : PinnedCollection) : PinnedCollection :=
  { pin with data := none, items := [], retainedBytes := 0, pinnedBytes := 0 }

def readPinned (pin : PinnedCollection) : Except PinError (List Value) :=
  if pin.data.isNone then .error .closed else .ok pin.items

def pagePinned (pin : PinnedCollection) (table : List Cursor) (now : Nat)
    (handle : Option String) (limit budget : Nat) (encodedSize : List Value → Bool → Nat) :
    Except PinError Page := do
  if pin.data.isNone then throw .closed
  if limit = 0 ∨ 1000 < limit ∨ budget = 0 then throw .invalid
  let position ← match handle with
    | none => pure 0
    | some token => match cursor table now token pin.context with
      | .invalid => throw PinError.invalid
      | .valid position => pure position
  if pin.items.length < position then throw .invalid
  return page pin.items position limit budget encodedSize

def emitPage (limits : Limits) (pin : PinnedCollection) (table : List Cursor) (now : Nat)
    (handle : Option String) (limit budget : Nat) (encodedSize : List Value → Bool → Nat)
    (used : Usage) (retained pinned : Nat) (entropy : List Entropy) :
    Except PinError EmittedPage := do
  let selected ← pagePinned pin table now handle limit budget encodedSize
  let usage ← match reserve limits used ⟨0, 0, encodedSize selected.items selected.next.isSome,
      0, 0, 0⟩ with
    | .error resource => throw (.busy resource)
    | .ok usage => pure usage
  match selected.next with
  | none => return ⟨selected, none, table, entropy⟩
  | some position =>
    if pin.context.Valid ∧ position ≤ maxNumber ∧ maxNumber < now + limits.cursorLifetime then
      throw .overflow
    match reserve limits usage ⟨0, 0, 0, 1, retained, pinned⟩ with
    | .error resource => throw (.busy resource)
    | .ok _ => pure ()
    let (allocated, remaining) ← allocateCursor limits table now pin.context position
      retained pinned entropy
    let installed ← installCursor table allocated
    return ⟨selected, some allocated.handle, installed, remaining⟩

end Fvapi.Store
