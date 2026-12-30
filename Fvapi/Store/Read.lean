import Fvapi.Store.EntropyDemand
import Fvapi.Store.Members

namespace Fvapi.Store

open Fvapi.Json

structure ReadPin where
  id : String
  instanceId : String
  root : SealedRoot
  bytes : Nat

structure BoundCollection where
  context : CursorContext
  sourcePin : String
  root : SealedRoot
  members : Members
  /-- What a cursor over it keeps beside the pinned view, reserved per cursor. -/
  retained : Nat
  /-- The source pin's view charge (`ReadPin.bytes`), reserved again per cursor. -/
  pinned : Nat

structure ReadState where
  pins : List ReadPin := []
  released : List String := []
  cursors : List Cursor := []
  collections : List BoundCollection := []
  lastCollection : Nat := 0

/-- What a view holds once the store has moved on: a stored byte = its packed text + what the state
keeps of a record decoded (≤ 3 a byte; an object's names are one copy); an object = its map node,
address, array; an item of the state = its structure, logical binding, index entry. -/
private def viewCharge (root : SealedRoot) (bytes objects : Nat) : Nat :=
  512 + 4 * bytes + 256 * objects +
    256 * (root.state.entries.length + root.state.origins.length + root.state.revisions.length +
      root.state.audits.length + root.state.answers.length + root.state.authority.length)

def ReadState.usage (reads : ReadState) : Usage :=
  { cursorUsage reads.cursors with
    pinnedBytes := (cursorUsage reads.cursors).pinnedBytes + (reads.pins.map ReadPin.bytes).sum }

/-- A pin = the root's state + logical bindings over its live backing (the selected objects'
own bytes: no unselected byte, no copy); the writer-only `live` map + counts, `fresh` and
`frozenSelected` are projected out, the writer's sidecars too, but for the row index (a page of
rows). A retained view owns its immutable bytes and logical-reference wrappers; the charge
(`viewCharge` over the live totals) is independent of every configured limit. Store walks SW-K1:
the frozen pin rebuilt the selected map (`restrict`) and summed it (`selectedSize`) per bind, and
`readSelectedObject` scanned the selected list per read. -/
def bindPin (limits : Limits) (reads : ReadState) (instanceId id : String)
    (root : SealedRoot) : Except RuntimeError ReadState := do
  if ¬ Hex 32 id ∨ id ∈ reads.released ∨ reads.pins.any (fun pin => pin.id == id) then
    throw (.semantic .invalid)
  let bytes := viewCharge root root.live.bytes root.live.objects
  match reserve limits reads.usage { pinnedBytes := bytes } with
  | .error resource => throw (.busy (resourceName resource))
  | .ok _ =>
    let pinned := { root with
      data := root.data.over root.live.backing
      frozenSelected := []
      live := {}
      fresh := []
      gens := {}
      written := {}
      chunks := {}
      sizes := {}
      positions := {}
      points := {}
      basisIdx := {} }
    return { reads with pins := reads.pins ++ [⟨id, instanceId, pinned, bytes⟩] }

def readPin (reads : ReadState) (id : String) : Except RuntimeError ReadPin :=
  if id ∈ reads.released then .error .closed else
  match reads.pins.find? (fun pin => pin.id == id) with
  | none => .error (.semantic .invalid)
  | some pin => .ok pin

/-- `id`'s pin gone with its charge, nothing left to tell that it was there. -/
def ReadState.drop (reads : ReadState) (id : String) : ReadState :=
  { reads with pins := reads.pins.filter fun pin => pin.id != id }

def releasePin (reads : ReadState) (id : String) : Except RuntimeError ReadState := do
  let _ ← readPin reads id
  return { reads with
    pins := reads.pins.filter (fun pin => pin.id != id)
    released := reads.released ++ [id] }

/-- The live cursors with the collections that they read. -/
def ReadState.expire (reads : ReadState) (now : Nat) : ReadState :=
  let cursors := expireCursors now reads.cursors
  let named : Std.TreeSet String := cursors.foldl (fun named cursor =>
    named.insert cursor.context.collectionId) {}
  { reads with
    cursors := cursors
    collections := reads.collections.filter fun collection =>
      named.contains collection.context.collectionId }

def snapshotSummary (state : State) : Value := .object [
  ("store_id", .str state.store), ("generation", .int state.generation),
  ("last_operation", .int state.counters.operation), ("last_request", .int state.counters.request),
  ("last_answer", .int state.counters.answer), ("last_change_seq", .int state.counters.change),
  ("catalog_revision", .int state.counters.catalog)]

private def hexDigits : Nat → Nat → List Char
  | 0, _ => []
  | width + 1, n => hexDigits width (n / 16) ++
      [("0123456789abcdef".toList[n % 16]?).getD '0']

/-- `n` as an identifier of 32 digits. -/
def fixedHex (n : Nat) : String := String.ofList (hexDigits 32 n)

private def collectionName : Purpose → String
  | .catalog => "catalog" | .rows => "rows" | .answers => "answers"
  | .otherMatches => "other_matches" | .keyMatches => "key_matches" | .attempts => "attempts"

/-! ### Pages -/

/-- The page at `position` of `total` members, from `built` = the values that it can hold
(`Members.values`). `around` = the size of a page's text without its items, by its last item, their
number + whether more follow. -/
def pageOf (built : List (Value × Nat)) (position total limit budget : Nat)
    (around : Option Value → Nat → Bool → Nat) : Page :=
  let sizes := (built.map (·.2)).toArray
  let selected := page (built.map (·.1)) 0 limit budget fun items _ =>
    let count := items.length
    around items.getLast? count (decide (position + count < total)) + (sizes[count - 1]?).getD 0
  let next := position + selected.items.length
  ⟨selected.items, if next < total then some next else none, total⟩

/-- A page of a collection without cursors as its caller reads it: `count` items, at their end
`last`. -/
def plainPageValue (state : State) (caller collection : String) (filter : Value)
    (position total : Nat) (items : List Value) (last : Option Value) (count : Nat)
    (more : Bool) : Value :=
  if collection = "changes" then .object [
    ("snapshot", snapshotSummary state), ("collection", .str collection),
    ("caller", .str caller), ("filter", filter), ("rows", .arr items),
    ("last_seq", .int ((last.map fun value =>
      numberAt (field value "payload") "seq").getD (numberAt filter "since"))),
    ("more", .bool more)]
  else .object ([
    ("snapshot", snapshotSummary state), ("collection", .str collection),
    ("caller", .str caller), ("filter", filter), ("position", .int position),
    ("total", .int total), ("items", .arr items)] ++
    if more then [("next_position", .int (position + count))] else [])

/-- A page of a collection without cursors: its members are found anew each time. -/
def plainPage (hash : Hash) (root : SealedRoot) (data : CandidateData) (caller collection : String)
    (filter : Value) (owner : Option BlobRef) (position limit budget : Nat) :
    Except RuntimeError Value := do
  let members ← readMembers root data caller collection filter owner hash
  let total := members.size
  if position > total ∨ limit = 0 ∨ 1000 < limit ∨ budget = 0 then throw (.semantic .invalid)
  let built ← members.values root hash budget limit position 0
  let value := plainPageValue root.state caller collection filter position total
  let selected := pageOf built position total limit budget fun last count more =>
    printSize (value [] last count more)
  return value selected.items selected.items.getLast? selected.items.length selected.next.isSome

/-! One page in the pieces an owner of the read state needs apart (contract
`docs/contracts/U4B-native.md` R8): the work that grows with the collection asks nothing of the
state; what asks the state is short + draws nothing. -/

/-- The collection that a first page of `members` opens over `pin`. -/
def ReadPin.bound (pin : ReadPin) (caller : String) (purpose : Purpose) (filter : Value)
    (members : Members) (collectionId : Nat) : BoundCollection where
  context := {
    store := pin.root.state.store
    instanceId := pin.instanceId
    collectionId := fixedHex collectionId
    generation := pin.root.state.generation
    root := ⟨pin.root.reference.digest, pin.root.reference.bytes⟩
    caller, purpose
    consumingRoute := PurposeRoute purpose
    filters := filter
    resource := if purpose = .attempts then
      some (textAt filter "row", numberAt filter "revision") else none
    orderVersion := 1 }
  sourcePin := pin.id
  root := pin.root
  members
  retained := 512 + printSize filter + members.retained
  pinned := pin.bytes

/-- A page of `bound` as its caller reads it. -/
def cursorPageValue (bound : BoundCollection) (position : Nat)
    (items : List Value) (next : Option String) : Value := .object ([
  ("snapshot", snapshotSummary bound.root.state), ("instance_id", .str bound.context.instanceId),
  ("collection_id", .str bound.context.collectionId),
  ("collection", .str (collectionName bound.context.purpose)),
  ("caller", .str bound.context.caller), ("filter", bound.context.filters),
  ("position", .int position), ("total", .int bound.members.size), ("items", .arr items)] ++
  optionalValue "next_cursor" Value.str next)

/-- The page at `position`. -/
def BoundCollection.page (hash : Hash) (bound : BoundCollection) (position limit budget : Nat) :
    Except RuntimeError Page := do
  if limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ maxNumber < budget ∨
      bound.members.size < position then throw (.semantic .invalid)
  let built ← bound.members.values bound.root hash budget limit position 0
  let final := printSize (cursorPageValue bound position [] none)
  let open_ := printSize (cursorPageValue bound position []
    (some (String.ofList (List.replicate 32 '0'))))
  return pageOf built position bound.members.size limit budget fun _ _ more =>
    if more then open_ else final

/-- Every refusal of a cursor at `next` that its handle does not decide. -/
def ReadState.room (limits : Limits) (reads : ReadState) (bound : BoundCollection)
    (next now : Nat) : Except RuntimeError Unit :=
  if ¬ bound.context.Valid then .error (.semantic .invalid)
  else if maxNumber < now + limits.cursorLifetime then
    .error (.semantic (.overflow "cursor_expiry"))
  else
    let add : Usage :=
      { cursorCount := 1, cursorBytes := bound.retained, pinnedBytes := bound.pinned }
    match reserve limits reads.usage add with
    | .error resource => .error (.busy (resourceName resource))
    | .ok _ =>
      if maxNumber < next then .error (.semantic .invalid)
      else match reserve limits (cursorUsage reads.cursors) add with
        | .error resource => .error (.busy (resourceName resource))
        | .ok _ => .ok ()

/-- The cursor `handle` at `next`, its collection kept with it. -/
def ReadState.install (limits : Limits) (reads : ReadState) (bound : BoundCollection)
    (next now : Nat) (handle : String) : Except RuntimeError ReadState :=
  match installCursor reads.cursors
      ⟨handle, bound.context, next, now + limits.cursorLifetime, bound.retained, bound.pinned⟩ with
  | .error error => .error (pinError error)
  | .ok cursors => .ok { reads with
      cursors
      collections := if reads.collections.any (fun previous =>
          previous.context.collectionId == bound.context.collectionId) then reads.collections
        else reads.collections ++ [bound] }

private def emitBoundPage (hash : Hash) (limits : Limits) (reads : ReadState)
    (bound : BoundCollection) (position limit budget now : Nat) :
    EntropyDemand (Except RuntimeError (ReadState × Value)) := do
  match bound.page hash position limit budget with
  | .error error => return .error error
  | .ok selected =>
    match selected.next with
    | none => return .ok (reads, cursorPageValue bound position selected.items none)
    | some next =>
      if let .error error := reads.room limits bound next now then return .error error
      let (allocation, _) ← allocateDemand (reads.cursors.map Cursor.handle) 8
      let handle ← match allocation with
        | .error error => return .error (.semantic (allocationError error))
        | .ok handle => pure handle
      return (reads.install limits bound next now handle).map fun reads =>
        (reads, cursorPageValue bound position selected.items (some handle))

/-- The collection + the position that `handle` stands for. -/
def ReadState.resume (reads : ReadState) (instanceId handle caller collection : String)
    (filter : Value) (pin : Option String) (now : Nat) :
    Except RuntimeError (BoundCollection × Nat) := do
  let some purpose := purposeOfCollection collection | throw (.semantic .invalid)
  let some found := reads.cursors.find? (fun cursor => cursor.handle == handle) |
    throw (.semantic .invalid)
  let some bound := reads.collections.find? (fun bound =>
    bound.context.collectionId == found.context.collectionId) | throw (.semantic .invalid)
  if bound.context.instanceId ≠ instanceId ∨ bound.context.caller ≠ caller ∨
      bound.context.purpose ≠ purpose ∨ bound.context.filters ≠ filter ∨
      pin.any (fun source => source != bound.sourcePin) then throw (.semantic .invalid)
  match cursor reads.cursors now handle bound.context with
  | .invalid => throw (.semantic .invalid)
  | .valid position => return (bound, position)

def firstPage (hash : Hash) (limits : Limits) (reads : ReadState) (pin : ReadPin)
    (data : CandidateData) (caller collection : String) (filter : Value) (owner : Option BlobRef)
    (position limit budget now : Nat) :
    EntropyDemand (Except RuntimeError (ReadState × Value)) := do
  let some purpose := purposeOfCollection collection |
    return (plainPage hash pin.root data caller collection filter owner position limit
      budget).map fun value => (reads, value)
  let members ← match readMembers pin.root data caller collection filter owner hash with
    | .error error => return .error error
    | .ok members => pure members
  if position ≠ 0 then return .error (.semantic .invalid)
  let collectionId ← match counter reads.lastCollection 1 with
    | .error _ => return .error (.semantic (.overflow "collection_id"))
    | .ok value => pure value
  let result ← emitBoundPage hash limits reads
    (pin.bound caller purpose filter members collectionId) 0 limit budget now
  return result.map fun (reads, value) => ({ reads with lastCollection := collectionId }, value)

def continuePage (hash : Hash) (limits : Limits) (reads : ReadState)
    (instanceId handle caller collection : String) (filter : Value) (pin : Option String)
    (limit budget now : Nat) : EntropyDemand (Except RuntimeError (ReadState × Value)) := do
  match reads.resume instanceId handle caller collection filter pin now with
  | .error error => return .error error
  | .ok (bound, position) => emitBoundPage hash limits reads bound position limit budget now

/-- E-A8 membership is selected before acquiring/observing any source bytes: a pin's data holds
exactly the selected objects (`bindPin`). -/
def readSelectedObject (hash : Hash) (pin : ReadPin) (reference : ObjectRef) :
    Except RuntimeError Bytes := do
  (selectedReadPermissionBy pin.root.data.holds reference).mapError RuntimeError.ofDecision
  let source := pin.root.data.observe (objectKey reference)
  let _ ← (readObject hash reference source).mapError RuntimeError.object
  match source with
  | .bytes bytes => return bytes
  | _ => throw (.object (.corrupt .node))

end Fvapi.Store
