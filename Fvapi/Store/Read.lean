import Fvapi.Store.CollectionTypes
import Fvapi.Store.EntropyDemand
import Fvapi.Store.RuntimeError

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
  items : List Value
  /-- The source pin's view charge (`ReadPin.bytes`), reserved again per cursor. -/
  pinned : Nat

structure ReadState where
  pins : List ReadPin := []
  released : List String := []
  cursors : List Cursor := []
  collections : List BoundCollection := []
  lastCollection : Nat := 0

private def viewCharge (root : SealedRoot) (bytes objects : Nat) : Nat :=
  512 + 32 * bytes + 128 * objects +
    256 * (root.state.entries.length + root.state.origins.length + root.state.revisions.length +
      root.state.audits.length + root.state.answers.length + root.state.authority.length)

def ReadState.usage (reads : ReadState) : Usage :=
  { cursorUsage reads.cursors with
    pinnedBytes := (cursorUsage reads.cursors).pinnedBytes + (reads.pins.map ReadPin.bytes).sum }

def resourceName : Resource → String
  | .commands => "queue_commands" | .retainedBytes => "queue_retained_bytes"
  | .replyBytes => "queue_reply_bytes" | .cursorHandles => "cursor_handles"
  | .cursorBytes => "cursor_bytes" | .pinnedBytes => "pinned_bytes"

def pinError : PinError → RuntimeError
  | .invalid => .semantic .invalid | .closed => .closed
  | .missingEntry => .semantic .missingEntry | .missingRow => .semantic .missingRow
  | .overflow => .semantic (.overflow "cursor_expiry")
  | .entropyUnavailable => .semantic .entropyUnavailable
  | .collisionExhausted => .semantic .collisionExhausted
  | .busy resource => .busy (resourceName resource)

/-- A pin = the root's state + logical bindings over its live backing (the selected objects'
own bytes: no unselected byte, no copy); the writer-only `live` map + counts, `fresh` and
`frozenSelected` are projected out. A retained view owns its immutable bytes and logical-reference
wrappers; the charge (`viewCharge` over the live totals) is independent of every configured
limit. Store walks SW-K1: the frozen pin rebuilt the selected map (`restrict`) and summed it
(`selectedSize`) per bind, and `readSelectedObject` scanned the selected list per read. -/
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
      rows := {}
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

def ReadState.expire (reads : ReadState) (now : Nat) : ReadState :=
  let cursors := expireCursors now reads.cursors
  { reads with
    cursors := cursors
    collections := reads.collections.filter fun collection => cursors.any fun cursor =>
      cursor.context.collectionId == collection.context.collectionId }

def snapshotSummary (state : State) : Value := .object [
  ("store_id", .str state.store), ("generation", .int state.generation),
  ("last_operation", .int state.counters.operation), ("last_request", .int state.counters.request),
  ("last_answer", .int state.counters.answer), ("last_change_seq", .int state.counters.change),
  ("catalog_revision", .int state.counters.catalog)]

def recordSnapshot (data : CandidateData) (reference : AnyRecordRef) (hash : Hash := sha256) :
    Except RuntimeError Value :=
  match readObject hash (.record reference) (data.observe (objectKey (.record reference))) with
  | .error error => .error (.object error)
  | .ok (.record _ payload) => .ok (.object [("record", refValue reference), ("payload", payload)])
  | .ok (.blob _) => .error (.object (.corrupt .graph))

private def logicalSnapshot (root : SealedRoot) (logical : LogicalRef) (hash : Hash := sha256) :
    Except RuntimeError Value := recordSnapshot root.data (root.data.address logical) hash

private def rowSnapshot (root : SealedRoot) (row : Row) (hash : Hash := sha256) :
    Except RuntimeError Value := logicalSnapshot root (.row row.caller row.id row.revision) hash

def purposeOfCollection : String → Option Purpose
  | "catalog" => some .catalog | "rows" => some .rows | "answers" => some .answers
  | "other_matches" => some .otherMatches | "key_matches" => some .keyMatches
  | "attempts" => some .attempts | _ => none

def internalKind : String → Option IndexKind
  | "entries" => some .entries | "entry-heads" => some .entryHeads | "spec" => some .spec
  | "digest" => some .digest | "subject" => some .subject | "rows_index" => some .rows
  | "open-miss" => some .openMiss | "idempotency" => some .idempotency | _ => none

def collectionFilterSchema (collection : String) : Option Schema :=
  match purposeOfCollection collection with
  | some purpose => some (purposeFilterSchema purpose)
  | none => match collection with
    | "entries" => some (.record [optional "id" (atom .ident),
        optional "revision" (atom .positive)])
    | "entry-heads" => some (.record [optional "id" (atom .ident)])
    | "spec" => some (.record [required "spec_id" (atom .ident)])
    | "digest" => some (.record [required "statement_digest" (atom .digest)])
    | "subject" => some (.record [required "artifact_sha256" (atom .sha256)])
    | "rows_index" | "requests" => some (.record [])
    | "open-miss" => some (.record [required "keys" keysSchema])
    | "idempotency" => some (.record [required "key" (atom .token)])
    | "changes" => some (.record [required "since" (atom .number)])
    | _ => none

def collectionNames : List String := ["entries", "entry-heads", "spec", "digest", "subject",
  "rows_index", "open-miss", "idempotency", "requests", "changes", "catalog", "rows", "answers",
  "attempts", "other_matches", "key_matches"]

def collectionFilterValid (collection : String) (filter : Value) : Bool :=
  (collectionFilterSchema collection).any fun schema =>
    decide (Denotes schema filter) &&
    (if collection ∈ ["open-miss", "other_matches", "key_matches"] then
      decide (KeysNonempty (field filter "keys")) &&
      (collection != "key_matches" || present (field filter "keys") (textAt filter "key_name"))
    else true)

private def optionalEqual (filter : Value) (key : String) (actual : Value) : Bool :=
  match member filter key with | none => true | some expected => decide (actual = expected)

private def matchesIndex (caller : String) (filter : Value) : IndexItem → Bool
  | .entry entry => optionalEqual filter "id" (.str entry.id) &&
      optionalEqual filter "revision" (.int entry.revision)
  | .entryHead entry => optionalEqual filter "id" (.str entry.id)
  | .spec key _ => key == textAt filter "spec_id"
  | .digest key _ => key == textAt filter "statement_digest"
  | .subject key _ => key == textAt filter "artifact_sha256"
  | .row owner _ _ => owner == caller
  | .openMiss owner keys _ _ => owner == caller && decide (keysValue keys = field filter "keys")
  | .idempotency owner key _ => owner == caller && key == textAt filter "key"

private def entryId (value : Value) : EntryId :=
  ⟨textAt value "id", numberAt value "revision"⟩

private def matchCollection (root : SealedRoot) (data : CandidateData) (caller collection : String)
    (filter : Value) (owner : Option BlobRef) (hash : Hash := sha256) :
    Except RuntimeError (List Value) := do
  if collection = "other_matches" ∧ (entryAt root.state (entryId (field filter "hit"))).isNone then
    throw (.semantic .missingEntry)
  let some owner := owner | throw (.semantic .invalid)
  let raw ← match readObject hash (.blob owner) (data.observe (objectKey (.blob owner))) with
    | .error error => throw (.object error)
    | .ok (.blob bytes) => pure bytes
    | _ => throw (.semantic .invalid)
  let value ← match Fvapi.Json.decode raw with
    | .ok value => pure value
    | .error _ => throw (.semantic .invalid)
  let some filterSchema := collectionFilterSchema collection | throw (.semantic .invalid)
  let schema := Schema.record [required "format" (literal "fvapi.dev.collection.v1"),
    required "version" (atom (.integer 1 1)), required "collection" (literal collection),
    required "caller_id" (atom .token), required "filter" filterSchema,
    required "members" (.array 0 maxNumber entrySchema)]
  if ¬ Denotes schema value ∨ Fvapi.Json.print value ≠ raw ∨
      textAt value "caller_id" ≠ caller ∨ field value "filter" ≠ filter then
    throw (.semantic .invalid)
  let members := (arrayAt value "members").map entryId
  if ¬ members.Nodup then throw (.semantic .invalid)
  let keys := field filter "keys"
  for identity in members do
    let some entry := entryAt root.state identity | throw (.semantic .invalid)
    if collection = "other_matches" then
      if identity = entryId (field filter "hit") ∨
          ¬ keyMatches ⟨(member keys "spec_id").bind Value.asStr?,
            (member keys "artifact_sha256").bind Value.asStr?,
            (member keys "statement_digest").bind Value.asStr?⟩ entry then
        throw (.semantic .invalid)
    else
      let key := textAt filter "key_name"
      let selected := Value.object [(key, field keys key)]
      if ¬ keyMatches ⟨(member selected "spec_id").bind Value.asStr?,
          (member selected "artifact_sha256").bind Value.asStr?,
          (member selected "statement_digest").bind Value.asStr?⟩ entry then
        throw (.semantic .invalid)
  return members.map entryValue

private def selectedRows (state : State) (caller : String) (filter : Value) : List Row :=
  (currentRows state).filter fun row => row.caller == caller &&
    optionalEqual filter "state" (.str (rowStateName row.state))

def structuralCollectionSelector : CollectionSelector where
  rows := fun state caller filter =>
    (selectedRows state caller filter).mergeSort (fun first second => first.id ≤ second.id)
  catalog := fun state _ => (index state .entryHeads).filterMap fun item => match item with
    | .entryHead identity => some identity | _ => none
  otherMatches := fun _ _ _ _ => []
  keyMatches := fun _ _ _ _ => []

def collectionMissingTarget (state : State) (caller collection : String) (filter : Value) :
    Option PinError :=
  if collection = "attempts" then
    if state.revisions.any (fun row => row.caller == caller && row.id == textAt filter "row" &&
        row.revision == numberAt filter "revision") then none else some .missingRow
  else if collection ∈ ["entries", "entry-heads"] ∧ present filter "id" then
    if state.entries.any (fun entry => entry.identity.id == textAt filter "id" &&
        (!present filter "revision" || entry.identity.revision == numberAt filter "revision"))
      then none else some .missingEntry
  else if collection = "other_matches" ∧ (entryAt state (entryId (field filter "hit"))).isNone then
    some .missingEntry
  else none

private def knownMembers (state : State) (members : List EntryId) : Bool :=
  decide members.Nodup && members.all (fun identity => (entryAt state identity).isSome)

/-- Every callable surface shares these store guards; only owner ordering/membership is supplied. -/
def readCollectionWithSelector (root : SealedRoot) (caller collection : String) (filter : Value)
    (select : CollectionSelector) (hash : Hash := sha256) : Except RuntimeError (List Value) := do
  if ¬ ScalarDenotes .token (.str caller) ∨ ¬ collectionFilterValid collection filter ∨
      ¬ JsonValid filter then throw (.semantic .invalid)
  if let some error := collectionMissingTarget root.state caller collection filter then
    throw (pinError error)
  if let some kind := internalKind collection then
    let items := (index root.state kind).filter (matchesIndex caller filter)
    return items.map (indexItemValue root.data.address)
  return ← match collection with
  | "requests" =>
    (root.state.audits.filter fun audit => audit.context.actor.caller == caller).mapM
      (fun audit => logicalSnapshot root (.audit audit.ordinal) hash)
  | "catalog" =>
    let members := select.catalog root.state caller
    if ¬ knownMembers root.state members then throw (.semantic .invalid)
    members.mapM fun identity => logicalSnapshot root (.entry identity) hash
  | "rows" =>
    let rows := select.rows root.state caller filter
    let expected := selectedRows root.state caller filter
    if ¬ rows.Nodup ∨ ¬ rows.all (fun row => row ∈ expected) ∨
        ¬ expected.all (fun row => row ∈ rows) then throw (.semantic .invalid)
    rows.mapM fun row => rowSnapshot root row hash
  | "answers" =>
    (root.state.answers.filter fun answer => answer.caller == caller).mapM
      (fun answer => logicalSnapshot root (.answer answer.caller answer.id) hash)
  | "changes" =>
    (root.state.revisions.filter fun row => row.caller == caller &&
      numberAt filter "since" < row.seq).mapM fun row => rowSnapshot root row hash
  | "attempts" =>
    let some row := root.state.revisions.find? (fun row => row.caller == caller &&
      row.id == textAt filter "row" && row.revision == numberAt filter "revision") |
      throw (.semantic .missingRow)
    let snapshot ← rowSnapshot root row hash
    let some records := historyItems? root.state root.data.world
      (field (field snapshot "payload") "attempts") (.attempts caller row.id) |
      throw (.object (.corrupt .graph))
    let latest := (row.attempts.filter fun attempt =>
      latestAttempt row.attempts attempt.number == some attempt).mergeSort
        (fun a b => b.number ≤ a.number)
    latest.mapM fun attempt => do
      let some reference := records.find? (fun reference =>
        match objectRefOf reference with
        | some (.record reference) => match root.data.world.records reference with
          | some payload => numberAt payload "event" == attempt.event
          | _ => false
        | _ => false) | throw (.object (.corrupt .graph))
      let some (.record reference) := objectRefOf reference |
        throw (.object (.corrupt .graph))
      recordSnapshot root.data reference hash
  | "other_matches" | "key_matches" =>
    let keys : Keys := ⟨(member (field filter "keys") "spec_id").bind Value.asStr?,
      (member (field filter "keys") "artifact_sha256").bind Value.asStr?,
      (member (field filter "keys") "statement_digest").bind Value.asStr?⟩
    let members := if collection = "other_matches" then
        select.otherMatches root.state caller keys (entryId (field filter "hit"))
      else select.keyMatches root.state caller keys (textAt filter "key_name")
    if ¬ knownMembers root.state members then throw (.semantic .invalid)
    return members.map entryValue
  | _ => throw (.semantic .invalid)

def descriptorCollectionSelector (source : State) (caller collection : String) (filter : Value)
    (members : List EntryId) : CollectionSelector := {
  structuralCollectionSelector with
  otherMatches := fun state owner keys hit =>
    if state = source ∧ owner = caller ∧ collection = "other_matches" ∧
        keysValue keys = field filter "keys" ∧ entryValue hit = field filter "hit" then members
    else []
  keyMatches := fun state owner keys name =>
    if state = source ∧ owner = caller ∧ collection = "key_matches" ∧
        keysValue keys = field filter "keys" ∧ name = textAt filter "key_name" then members
    else [] }

def readCollection (root : SealedRoot) (data : CandidateData) (caller collection : String)
    (filter : Value) (owner : Option BlobRef) (hash : Hash := sha256) :
    Except RuntimeError (List Value) := do
  if ¬ ScalarDenotes .token (.str caller) ∨ ¬ collectionFilterValid collection filter ∨
      ¬ JsonValid filter then throw (.semantic .invalid)
  let select ← if collection ∈ ["other_matches", "key_matches"] then do
      let values ← matchCollection root data caller collection filter owner hash
      pure (descriptorCollectionSelector root.state caller collection filter (values.map entryId))
    else pure structuralCollectionSelector
  readCollectionWithSelector root caller collection filter select hash

private def hexDigits : Nat → Nat → List Char
  | 0, _ => []
  | width + 1, n => hexDigits width (n / 16) ++
      [("0123456789abcdef".toList[n % 16]?).getD '0']

/-- `n` as an identifier of 32 digits. -/
def fixedHex (n : Nat) : String := String.ofList (hexDigits 32 n)

private def collectionName : Purpose → String
  | .catalog => "catalog" | .rows => "rows" | .answers => "answers"
  | .otherMatches => "other_matches" | .keyMatches => "key_matches" | .attempts => "attempts"

/-- A page of `bound` as its caller reads it. -/
def cursorPageValue (bound : BoundCollection) (position : Nat)
    (items : List Value) (next : Option String) : Value := .object ([
  ("snapshot", snapshotSummary bound.root.state), ("instance_id", .str bound.context.instanceId),
  ("collection_id", .str bound.context.collectionId),
  ("collection", .str (collectionName bound.context.purpose)),
  ("caller", .str bound.context.caller), ("filter", bound.context.filters),
  ("position", .int position), ("total", .int bound.items.length), ("items", .arr items)] ++
  optionalValue "next_cursor" Value.str next)

structure PageFailure where
  error : RuntimeError
  remaining : List Entropy

private def emitBoundPage (limits : Limits) (reads : ReadState) (bound : BoundCollection)
    (position limit budget now : Nat) (entropy : List Entropy) :
    Except PageFailure (ReadState × Value × List Entropy) := do
  if limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ maxNumber < budget ∨
      bound.items.length < position then throw ⟨.semantic .invalid, entropy⟩
  let selected := page bound.items position limit budget (fun items more =>
    (Fvapi.Json.print (cursorPageValue bound position items
      (if more then some (String.ofList (List.replicate 32 '0')) else none))).size)
  match selected.next with
  | none => return (reads, cursorPageValue bound position selected.items none, entropy)
  | some next =>
    if ¬ bound.context.Valid then throw ⟨.semantic .invalid, entropy⟩
    if maxNumber < now + limits.cursorLifetime then
      throw ⟨.semantic (.overflow "cursor_expiry"), entropy⟩
    let retained := 512 + (Fvapi.Json.print bound.context.filters).size +
      (Fvapi.Json.print (.arr bound.items)).size
    let pinned := bound.pinned
    let add : Usage := { cursorCount := 1, cursorBytes := retained, pinnedBytes := pinned }
    match reserve limits reads.usage add with
    | .error resource => throw ⟨.busy (resourceName resource), entropy⟩
    | .ok _ => pure ()
    let (allocation, remaining) := allocateCursorTrace limits reads.cursors now bound.context
      next retained pinned entropy
    let cursor ← allocation.mapError fun error => PageFailure.mk (pinError error) remaining
    let cursors ← (installCursor reads.cursors cursor).mapError fun error =>
      PageFailure.mk (pinError error) remaining
    let collections := if reads.collections.any (fun previous =>
        previous.context.collectionId == bound.context.collectionId) then reads.collections
      else reads.collections ++ [bound]
    return ({ reads with cursors, collections },
      cursorPageValue bound position selected.items (some cursor.handle), remaining)

def firstPageTrace (limits : Limits) (reads : ReadState) (pin : ReadPin) (data : CandidateData)
    (caller collection : String) (filter : Value) (owner : Option BlobRef)
    (position limit budget now : Nat) (entropy : List Entropy) :
    Except PageFailure (ReadState × Value × List Entropy) := do
  let items ← (readCollection pin.root data caller collection filter owner).mapError fun error =>
    PageFailure.mk error entropy
  if let some purpose := purposeOfCollection collection then
    if position ≠ 0 then throw ⟨.semantic .invalid, entropy⟩
    let collectionId ← match counter reads.lastCollection 1 with
      | .error _ => throw ⟨.semantic (.overflow "collection_id"), entropy⟩
      | .ok value => pure value
    let resource := if purpose = .attempts then
      some (textAt filter "row", numberAt filter "revision") else none
    let context : CursorContext := ⟨pin.root.state.store, pin.instanceId,
      fixedHex collectionId, pin.root.state.generation,
      ⟨pin.root.reference.digest, pin.root.reference.bytes⟩, caller, purpose,
      PurposeRoute purpose, filter, resource, 1⟩
    let (reads, result, remaining) ← emitBoundPage limits reads
      ⟨context, pin.id, pin.root, items, pin.bytes⟩ 0 limit budget now entropy
    return ({ reads with lastCollection := collectionId }, result, remaining)
  if position > items.length ∨ limit = 0 ∨ 1000 < limit ∨ budget = 0 then
    throw ⟨.semantic .invalid, entropy⟩
  let wrapper := fun (selected : List Value) (more : Bool) =>
    if collection = "changes" then .object [
      ("snapshot", snapshotSummary pin.root.state), ("collection", .str collection),
      ("caller", .str caller), ("filter", filter), ("rows", .arr selected),
      ("last_seq", .int ((selected.getLast?.map fun value =>
        numberAt (field value "payload") "seq").getD (numberAt filter "since"))),
      ("more", .bool more)]
    else .object ([
      ("snapshot", snapshotSummary pin.root.state), ("collection", .str collection),
      ("caller", .str caller), ("filter", filter), ("position", .int position),
      ("total", .int items.length), ("items", .arr selected)] ++
      if more then [("next_position", .int (position + selected.length))] else [])
  let selected := page items position limit budget (fun items more =>
    (Fvapi.Json.print (wrapper items more)).size)
  return (reads, wrapper selected.items selected.next.isSome, entropy)

def firstPage (limits : Limits) (reads : ReadState) (pin : ReadPin) (data : CandidateData)
    (caller collection : String) (filter : Value) (owner : Option BlobRef)
    (position limit budget now : Nat) (entropy : List Entropy) :
    Except RuntimeError (ReadState × Value × List Entropy) :=
  (firstPageTrace limits reads pin data caller collection filter owner position limit budget now
    entropy).mapError PageFailure.error

def continuePageTrace (limits : Limits) (reads : ReadState)
    (instanceId handle caller collection : String)
    (filter : Value) (pin : Option String) (limit budget now : Nat) (entropy : List Entropy) :
    Except PageFailure (ReadState × Value × List Entropy) := do
  let some purpose := purposeOfCollection collection | throw ⟨.semantic .invalid, entropy⟩
  let some found := reads.cursors.find? (fun cursor => cursor.handle == handle) |
    throw ⟨.semantic .invalid, entropy⟩
  let some bound := reads.collections.find? (fun bound =>
    bound.context.collectionId == found.context.collectionId) | throw ⟨.semantic .invalid, entropy⟩
  if bound.context.instanceId ≠ instanceId ∨ bound.context.caller ≠ caller ∨
      bound.context.purpose ≠ purpose ∨ bound.context.filters ≠ filter ∨
      pin.any (fun source => source != bound.sourcePin) then throw ⟨.semantic .invalid, entropy⟩
  match cursor reads.cursors now handle bound.context with
  | .invalid => throw ⟨.semantic .invalid, entropy⟩
  | .valid position => emitBoundPage limits reads bound position limit budget now entropy

def continuePage (limits : Limits) (reads : ReadState)
    (instanceId handle caller collection : String)
    (filter : Value) (pin : Option String) (limit budget now : Nat) (entropy : List Entropy) :
    Except RuntimeError (ReadState × Value × List Entropy) :=
  (continuePageTrace limits reads instanceId handle caller collection filter pin limit budget now
    entropy).mapError PageFailure.error

/-! One page in the pieces an owner of the read state needs apart (contract
`docs/contracts/U4B-native.md` R8): the work that grows with the collection asks nothing of the
state; what asks the state is short + draws nothing. -/

/-- The page at `position`. -/
def BoundCollection.page (bound : BoundCollection) (position limit budget : Nat) :
    Except RuntimeError Page :=
  if limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ maxNumber < budget ∨
      bound.items.length < position then .error (.semantic .invalid)
  else .ok (Fvapi.Store.page bound.items position limit budget (fun items more =>
    (Fvapi.Json.print (cursorPageValue bound position items
      (if more then some (String.ofList (List.replicate 32 '0')) else none))).size))

/-- What one cursor over the collection retains beside its pinned view. -/
def BoundCollection.retained (bound : BoundCollection) : Nat :=
  512 + (Fvapi.Json.print bound.context.filters).size +
    (Fvapi.Json.print (.arr bound.items)).size

/-- Every refusal of a cursor at `next` that its handle does not decide. -/
def ReadState.room (limits : Limits) (reads : ReadState) (bound : BoundCollection)
    (next now retained : Nat) : Except RuntimeError Unit :=
  if ¬ bound.context.Valid then .error (.semantic .invalid)
  else if maxNumber < now + limits.cursorLifetime then
    .error (.semantic (.overflow "cursor_expiry"))
  else
    let add : Usage :=
      { cursorCount := 1, cursorBytes := retained, pinnedBytes := bound.pinned }
    match reserve limits reads.usage add with
    | .error resource => .error (.busy (resourceName resource))
    | .ok _ =>
      if maxNumber < next then .error (.semantic .invalid)
      else match reserve limits (cursorUsage reads.cursors) add with
        | .error resource => .error (.busy (resourceName resource))
        | .ok _ => .ok ()

/-- The cursor `handle` at `next`, its collection kept with it. -/
def ReadState.install (limits : Limits) (reads : ReadState) (bound : BoundCollection)
    (next now retained : Nat) (handle : String) : Except RuntimeError ReadState :=
  match installCursor reads.cursors
      ⟨handle, bound.context, next, now + limits.cursorLifetime, retained, bound.pinned⟩ with
  | .error error => .error (pinError error)
  | .ok cursors => .ok { reads with
      cursors
      collections := if reads.collections.any (fun previous =>
          previous.context.collectionId == bound.context.collectionId) then reads.collections
        else reads.collections ++ [bound] }

private def emitBoundPageDemand (limits : Limits) (reads : ReadState) (bound : BoundCollection)
    (position limit budget now : Nat) :
    EntropyDemand (Except RuntimeError (ReadState × Value)) := do
  match bound.page position limit budget with
  | .error error => return .error error
  | .ok selected =>
    match selected.next with
    | none => return .ok (reads, cursorPageValue bound position selected.items none)
    | some next =>
      let retained := bound.retained
      if let .error error := reads.room limits bound next now retained then return .error error
      let (allocation, _) ← allocateDemand (reads.cursors.map Cursor.handle) 8
      let handle ← match allocation with
        | .error error => return .error (.semantic (allocationError error))
        | .ok handle => pure handle
      return (reads.install limits bound next now retained handle).map fun reads =>
        (reads, cursorPageValue bound position selected.items (some handle))

/-- The collection a first page of `items` opens over `pin`. -/
def ReadPin.bound (pin : ReadPin) (caller : String) (purpose : Purpose) (filter : Value)
    (items : List Value) (collectionId : Nat) : BoundCollection :=
  let resource := if purpose = .attempts then
    some (textAt filter "row", numberAt filter "revision") else none
  ⟨⟨pin.root.state.store, pin.instanceId, fixedHex collectionId, pin.root.state.generation,
    ⟨pin.root.reference.digest, pin.root.reference.bytes⟩, caller, purpose, PurposeRoute purpose,
    filter, resource, 1⟩, pin.id, pin.root, items, pin.bytes⟩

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

def firstPageDemand (limits : Limits) (reads : ReadState) (pin : ReadPin) (data : CandidateData)
    (caller collection : String) (filter : Value) (owner : Option BlobRef)
    (position limit budget now : Nat) :
    EntropyDemand (Except RuntimeError (ReadState × Value)) := do
  let some purpose := purposeOfCollection collection |
    return ((firstPageTrace limits reads pin data caller collection filter owner position limit
      budget now []).map (fun (reads, value, _) => (reads, value))).mapError PageFailure.error
  let items ← match readCollection pin.root data caller collection filter owner with
    | .error error => return .error error
    | .ok items => pure items
  if position ≠ 0 then return .error (.semantic .invalid)
  let collectionId ← match counter reads.lastCollection 1 with
    | .error _ => return .error (.semantic (.overflow "collection_id"))
    | .ok value => pure value
  let result ← emitBoundPageDemand limits reads
    (pin.bound caller purpose filter items collectionId) 0 limit budget now
  return result.map fun (reads, value) => ({ reads with lastCollection := collectionId }, value)

def continuePageDemand (limits : Limits) (reads : ReadState)
    (instanceId handle caller collection : String) (filter : Value) (pin : Option String)
    (limit budget now : Nat) : EntropyDemand (Except RuntimeError (ReadState × Value)) := do
  match reads.resume instanceId handle caller collection filter pin now with
  | .error error => return .error error
  | .ok (bound, position) => emitBoundPageDemand limits reads bound position limit budget now

/-- E-A8 membership is selected before acquiring/observing any source bytes: a pin's data holds
exactly the selected objects (`bindPin`). -/
def readSelectedObject (pin : ReadPin) (reference : ObjectRef) : Except RuntimeError Bytes := do
  (selectedReadPermissionBy pin.root.data.holds reference).mapError RuntimeError.ofDecision
  let source := pin.root.data.observe (objectKey reference)
  let _ ← (readObject sha256 reference source).mapError RuntimeError.object
  match source with
  | .bytes bytes => return bytes
  | _ => throw (.object (.corrupt .node))

end Fvapi.Store
