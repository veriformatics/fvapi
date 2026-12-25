import FvapiSpec.Store.Checked

/-! I4 production-facing binding: query → pinned state → exact collection → page. U5 supplies
catalog/match membership and order; the store owns attribution, references and pin identity. -/
namespace FvapiSpec.Store

open Fvapi.Json

inductive Collection where
  | entries | entryHeads | spec | digest | subject | rowsIndex | rows | openMiss | idempotency
  | requests | answers | changes | attempts | catalog | otherMatches | keyMatches
  deriving Repr, DecidableEq

def collectionPurpose : Collection → Option Purpose
  | .rows => some .rows | .answers => some .answers | .attempts => some .attempts
  | .catalog => some .catalog | .otherMatches => some .otherMatches
  | .keyMatches => some .keyMatches | _ => none

def collectionIndex : Collection → Option IndexKind
  | .entries => some .entries | .entryHeads => some .entryHeads | .spec => some .spec
  | .digest => some .digest | .subject => some .subject | .rowsIndex => some .rows
  | .openMiss => some .openMiss | .idempotency => some .idempotency | _ => none

def collectionFilterSchema : Collection → Schema
  | .entries => .record [optional "id" (atom .ident), optional "revision" (atom .positive)]
  | .entryHeads => .record [optional "id" (atom .ident)]
  | .spec => .record [required "spec_id" (atom .ident)]
  | .digest => .record [required "statement_digest" (atom .digest)]
  | .subject => .record [required "artifact_sha256" (atom .sha256)]
  | .openMiss => .record [required "keys" keysSchema]
  | .idempotency => .record [required "key" (atom .token)]
  | .changes => .record [required "since" (atom .number)]
  | .requests | .rowsIndex => .record []
  | .rows => purposeFilterSchema .rows | .answers => purposeFilterSchema .answers
  | .attempts => purposeFilterSchema .attempts | .catalog => purposeFilterSchema .catalog
  | .otherMatches => purposeFilterSchema .otherMatches
  | .keyMatches => purposeFilterSchema .keyMatches

structure Query where
  collection : Collection
  caller : String
  filters : Value
  deriving Repr

def Query.Valid (query : Query) : Prop := ScalarDenotes .token (.str query.caller) ∧
  Denotes (collectionFilterSchema query.collection) query.filters ∧ FvapiSpec.Json.Valid
    query.filters ∧
  (query.collection ∈ [.openMiss, .otherMatches, .keyMatches] → KeysNonempty (field
    query.filters "keys")) ∧
  (query.collection = .keyMatches →
    present (field query.filters "keys") (textAt query.filters "key_name"))

structure CollectionSelector where
  rows : State → String → Value → List Row
  catalog : State → String → List EntryId
  otherMatches : State → String → Keys → EntryId → List EntryId
  keyMatches : State → String → Keys → String → List EntryId

structure CollectionPolicy where
  rows : State → String → Value → List Row → Prop
  catalog : State → String → List EntryId → Prop
  otherMatches : State → String → Keys → EntryId → List EntryId → Prop
  keyMatches : State → String → Keys → String → List EntryId → Prop

def CollectionBridge (select : CollectionSelector) (policy : CollectionPolicy) : Prop :=
  (∀ state caller filters rows, state.Valid → Denotes (purposeFilterSchema .rows) filters →
    (policy.rows state caller filters rows ↔ rows = select.rows state caller filters)) ∧
  (∀ state caller members, state.Valid →
    (policy.catalog state caller members ↔ members = select.catalog state caller)) ∧
  (∀ state caller keys hit members, state.Valid →
    (policy.otherMatches state caller keys hit members ↔
      members = select.otherMatches state caller keys hit)) ∧
  (∀ state caller keys name members, state.Valid →
    (policy.keyMatches state caller keys name members ↔
      members = select.keyMatches state caller keys name))

def KnownMembers (state : State) (members : List EntryId) : Prop :=
  members.Nodup ∧ ∀ e ∈ members, ∃ entry, entryAt state e = some entry

def MemberLaw (state : State) (relation : List EntryId → Prop) : Prop :=
  ∃ members, relation members ∧ KnownMembers state members ∧
    ∀ other, relation other → other = members

/-- U5 discharges exact semantic membership/order plus this total, unique retained-view law. -/
def CollectionPolicy.Laws (policy : CollectionPolicy) : Prop :=
  (∀ state caller filters, state.Valid → Denotes (purposeFilterSchema .rows) filters →
    ∃ rows, policy.rows state caller filters rows ∧ rows.Nodup ∧
      (∀ row, row ∈ rows ↔ row ∈ currentRows state ∧ row.caller = caller ∧
        (∀ wanted ∈ member filters "state", wanted = .str (rowStateName row.state))) ∧
      ∀ other, policy.rows state caller filters other → other = rows) ∧
  (∀ state caller, state.Valid → MemberLaw state (policy.catalog state caller)) ∧
  (∀ state caller keys hit, state.Valid → MemberLaw state (policy.otherMatches state caller keys
    hit)) ∧
  (∀ state caller keys name, state.Valid → MemberLaw state (policy.keyMatches state caller keys
    name))

def keysFromValue (v : Value) : Keys :=
  ⟨(member v "spec_id").bind Value.asStr?, (member v "artifact_sha256").bind Value.asStr?,
   (member v "statement_digest").bind Value.asStr?⟩

def entryFromValue (v : Value) : EntryId := ⟨textAt v "id", numberAt v "revision"⟩

def indexSelected (query : Query) (item : IndexItem) : Prop :=
  match query.collection, item with
  | .entries, .entry e => (∀ id ∈ member query.filters "id", id = .str e.id) ∧
      (∀ revision ∈ member query.filters "revision", revision = .int e.revision)
  | .entryHeads, .entryHead e => ∀ id ∈ member query.filters "id", id = .str e.id
  | .spec, .spec key _ => key = textAt query.filters "spec_id"
  | .digest, .digest key _ => key = textAt query.filters "statement_digest"
  | .subject, .subject key _ => key = textAt query.filters "artifact_sha256"
  | .rowsIndex, .row caller _ _ => caller = query.caller
  | .openMiss, .openMiss caller keys _ _ => caller = query.caller ∧
      keys = keysFromValue (field query.filters "keys")
  | .idempotency, .idempotency caller key _ => caller = query.caller ∧ key = textAt
    query.filters "key"
  | _, _ => False

def recordSnapshot (address : AddressMap) (world : World) (logical : LogicalRef) (value : Value)
  : Prop :=
  ∃ payload, world.records (address logical) = some payload ∧ value = jsonObject [
    ("record", refValue (address logical)), ("payload", payload)]

def snapshots (address : AddressMap) (world : World) (refs : List LogicalRef) (items : List
  Value) : Prop :=
  RelatedLists (recordSnapshot address world) refs items

noncomputable def selectedIndexItems (query : Query) (items : List IndexItem) : List IndexItem := by
  classical
  exact items.filter (fun item => decide (indexSelected query item))

/-- Exact membership/order for every driver collection; no collection is a caller-supplied page
  list. -/
def CollectionDenotes (policy : CollectionPolicy) (state : State) (address : AddressMap)
    (world : World) (query : Query) (items : List Value) : Prop := query.Valid ∧
  match query.collection with
  | .entries | .entryHeads | .spec | .digest | .subject | .rowsIndex | .openMiss | .idempotency =>
      ∃ kind all selected, collectionIndex query.collection = some kind ∧ IndexExact state kind
        all ∧
        selected = selectedIndexItems query all ∧
        items = selected.map (indexItemValue address)
  | .rows => ∃ rows : List Row, policy.rows state query.caller query.filters rows ∧ rows.Nodup ∧
      (∀ row, row ∈ rows ↔ row ∈ currentRows state ∧ row.caller = query.caller ∧
        (∀ wanted ∈ member query.filters "state", wanted = .str (rowStateName row.state))) ∧
      snapshots address world (rows.map fun row => .row row.caller row.id row.revision) items
  | .requests => snapshots address world
      ((state.audits.filter fun audit => audit.context.actor.caller == query.caller).map
        (fun audit => .audit audit.ordinal)) items
  | .answers => snapshots address world
      ((state.answers.filter fun answer => answer.caller == query.caller).map
        (fun answer => .answer answer.caller answer.id)) items
  | .changes => snapshots address world
      ((state.revisions.filter fun row => row.caller == query.caller &&
        numberAt query.filters "since" < row.seq).map
        (fun row => .row row.caller row.id row.revision)) items
  | .attempts => ∃ row attempts refs,
      row ∈ state.revisions ∧ row.caller = query.caller ∧ row.id = textAt query.filters "row" ∧
      row.revision = numberAt query.filters "revision" ∧ AttemptProjection row attempts ∧
      ∃ rowPayload, world.records (address (.row row.caller row.id row.revision)) = some
        rowPayload ∧
        HistoryAt state world (field rowPayload "attempts") (.attempts row.caller row.id) refs ∧
        RelatedLists (fun attempt item => ∃ reference payload,
          refs[attempt.event - 1]? = some reference ∧ world.recordAt reference = some payload ∧
          payload = attemptValue row.caller row.id attempt ∧
          item = jsonObject [("record", reference), ("payload", payload)]) attempts items
  | .catalog => ∃ members, policy.catalog state query.caller members ∧ members.Nodup ∧
      (∀ e ∈ members, ∃ entry, entryAt state e = some entry) ∧
      snapshots address world (members.map LogicalRef.entry) items
  | .otherMatches | .keyMatches => ∃ members,
      (if query.collection = .otherMatches then
        policy.otherMatches state query.caller (keysFromValue (field query.filters "keys"))
          (entryFromValue (field query.filters "hit")) members
       else policy.keyMatches state query.caller (keysFromValue (field query.filters "keys"))
          (textAt query.filters "key_name") members) ∧
      members.Nodup ∧ (∀ e ∈ members, ∃ entry, entryAt state e = some entry) ∧
      items = members.map entryValue

structure SnapshotData where
  instanceId : String
  root : RecordRef .generation
  state : State
  address : AddressMap
  world : World
  worldBinding : WorldBound world

structure PinnedCollection where
  context : CursorContext
  query : Query
  data : Option SnapshotData
  items : List Value
  retainedBytes : Nat
  pinnedBytes : Nat

def ContextBinds (context : CursorContext) (query : Query) (snapshot : SnapshotData) : Prop :=
  context.Valid ∧ context.store = snapshot.state.store ∧ context.instanceId = snapshot.instanceId ∧
  context.root = snapshot.root ∧ context.generation = snapshot.state.generation ∧
  context.caller = query.caller ∧ context.filters = query.filters ∧
  collectionPurpose query.collection = some context.purpose

def PinnedCollection.Valid (hash : Hash) (limits : Limits) (policy : CollectionPolicy)
    (pin : PinnedCollection) : Prop := ∃ snapshot, pin.data = some snapshot ∧
  Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root ∧
  ContextBinds pin.context pin.query snapshot ∧
  CollectionDenotes policy snapshot.state snapshot.address snapshot.world pin.query pin.items

inductive PinError where
  | invalid | closed | missingEntry | missingRow | overflow
  | entropyUnavailable | collisionExhausted
  | busy (resource : Resource)
  deriving Repr, DecidableEq

/-- Named targets must exist in the pinned view; unrestricted collection filters may be empty. -/
def missingTarget (state : State) (query : Query) : Option PinError :=
  match query.collection with
  | .attempts =>
    if state.revisions.any (fun row => row.caller == query.caller &&
        row.id == textAt query.filters "row" &&
        row.revision == numberAt query.filters "revision") then
      none
    else some .missingRow
  | .entries | .entryHeads =>
    match member query.filters "id" with
    | some (.str id) =>
      if state.entries.any (fun entry => entry.identity.id == id &&
          ((member query.filters "revision").isNone ||
            entry.identity.revision == numberAt query.filters "revision")) then none
      else some .missingEntry
    | _ => none
  | .otherMatches =>
    if (entryAt state (entryFromValue (field query.filters "hit"))).isSome then none
    else some .missingEntry
  | _ => none

inductive SnapshotRead (hash : Hash) (limits : Limits) (policy : CollectionPolicy)
    (snapshot : SnapshotData) (query : Query) : Except PinError (List Value) → Prop
  | invalid : ¬ query.Valid ∨
      ¬ Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root →
      SnapshotRead hash limits policy snapshot query (.error .invalid)
  | missing {error : PinError} : query.Valid →
      Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root →
      missingTarget snapshot.state query = some error →
      SnapshotRead hash limits policy snapshot query (.error error)
  | ok {items : List Value} :
      Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root →
      missingTarget snapshot.state query = none →
      CollectionDenotes policy snapshot.state snapshot.address snapshot.world query items →
      SnapshotRead hash limits policy snapshot query (.ok items)

inductive SnapshotPage (hash : Hash) (limits : Limits) (policy : CollectionPolicy)
    (snapshot : SnapshotData) (query : Query) (position limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) : Except PinError Page → Prop
  | error {error : PinError} : SnapshotRead hash limits policy snapshot query (.error error) →
      SnapshotPage hash limits policy snapshot query position limit budget encodedSize (.error
        error)
  | invalid {items : List Value} : SnapshotRead hash limits policy snapshot query (.ok items) →
      (items.length < position ∨ limit = 0 ∨ 1000 < limit ∨ budget = 0) →
      SnapshotPage hash limits policy snapshot query position limit budget encodedSize (.error
        .invalid)
  | ok {items : List Value} {page : Page} : SnapshotRead hash limits policy snapshot query (.ok
    items) →
      PageExact items position limit budget encodedSize page →
      SnapshotPage hash limits policy snapshot query position limit budget encodedSize (.ok page)

inductive BindCollection (hash : Hash) (limits : Limits) (policy : CollectionPolicy)
    (used : Usage) (snapshot : SnapshotData) (context : CursorContext) (query : Query)
    (retainedBytes pinnedBytes : Nat) : Except PinError PinnedCollection → Prop
  | invalid : ¬ ContextBinds context query snapshot ∨ ¬ query.Valid ∨
      ¬ Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root →
      BindCollection hash limits policy used snapshot context query retainedBytes pinnedBytes
        (.error .invalid)
  | missing {error : PinError} : ContextBinds context query snapshot → query.Valid →
      Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root →
      missingTarget snapshot.state query = some error →
      BindCollection hash limits policy used snapshot context query retainedBytes pinnedBytes
        (.error error)
  | busy {resource : Resource} : ContextBinds context query snapshot → query.Valid →
      Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root →
      missingTarget snapshot.state query = none →
      Reservation limits used ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ (.error resource) →
      BindCollection hash limits policy used snapshot context query retainedBytes pinnedBytes
        (.error (.busy resource))
  | ok {usage : Usage} {items : List Value} : ContextBinds context query snapshot →
      Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root →
      missingTarget snapshot.state query = none →
      Reservation limits used ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ (.ok usage) →
      CollectionDenotes policy snapshot.state snapshot.address snapshot.world query items →
      BindCollection hash limits policy used snapshot context query retainedBytes pinnedBytes
        (.ok ⟨context, query, some snapshot, items, retainedBytes, pinnedBytes⟩)

def Released (before after : PinnedCollection) : Prop :=
  after.context = before.context ∧ after.query = before.query ∧ after.data = none ∧
  after.items = [] ∧ after.retainedBytes = 0 ∧ after.pinnedBytes = 0

inductive ReadPinned (pin : PinnedCollection) : Except PinError (List Value) → Prop
  | closed : pin.data = none → ReadPinned pin (.error .closed)
  | ok : pin.data.isSome = true → ReadPinned pin (.ok pin.items)

inductive PinnedPage (pin : PinnedCollection) (table : List Cursor) (now : Nat)
    (handle : Option String) (limit budget : Nat) (encodedSize : List Value → Bool → Nat) :
    Except PinError Page → Prop
  | closed : pin.data = none → PinnedPage pin table now handle limit budget encodedSize (.error
    .closed)
  | badControls : pin.data.isSome = true → (limit = 0 ∨ 1000 < limit ∨ budget = 0) →
      PinnedPage pin table now handle limit budget encodedSize (.error .invalid)
  | badPosition {token : String} {position : Nat} : pin.data.isSome = true → handle = some token →
      CursorDecision table now token pin.context (.valid position) → pin.items.length < position →
      PinnedPage pin table now handle limit budget encodedSize (.error .invalid)
  | invalid {token : String} : pin.data.isSome = true → handle = some token →
      CursorDecision table now token pin.context .invalid →
      PinnedPage pin table now handle limit budget encodedSize (.error .invalid)
  | first {page : Page} : pin.data.isSome = true → handle = none →
      PageExact pin.items 0 limit budget encodedSize page →
      PinnedPage pin table now handle limit budget encodedSize (.ok page)
  | continued {token : String} {position : Nat} {page : Page} : pin.data.isSome = true →
      handle = some token → CursorDecision table now token pin.context (.valid position) →
      PageExact pin.items position limit budget encodedSize page →
      PinnedPage pin table now handle limit budget encodedSize (.ok page)

inductive CursorAllocation (limits : Limits) (table : List Cursor) (now : Nat)
    (context : CursorContext) (position retainedBytes pinnedBytes : Nat) (entropy : List Entropy) :
    Except PinError (Cursor × List Entropy) → Prop
  | invalid : ¬ context.Valid ∨ maxNumber < position →
      CursorAllocation limits table now context position retainedBytes pinnedBytes entropy
        (.error .invalid)
  | overflow : context.Valid → position ≤ maxNumber → maxNumber < now + limits.cursorLifetime →
      CursorAllocation limits table now context position retainedBytes pinnedBytes entropy
        (.error .overflow)
  | busy {resource : Resource} : context.Valid → position ≤ maxNumber →
      now + limits.cursorLifetime ≤ maxNumber →
      Reservation limits ⟨0, 0, 0, table.length, (table.map Cursor.retainedBytes).sum,
        (table.map Cursor.pinnedBytes).sum⟩ ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ (.error
          resource) →
      CursorAllocation limits table now context position retainedBytes pinnedBytes entropy
        (.error (.busy resource))
  | entropyError {remaining : List Entropy} {usage : Usage} :
      context.Valid → position ≤ maxNumber → now + limits.cursorLifetime ≤ maxNumber →
      Reservation limits ⟨0, 0, 0, table.length, (table.map Cursor.retainedBytes).sum,
        (table.map Cursor.pinnedBytes).sum⟩ ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ (.ok usage) →
      Allocate (table.map Cursor.handle) 8 entropy (.error .entropyUnavailable) remaining →
      CursorAllocation limits table now context position retainedBytes pinnedBytes entropy
        (.error .entropyUnavailable)
  | collisionError {remaining : List Entropy} {usage : Usage} :
      context.Valid → position ≤ maxNumber → now + limits.cursorLifetime ≤ maxNumber →
      Reservation limits ⟨0, 0, 0, table.length, (table.map Cursor.retainedBytes).sum,
        (table.map Cursor.pinnedBytes).sum⟩ ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ (.ok usage) →
      Allocate (table.map Cursor.handle) 8 entropy (.error .collisionExhausted) remaining →
      CursorAllocation limits table now context position retainedBytes pinnedBytes entropy
        (.error .collisionExhausted)
  | ok {usage : Usage} {handle : String} {remaining : List Entropy} :
      context.Valid → position ≤ maxNumber → now + limits.cursorLifetime ≤ maxNumber →
      Reservation limits ⟨0, 0, 0, table.length, (table.map Cursor.retainedBytes).sum,
        (table.map Cursor.pinnedBytes).sum⟩ ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ (.ok usage) →
      Allocate (table.map Cursor.handle) 8 entropy (.ok handle) remaining →
      CursorAllocation limits table now context position retainedBytes pinnedBytes entropy
        (.ok (⟨handle, context, position, now + limits.cursorLifetime, retainedBytes,
          pinnedBytes⟩, remaining))

inductive CursorInstall (table : List Cursor) (cursor : Cursor) : Except PinError (List Cursor)
  → Prop
  | duplicate : cursor.handle ∈ table.map Cursor.handle → CursorInstall table cursor (.error
    .invalid)
  | fresh : cursor.handle ∉ table.map Cursor.handle → CursorInstall table cursor (.ok (table ++
    [cursor]))

def ExpiredCursors (now : Nat) (before after : List Cursor) : Prop :=
  after = before.filter (fun cursor => now < cursor.expires)

structure EmittedPage where
  page : Page
  next : Option String
  table : List Cursor
  remaining : List Entropy

def replyCharge (size : Nat) : Usage := ⟨0, 0, size, 0, 0, 0⟩

/-- No successful page can drop a required continuation: reply reservation + fresh cursor
allocation/installation precede emission; any refusal preserves the live table. -/
inductive EmitPage (limits : Limits) (pin : PinnedCollection) (table : List Cursor) (now : Nat)
    (handle : Option String) (limit budget : Nat) (encodedSize : List Value → Bool → Nat)
    (used : Usage) (retainedBytes pinnedBytes : Nat) (entropy : List Entropy) :
    Except PinError EmittedPage → Prop
  | pageError {error : PinError} : PinnedPage pin table now handle limit budget encodedSize
    (.error error) →
      EmitPage limits pin table now handle limit budget encodedSize used retainedBytes
        pinnedBytes entropy (.error error)
  | replyBusy {page : Page} {resource : Resource} :
      PinnedPage pin table now handle limit budget encodedSize (.ok page) →
      Reservation limits used (replyCharge (encodedSize page.items page.next.isSome)) (.error
        resource) →
      EmitPage limits pin table now handle limit budget encodedSize used retainedBytes
        pinnedBytes entropy
        (.error (.busy resource))
  | terminal {page : Page} {usage : Usage} :
      PinnedPage pin table now handle limit budget encodedSize (.ok page) → page.next = none →
      Reservation limits used (replyCharge (encodedSize page.items false)) (.ok usage) →
      EmitPage limits pin table now handle limit budget encodedSize used retainedBytes
        pinnedBytes entropy
        (.ok ⟨page, none, table, entropy⟩)
  | cursorOverflow {page : Page} {position : Nat} {usage : Usage} :
      PinnedPage pin table now handle limit budget encodedSize (.ok page) →
      page.next = some position →
      Reservation limits used (replyCharge (encodedSize page.items true)) (.ok usage) →
      pin.context.Valid → position ≤ maxNumber → maxNumber < now + limits.cursorLifetime →
      EmitPage limits pin table now handle limit budget encodedSize used retainedBytes
        pinnedBytes entropy (.error .overflow)
  | cursorBusy {page : Page} {position : Nat} {usage : Usage} {resource : Resource} :
      PinnedPage pin table now handle limit budget encodedSize (.ok page) → page.next = some
        position →
      Reservation limits used (replyCharge (encodedSize page.items true)) (.ok usage) →
      now + limits.cursorLifetime ≤ maxNumber →
      Reservation limits usage ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ (.error resource) →
      EmitPage limits pin table now handle limit budget encodedSize used retainedBytes
        pinnedBytes entropy
        (.error (.busy resource))
  | cursorError {page : Page} {position : Nat} {usage cursorUsage : Usage} {error : PinError} :
      PinnedPage pin table now handle limit budget encodedSize (.ok page) → page.next = some
        position →
      Reservation limits used (replyCharge (encodedSize page.items true)) (.ok usage) →
      Reservation limits usage ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ (.ok cursorUsage) →
      CursorAllocation limits table now pin.context position retainedBytes pinnedBytes entropy
        (.error error) →
      EmitPage limits pin table now handle limit budget encodedSize used retainedBytes
        pinnedBytes entropy (.error error)
  | continued {page : Page} {position : Nat} {usage cursorUsage : Usage} {cursor : Cursor}
      {remaining : List Entropy} {nextTable : List Cursor} :
      PinnedPage pin table now handle limit budget encodedSize (.ok page) → page.next = some
        position →
      Reservation limits used (replyCharge (encodedSize page.items true)) (.ok usage) →
      Reservation limits usage ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ (.ok cursorUsage) →
      CursorAllocation limits table now pin.context position retainedBytes pinnedBytes entropy
        (.ok (cursor, remaining)) →
      CursorInstall table cursor (.ok nextTable) →
      EmitPage limits pin table now handle limit budget encodedSize used retainedBytes
        pinnedBytes entropy
        (.ok ⟨page, some cursor.handle, nextTable, remaining⟩)

end FvapiSpec.Store
