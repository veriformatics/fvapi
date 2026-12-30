import Fvapi.Store.Reader
import FvapiSpec.StoreHistory
import FvapiSpec.StoreServe

/-! What the readers of a store are told (contract `docs/contracts/U4B-native.md` § 4, O7 *Readers*;
tables V11–V13): the names, orders + texts of pages, what they keep in memory; then a running
store's read cell through its readers' holds of the lock in any order, beside it an account of its
own of what they have in hand + were told. `FvapiSelf/StoreNative.lean` = what is claimed. -/
namespace FvapiSpec.StoreReads

open Fvapi.Json FvapiSpec.Store
open Fvapi.Store (BoundCollection PageQuery ReadPin ReadState RuntimeError SealedRoot)
open FvapiSpec.Store.Formats (Convert.errorBack Convert.hash Convert.object Convert.world HashShape)
open FvapiSpec.StoreHistory (readable)
open FvapiSpec.StoreModel (fromBytes toState toAddress toDigest toEntryId)

/-! ## Names, orders, texts -/

/-- V12. -/
def collectionName : Collection → String
  | .entries => "entries" | .entryHeads => "entry-heads" | .spec => "spec" | .digest => "digest"
  | .subject => "subject" | .rowsIndex => "rows_index" | .openMiss => "open-miss"
  | .idempotency => "idempotency" | .requests => "requests" | .changes => "changes"
  | .catalog => "catalog" | .rows => "rows" | .answers => "answers" | .attempts => "attempts"
  | .otherMatches => "other_matches" | .keyMatches => "key_matches"

/-- What V12 leaves to others, as the store has it until they bring theirs: the rows by their ids
(U13), of every entry its newest revision, by the ids (U5's catalog), a list of matches as it was
`chosen` (U5). -/
def ownOrder (chosen : List EntryId) : CollectionPolicy where
  rows _ _ _ rows := rows.Pairwise fun a b => a.id < b.id
  catalog state _ members := members.Pairwise (fun a b => a.id < b.id) ∧
    ∀ entry, entry ∈ members ↔ IndexDenotes state .entryHeads (.entryHead entry)
  otherMatches _ _ _ _ members := members = chosen
  keyMatches _ _ _ _ members := members = chosen

/-- V04b `snapshot_summary`. -/
def summary (state : State) : Value := jsonObject [
  ("store_id", .str state.store), ("generation", .int state.generation),
  ("last_operation", .int state.counters.operation), ("last_request", .int state.counters.request),
  ("last_answer", .int state.counters.answer), ("last_change_seq", .int state.counters.change),
  ("catalog_revision", .int state.counters.catalog)]

/-- What every page tells of its collection. -/
def heading (state : State) (query : Query) : List (String × Value) := [
  ("snapshot", summary state), ("collection", .str (collectionName query.collection)),
  ("caller", .str query.caller), ("filter", query.filters)]

/-- V13 `internal_page` + `change_page`: a page of a collection without cursors. -/
def listText (state : State) (query : Query) (position : Nat) (page : Page) : Value :=
  if query.collection = .changes then jsonObject (heading state query ++ [
    ("rows", .arr page.items),
    ("last_seq", .int ((page.items.getLast?.map fun row =>
      numberAt (field row "payload") "seq").getD (numberAt query.filters "since"))),
    ("more", .bool page.next.isSome)])
  else jsonObject (heading state query ++ [("position", .int position), ("total", .int page.total),
    ("items", .arr page.items)] ++
    optionalValue "next_position" (fun next : Nat => .int next) page.next)

/-- V13 `cursor_page`: `number` = the collection's, `handle` = the cursor for the place where the
page ends. -/
def cursorText (state : State) (query : Query) (engine number : String) (position : Nat)
    (page : Page) (handle : Option String) : Value :=
  jsonObject (heading state query ++ [("instance_id", .str engine), ("collection_id", .str number),
    ("position", .int position), ("total", .int page.total), ("items", .arr page.items)] ++
    optionalValue "next_cursor" .str handle)

/-- What counts against a page's budget (E-A9): the whole text that it would be told by. -/
def listSize (state : State) (query : Query) (position total : Nat) (items : List Value)
    (more : Bool) : Nat :=
  (FvapiSpec.Json.canonical (listText state query position
    ⟨items, if more then some (position + items.length) else none, total⟩)).length

/-- A cursor's text counts as 32 digits, whichever they are. -/
def cursorSize (state : State) (query : Query) (engine number : String) (position total : Nat)
    (items : List Value) (more : Bool) : Nat :=
  (FvapiSpec.Json.canonical (cursorText state query engine number position ⟨items, none, total⟩
    (if more then some (String.ofList (List.replicate 32 '0')) else none))).length

/-- V04c. -/
def resourceName : Resource → String
  | .commands => "queue_commands" | .retainedBytes => "queue_retained_bytes"
  | .replyBytes => "queue_reply_bytes" | .cursorHandles => "cursor_handles"
  | .cursorBytes => "cursor_bytes" | .pinnedBytes => "pinned_bytes"

/-- V04c. -/
def refusal : PinError → Fvapi.Store.RuntimeError
  | .invalid => .semantic .invalid | .closed => .closed
  | .missingEntry => .semantic .missingEntry | .missingRow => .semantic .missingRow
  | .overflow => .semantic (.overflow "cursor_expiry")
  | .entropyUnavailable => .semantic .entropyUnavailable
  | .collisionExhausted => .semantic .collisionExhausted
  | .busy resource => .busy (resourceName resource)

/-- The page at `position` of a collection as it is `read` (C25), or why there is none. -/
inductive PageRead (read : Except PinError (List Value) → Prop) (position limit budget : Nat)
    (size : Nat → List Value → Bool → Nat) : Except Fvapi.Store.RuntimeError Page → Prop
  | refused {cause : PinError} : read (.error cause) →
      PageRead read position limit budget size (.error (refusal cause))
  | controls {items : List Value} : read (.ok items) →
      (limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ items.length < position) →
      PageRead read position limit budget size (.error (.semantic .invalid))
  | page {items : List Value} {page : Page} : read (.ok items) →
      PageExact items position limit budget (size items.length) page →
      PageRead read position limit budget size (.ok page)

/-- A root as the reviewed reads take it. -/
def Seen (engine : String) (root : Fvapi.Store.SealedRoot) (snapshot : SnapshotData) : Prop :=
  snapshot.instanceId = engine ∧ snapshot.state = toState root.state ∧
  snapshot.root = ⟨toDigest root.reference.digest, root.reference.bytes⟩ ∧
  snapshot.address = toAddress root.data.address ∧
  snapshot.world = Formats.Convert.world root.data.world

/-- The roots that the store below `dir` shows its readers: what a process has in hand between two
runs, until the next one has installed another. -/
def Shown (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (root : SealedRoot) : Prop :=
  ∃ (w : FvapiSpec.StoreHistory.World) (p : FvapiSpec.StoreHistory.Process),
    FvapiSpec.StoreHistory.Reachable hash dir w ∧ w.process = some p ∧ p.run = none ∧
      p.session.state.root = some root

/-- The store that the claims are about; `engine` = the name that its process took. -/
structure Ground (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath)
    (limits : Fvapi.Store.Limits) (engine : String) : Prop where
  digest : HashShape hash
  name : FvapiSpec.StoreNative.Component dir.name
  limits : limits.Valid
  engine : Hex 32 engine

/-- What is asked for, by the reviewed names. -/
def asked (query : PageQuery) (collection : Collection) : Query :=
  ⟨collection, query.caller, query.filter⟩

/-- The collections whose members their own request brings (U5). -/
def matching (collection : Collection) : Prop := collection ∈ [.otherMatches, .keyMatches]

/-- What a reader of an object in `root` is told (E-A8, P04a): the bytes if they are the object's.
-/
inductive ObjectTold (hash : Hash) (root : SealedRoot) (reference : Fvapi.Store.ObjectRef) :
    Except RuntimeError Fvapi.Store.Bytes → Prop
  | malformed : ¬ (Convert.object reference).Valid →
      ObjectTold hash root reference (.error (.object (.corrupt .reference)))
  /-- No record of the root leads to an object of this name. -/
  | foreign : (Convert.object reference).Valid →
      (∀ other, Reachable (Convert.world root.data.world)
          [.record ⟨.generation, toDigest root.reference.digest, root.reference.bytes⟩] other →
        objectKey other ≠ objectKey (Convert.object reference)) →
      ObjectTold hash root reference (.error (.semantic .callerReference))
  | read {other : ObjectRef} {bytes : Bytes} {result : Except ReadError ObjectValue} :
      Reachable (Convert.world root.data.world)
          [.record ⟨.generation, toDigest root.reference.digest, root.reference.bytes⟩] other →
      objectKey other = objectKey (Convert.object reference) →
      (Convert.world root.data.world).bytes other = some bytes →
      ObjectRead hash (Convert.object reference) (.bytes bytes) result →
      ObjectTold hash root reference (match result with
        | .ok _ => .ok (fromBytes bytes)
        | .error error => .error (.object (Convert.errorBack error)))

/-! ## What is kept in memory (C20) -/

/-- By a view once the store has moved on. -/
def viewBytes (root : SealedRoot) : Nat :=
  let state := toState root.state
  512 + 4 * root.live.bytes + 256 * root.live.objects +
    256 * (state.entries.length + state.origins.length + state.revisions.length +
      state.audits.length + state.answers.length + state.authority.length)

/-- By a cursor beside its view: its request, a name or a value for each of the `total` members. -/
def cursorBytes (query : PageQuery) (total : Nat) : Nat :=
  512 + (FvapiSpec.Json.canonical query.filter).length + total *
    (if query.collection = "attempts" then 160
      else if query.collection ∈ ["other_matches", "key_matches"] then 224 else 8)

/-! ## Refusals -/

def refusalOf {α : Type} : Except RuntimeError α → Option RuntimeError
  | .error error => some error
  | .ok _ => none

/-- Of these causes, in their order, the first that is there is told; where none is, nothing is
refused. -/
def FirstOf : List (Prop × RuntimeError) → Option RuntimeError → Prop
  | [], told => told = none
  | (there, error) :: rest, told => there ∧ told = some error ∨ ¬ there ∧ FirstOf rest told

/-! ## What the readers share -/

/-- E-A13: a number in 32 digits. -/
def numeral (n : Nat) : String := String.ofList ((List.range 32).map fun place =>
  "0123456789abcdef".toList.getD (n / 16 ^ (31 - place) % 16) '0')

/-- A collection that cursors go through, as its first page opened it; `found` = its members, where
they came with the request (U5). -/
structure Opening where
  number : String
  root : SealedRoot
  query : PageQuery
  found : Option (List EntryId)

/-- A page that was told: whose it is, what it was asked for with, where it begins. -/
structure Told where
  opening : Opening
  query : PageQuery
  position : Nat
  value : Value

/-- The place where it ends. -/
def Told.ends (page : Told) : Nat := page.position + (arrayAt page.value "items").length

/-- The cursor that it tells. -/
def Told.next (page : Told) : Option String := (member page.value "next_cursor").bind Value.asStr?

/-- Pages in a row, the first one from this place on, each other one from where the one before
ended, the last one without a cursor. -/
inductive Trail : Nat → List Told → Prop
  | last {page : Told} : page.next = none → Trail page.position [page]
  | on {page : Told} {rest : List Told} : Trail page.ends rest → Trail page.position (page :: rest)

/-- The read cell of a running store (`Fvapi/Store/Engine.lean`), beside it what its readers have in
hand + were told. -/
structure Cell where
  reads : ReadState := {}
  /-- The views in hand, by their names. -/
  views : List (String × SealedRoot) := []
  /-- The readers who go on from a page, with the collection + the place that they have found. -/
  resumed : List (PageQuery × Told × BoundCollection × Nat) := []
  /-- How many collections were opened. -/
  opened : Nat := 0
  /-- Every page told, the last one first. -/
  told : List Told := []
  /-- The pages whose cursors are good, each with the time when its cursor's is over; the first hold
  at such a time takes it out. The last one first. -/
  good : List (Told × Nat) := []

/-- What the views in hand + the good cursors keep. -/
def Cell.usage (cell : Cell) : Usage where
  cursorCount := cell.good.length
  cursorBytes := (cell.good.map fun page =>
    cursorBytes page.1.opening.query (numberAt page.1.value "total")).sum
  pinnedBytes := (cell.good.map fun page => viewBytes page.1.opening.root).sum +
    (cell.views.map fun view => viewBytes view.2).sum

/-- A good cursor has this handle. -/
def Cell.uses (cell : Cell) (handle : String) : Prop :=
  ∃ page ∈ cell.good, page.1.next = some handle

/-- The cursor of `page` still leads to where `page` ends. -/
def Cell.stands (cell : Cell) (page : Told) (now : Nat) : Prop :=
  ∃ other over, (other, over) ∈ cell.good ∧ now < over ∧ other.next = page.next ∧
    other.opening = page.opening ∧ other.ends = page.ends

/-- A page is told, `behind` which other one, if it is no first one; its cursor, if it has one, is
good up to `over`. -/
def Cell.tells (cell : Cell) (reads : ReadState) (behind : Option Told) (page : Told) (over : Nat) :
    Cell :=
  { cell with
    reads
    opened := if behind.isNone then cell.opened + 1 else cell.opened
    told := page :: cell.told
    good := if page.next.isSome then (page, over) :: cell.good else cell.good }

/-- Why a chosen page is not told at `now`, these candidates for its cursor `drawn`. One without
more behind it needs no cursor: nothing but its number can fail. -/
def hindrances (limits : Fvapi.Store.Limits) (cell : Cell) (behind : Option Told)
    (opening : Opening) (page : Fvapi.Store.Page) (now : Nat) (drawn : List String) :
    List (Prop × RuntimeError) :=
  (behind = none ∧ maxNumber ≤ cell.opened, .semantic (.overflow "collection_id")) ::
  if page.next.isNone then [] else [
    (∃ told, behind = some told ∧ ¬ cell.stands told now, .semantic .invalid),
    (maxNumber < now + limits.cursorLifetime, .semantic (.overflow "cursor_expiry")),
    (limits.cursorHandles < cell.usage.cursorCount + 1, .busy "cursor_handles"),
    (limits.cursorBytes < cell.usage.cursorBytes + cursorBytes opening.query page.total,
      .busy "cursor_bytes"),
    (limits.pinnedBytes < cell.usage.pinnedBytes + viewBytes opening.root, .busy "pinned_bytes"),
    (8 ≤ drawn.length ∧ ∀ handle ∈ drawn, cell.uses handle, .semantic .collisionExhausted)]

section Readers

variable (hash : Fvapi.Store.Hash) (limits : Fvapi.Store.Limits) (engine : String)
  (shown : SealedRoot → Prop)

/-- A view of a root that the store showed at some time. -/
def Viewed (root : SealedRoot) (pin : ReadPin) : Prop :=
  shown root ∧ ∃ (before after : ReadState) (number : Nat),
    before.view limits engine number root = .ok (after, pin)

/-- A page that is about to be told, `behind` which other one: chosen by the reader's work between
its holds, a first one in a view, any other where its cursor has led. -/
inductive Chosen (cell : Cell) (query : PageQuery) :
    Option Told → Opening → BoundCollection → Nat → Fvapi.Store.Page → Prop
  | first {root : SealedRoot} {pin : ReadPin} {position : Nat} {owner : Option Fvapi.Store.BlobRef}
      {bound : BoundCollection} {page : Fvapi.Store.Page} : Viewed limits engine shown root pin →
      pin.first hash query position owner = .ok (bound, page) →
      Chosen cell query none ⟨numeral (cell.opened + 1), root, query, none⟩ bound 0 page
  /-- A list of matches as a lookup has found it in the view (U5): V12 lets the collection be it. -/
  | found {root : SealedRoot} {pin : ReadPin} {list : List Fvapi.Store.EntryId}
      {collection : Collection} {snapshot : SnapshotData} {items : List Value}
      {bound : BoundCollection} {page : Fvapi.Store.Page} : Viewed limits engine shown root pin →
      matching collection → collectionName collection = query.collection →
      Seen engine root snapshot →
      SnapshotRead (Convert.hash hash) (readable limits) (ownOrder (list.map toEntryId)) snapshot
        (asked query collection) (.ok items) →
      pin.matched hash query list = .ok (bound, page) →
      Chosen cell query none
        ⟨numeral (cell.opened + 1), root, query, some (list.map toEntryId)⟩ bound 0 page
  | later {behind : Told} {bound : BoundCollection} {position : Nat} {page : Fvapi.Store.Page} :
      (query, behind, bound, position) ∈ cell.resumed →
      bound.page hash position query.limit query.budget = .ok page →
      Chosen cell query (some behind) behind.opening bound position page

/-- What one hold of the lock does to it. -/
inductive Hold : Cell → Cell → Prop
  /-- Cursors whose time is over go: so begins every hold, but the one that gives a view back. -/
  | ages {cell : Cell} {now : Nat} : Hold cell { cell with
      reads := cell.reads.at now, good := cell.good.filter fun page => now < page.2 }
  | views {cell : Cell} {root : SealedRoot} {number : Nat} {reads : ReadState} {pin : ReadPin} :
      shown root → cell.reads.view limits engine number root = .ok (reads, pin) →
      Hold cell { cell with reads, views := (numeral number, root) :: cell.views }
  | leaves {cell : Cell} {id : String} : Hold cell { cell with
      reads := cell.reads.drop id, views := cell.views.filter fun view => view.1 ≠ id }
  /-- Someone goes on from a page, by its cursor (`Follows`: no other is let through). -/
  | resumes {cell : Cell} {query : PageQuery} {behind : Told} {over now : Nat} {handle : String}
      {bound : BoundCollection} {position : Nat} :
      (behind, over) ∈ cell.good → behind.next = some handle → now < over →
      cell.reads.resume engine handle query.caller query.collection query.filter none now =
        .ok (bound, position) →
      Hold cell { cell with resumed := (query, behind, bound, position) :: cell.resumed }
  /-- A page is told. -/
  | tells {cell : Cell} {query : PageQuery} {behind : Option Told} {opening : Opening}
      {bound : BoundCollection} {position : Nat} {page : Fvapi.Store.Page} {now : Nat}
      {drawn : List String} {reads : ReadState} {value : Value} :
      Chosen hash limits engine shown cell query behind opening bound position page →
      (∀ handle ∈ drawn, Hex 32 handle) →
      cell.reads.place limits (behind.bind Told.next) bound position page now drawn =
        .ok (some (reads, value)) →
      Hold cell (cell.tells reads behind ⟨opening, query, (behind.map Told.ends).getD 0, value⟩
        (now + limits.cursorLifetime))
  /-- One that goes on from a cursor + is the last of its collection needs no hold for that. -/
  | ends {cell : Cell} {query : PageQuery} {behind : Told} {opening : Opening}
      {bound : BoundCollection} {position : Nat} {page : Fvapi.Store.Page} :
      Chosen hash limits engine shown cell query (some behind) opening bound position page →
      page.next = none →
      Hold cell (cell.tells cell.reads (some behind) ⟨opening, query, behind.ends,
        Fvapi.Store.cursorPageValue bound position page.items none⟩ 0)

/-- Every cell that a store's readers may bring about, whatever roots it shows them meanwhile. -/
inductive Cells : Cell → Prop
  | empty : Cells {}
  | hold {cell next : Cell} : Cells cell → Hold hash limits engine shown cell next → Cells next

end Readers

/-- The draw of a cursor's bytes (`Draw.all`) as far as it has come: its calls, each for what is
missing, then what it goes on with, or its end. -/
inductive Drawing : List (FvapiSpec.StoreNative.Call × FvapiSpec.StoreNative.Reply) →
    Except (Option ByteArray) Fvapi.Store.Draw → Prop
  | starts : Drawing [] (.ok {})
  | on {calls : List (FvapiSpec.StoreNative.Call × FvapiSpec.StoreNative.Reply)}
      {draw : Fvapi.Store.Draw} {reply : Fvapi.Sys.Files.Reply} : Drawing calls (.ok draw) →
      Drawing (calls ++
        [(.random (16 - draw.got.size), FvapiRef.Store.NativeCalls.replyOf reply)])
        (draw.hears (some reply))

end FvapiSpec.StoreReads
