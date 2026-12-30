import Fvapi.Json.Size
import Fvapi.Store.Seal
import Fvapi.Store.IndexFast
import Fvapi.Store.RuntimeError

/-! What the pages of a collection are made of (cost close C7). The first page finds the members
once: names or objects that the root holds, in the collection's order; a page builds values up to
its budget, its own wrapper not counted (a few more than it returns), none behind it. The same
collections as lists of all their values = `ReadValues.lean`, equal on every installed root
(`FvapiProof.Store.Members`); no program imports it. -/
namespace Fvapi.Store

open Fvapi.Json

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

/-! ### Collections by name -/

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

def optionalEqual (filter : Value) (key : String) (actual : Value) : Bool :=
  match member filter key with | none => true | some expected => decide (actual = expected)

def matchesIndex (caller : String) (filter : Value) : IndexItem → Bool
  | .entry entry => optionalEqual filter "id" (.str entry.id) &&
      optionalEqual filter "revision" (.int entry.revision)
  | .entryHead entry => optionalEqual filter "id" (.str entry.id)
  | .spec key _ => key == textAt filter "spec_id"
  | .digest key _ => key == textAt filter "statement_digest"
  | .subject key _ => key == textAt filter "artifact_sha256"
  | .row owner _ _ => owner == caller
  | .openMiss owner keys _ _ => owner == caller && decide (keysValue keys = field filter "keys")
  | .idempotency owner key _ => owner == caller && key == textAt filter "key"

def entryId (value : Value) : EntryId :=
  ⟨textAt value "id", numberAt value "revision"⟩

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

/-! ### Items -/

def recordSnapshot (data : CandidateData) (reference : AnyRecordRef) (hash : Hash) :
    Except RuntimeError Value :=
  match readObject hash (.record reference) (data.observe (objectKey (.record reference))) with
  | .error error => .error (.object error)
  | .ok (.record _ payload) => .ok (.object [("record", refValue reference), ("payload", payload)])
  | .ok (.blob _) => .error (.object (.corrupt .graph))

def logicalSnapshot (root : SealedRoot) (logical : LogicalRef) (hash : Hash) :
    Except RuntimeError Value := recordSnapshot root.data (root.data.address logical) hash

/-- What one item of a page stands for. -/
inductive PageItem where
  | object (logical : LogicalRef)
  | record (reference : AnyRecordRef)
  | index (item : IndexItem)
  | entry (identity : EntryId)

def PageItem.value (root : SealedRoot) (hash : Hash) : PageItem → Except RuntimeError Value
  | .object logical => logicalSnapshot root logical hash
  | .record reference => recordSnapshot root.data reference hash
  | .index item => .ok (indexItemValue root.data.address item)
  | .entry identity => .ok (entryValue identity)

/-- A collection's members in its order. Audits, answers, rows + the catalog's names are objects of
the state that the view holds: a slot each. -/
inductive Members where
  | audits (items : Array Audit)
  | answers (items : Array Answer)
  | rows (items : Array Row)
  | catalog (items : Array EntryId)
  | attempts (items : Array AnyRecordRef)
  | index (items : Array IndexItem)
  | matched (items : Array EntryId)

namespace Members

def size : Members → Nat
  | .audits items => items.size
  | .answers items => items.size
  | .rows items => items.size
  | .catalog items => items.size
  | .attempts items => items.size
  | .index items => items.size
  | .matched items => items.size

def at? (members : Members) (position : Nat) : Option PageItem :=
  match members with
  | .audits items => items[position]?.map fun audit => .object (.audit audit.ordinal)
  | .answers items => items[position]?.map fun answer => .object (.answer answer.caller answer.id)
  | .rows items => items[position]?.map fun row => .object (.row row.caller row.id row.revision)
  | .catalog items => items[position]?.map fun identity => .object (.entry identity)
  | .attempts items => items[position]?.map .record
  | .index items => items[position]?.map .index
  | .matched items => items[position]?.map .entry

/-- Bytes that a cursor keeps for them beside its view (C20): the slots; of the names that the view
does not hold, their objects + longest texts too. -/
def retained : Members → Nat
  | .attempts items => 160 * items.size
  | .index items => 96 * items.size
  | .matched items => 224 * items.size
  | members => 8 * members.size

/-- The values from `position` on, at most `count`, up to the first with which their texts alone
pass `budget`: behind it no page fits. Beside each, the size of the texts up to it. -/
def values (members : Members) (root : SealedRoot) (hash : Hash) (budget : Nat) :
    (count position used : Nat) → Except RuntimeError (List (Value × Nat))
  | 0, _, _ => .ok []
  | count + 1, position, used => match members.at? position with
    | none => .ok []
    | some item => do
      let value ← item.value root hash
      let used := used + printSize value
      if budget < used then return [(value, used)]
      return (value, used) :: (← members.values root hash budget count (position + 1) (used + 1))

end Members

/-! ### Members of a collection -/

/-- The items under a history's node, its checks left out: an installed root's have passed them. -/
def historyItemsUnder : Nat → World → Value → List Value
  | 0, _, _ => []
  | fuel + 1, world, node => match objectRefOf node with
    | some (.record ref) => match world.records ref with
      | none => []
      | some payload =>
        if ref.kind = .segment then arrayAt payload "items"
        else (arrayAt payload "children").flatMap fun edge =>
          historyItemsUnder fuel world (field edge "object")
    | _ => []

/-- The caller's current rows in the order of their ids, from the root's index. -/
def currentRowsOf (rows : RowIndex) (caller : String) (filter : Value) : Array Row :=
  let wanted := member filter "state"
  rows.foldl (fun found key revisions => match revisions with
    | [] => found
    | row :: _ =>
      if key.1 == caller && (match wanted with
        | none => true | some state => decide (Value.str (rowStateName row.state) = state)) then
        found.push row
      else found) #[]

/-- The record of each numbered attempt's latest event at `row`'s revision, the newest first. -/
private def latestAttempts (root : SealedRoot) (row : Row) (hash : Hash) :
    Except RuntimeError (List AnyRecordRef) := do
  let snapshot ← logicalSnapshot root (.row row.caller row.id row.revision) hash
  -- Eight levels of nodes, then the segments; the n-th item = the record of event n.
  let records := (historyItemsUnder 9 root.data.world
    (field (field (field snapshot "payload") "attempts") "root")).toArray
  let latest := (row.attempts.filter fun attempt =>
    latestAttempt row.attempts attempt.number == some attempt).mergeSort
      (fun a b => b.number ≤ a.number)
  latest.mapM fun attempt => match (records[attempt.event - 1]?).bind objectRefOf with
    | some (.record reference) => .ok reference
    | _ => .error (.object (.corrupt .graph))

/-- The members that `owner` stores for a match collection, no name twice. -/
def storedMatches (data : CandidateData) (caller collection : String) (filter : Value)
    (owner : Option BlobRef) (hash : Hash) : Except RuntimeError (List EntryId) := do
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
  return members

/-- The keys that every member of a match collection answers. -/
private def selectedKeys (collection : String) (filter : Value) : Keys :=
  let keys := field filter "keys"
  let named := if collection = "other_matches" then keys else
    let key := textAt filter "key_name"
    .object [(key, field keys key)]
  ⟨(member named "spec_id").bind Value.asStr?, (member named "artifact_sha256").bind Value.asStr?,
    (member named "statement_digest").bind Value.asStr?⟩

/-- An entry of the state that answers the keys + is not the hit itself. -/
private def matchFits (entryAt : EntryId → Option Entry) (collection : String) (filter : Value)
    (selected : Keys) (identity : EntryId) : Bool :=
  match entryAt identity with
  | none => false
  | some entry => !decide (collection = "other_matches" ∧
      identity = entryId (field filter "hit")) && decide (keyMatches selected entry)

/-- The members of a match collection, each checked against the filter; `entryAt` = the state's. -/
private def matchedMembers (entryAt : EntryId → Option Entry) (data : CandidateData)
    (caller collection : String) (filter : Value) (owner : Option BlobRef) (hash : Hash) :
    Except RuntimeError (List EntryId) := do
  if collection = "other_matches" ∧ (entryAt (entryId (field filter "hit"))).isNone then
    throw (.semantic .missingEntry)
  let members ← storedMatches data caller collection filter owner hash
  if ¬ members.all (matchFits entryAt collection filter (selectedKeys collection filter)) then
    throw (.semantic .invalid)
  return members

/-- The members of a collection, or what refuses it. `data` holds the stored members that `owner`
names (a match collection). -/
def readMembers (root : SealedRoot) (data : CandidateData) (caller collection : String)
    (filter : Value) (owner : Option BlobRef) (hash : Hash) : Except RuntimeError Members := do
  if ¬ ScalarDenotes .token (.str caller) ∨ ¬ collectionFilterValid collection filter ∨
      ¬ JsonValid filter then throw (.semantic .invalid)
  if collection ∈ ["other_matches", "key_matches"] then
    let entries := groupsOf (fun entry => genKey (.entry entry.identity)) root.state.entries
    let entryAt := fun identity => (entries.at (genKey (.entry identity))).head?
    return .matched (← matchedMembers entryAt data caller collection filter owner hash).toArray
  if collection = "attempts" then
    let some row := ((root.rows.get? (caller, textAt filter "row")).getD []).find? (fun row =>
      row.revision == numberAt filter "revision") | throw (.semantic .missingRow)
    return .attempts (← latestAttempts root row hash).toArray
  let state := root.state
  if let some error := collectionMissingTarget state caller collection filter then
    throw (pinError error)
  if let some kind := internalKind collection then
    return .index ((index state kind).filter (matchesIndex caller filter)).toArray
  match collection with
  | "requests" =>
    return .audits (state.audits.filter fun audit => audit.context.actor.caller == caller).toArray
  | "answers" =>
    return .answers (state.answers.filter fun answer => answer.caller == caller).toArray
  | "changes" =>
    -- The n-th revision has the sequence number n.
    return .rows ((state.revisions.drop (numberAt filter "since")).filter fun row =>
      row.caller == caller).toArray
  | "catalog" =>
    return .catalog ((index state .entryHeads).filterMap fun item => match item with
      | .entryHead identity => some identity | _ => none).toArray
  | "rows" => return .rows (currentRowsOf root.rows caller filter)
  | _ => throw (.semantic .invalid)

end Fvapi.Store
