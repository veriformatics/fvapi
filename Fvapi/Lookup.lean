import Fvapi.Bundle.Read
import Fvapi.Hash.Sha256
import Fvapi.Store.Discovery
import Fvapi.Store.Engine

/-! What the library answers over a running store (contract `docs/contracts/U5-lookup.md` part L):
the lookup, the pages behind its lists, the catalog, one entry. `plan` + the projections decide, the
rest hands them the engine; the replies = `docs/api.md` § Routes. -/
namespace Fvapi.Lookup

open Fvapi.Json Fvapi.Store

/-- A lookup as its route hands it on. -/
structure Ask where
  /-- One at least, a digest's tag a known one. -/
  keys : Keys
  /-- Of other matches on the first page. -/
  limit : Nat
  /-- A command's `context` (V04a): who asks, since when, for what; `sources` = what it names. -/
  context : Value
  sources : List Session.Source

/-- A reply of a match route fits in it whatever its lists hold ⇒ they are cut by count alone. -/
def budget : Nat := 262144

/-- The most of a key's matches that a miss shows at once. -/
def shown : Nat := 100

/-- The supplied keys, each alone, in the order of a miss's lists. -/
def single (keys : Keys) : List (String × String × Keys) :=
  (keys.spec.toList.map fun key => ("spec_id", key, { spec := some key })) ++
  (keys.artifact.toList.map fun key => ("artifact_sha256", key, { artifact := some key })) ++
  keys.statement.toList.map fun key => ("statement_digest", key, { statement := some key })

/-- Everything that an answer says but what its commit + its cursors bring; `none` = a miss. `plan`
alone makes one (L6). -/
structure Plan where
  private mk ::
  hit : Option Entry
  /-- A hit's other matches | a miss's matches, key by key. -/
  lists : List (BoundCollection × Page)
  sources : List Session.Source
  command : Value

/-- What the answer to `command` offers goes on record with it, beside the audit of the command that
the store itself writes (P17, C02): the entry's archive, then `more`. -/
def receipt (hash : Hash) (root : SealedRoot) (entry : Entry) (command : Value)
    (more : List Value := []) : Except RuntimeError Store.Bytes := do
  let some audit := DevCommand.answerAudit command | throw (.semantic .invalid)
  let admission ← logicalSnapshot root (.admission entry.identity) hash
  let context := field command "context"
  let actor := field context "actor"
  let same (name : String) := (name, field actor name)
  return encodeRecord .deliveryReceipt (.object [("event", .str "reference_issued"),
    ("request", refValue ⟨.requestRecord, hash audit, audit.size⟩),
    ("entry", entryValue entry.identity), ("offered", .arr (field entry.payload "archive" :: more)),
    ("terms", field entry.payload "terms"),
    ("profile", field (field admission "payload") "profile"), same "caller_id", same "principal",
    same "credential_id", same "scope", same "policy", ("at_ms", field context "received_ms")])

/-- L1–L4, L6, L9 over one root: what is recorded + what is told, made together. -/
def plan (hash : Hash) (root : SealedRoot) (pin : ReadPin) (ask : Ask) :
    Except RuntimeError Plan := do
  let state := root.state
  let keys := keysValue ask.keys
  let listed (collection : String) (more : String × Value) (limit : Nat) :=
    pin.matched hash { caller := textAt (field ask.context "actor") "caller_id", collection
                       filter := .object [("keys", keys), more], limit, budget }
  let command (more : List (String × Value)) : Value := .object (more ++ [
    ("context", ask.context), ("keys", keys),
    ("basis", .object [("store_id", .str state.store), ("generation", .int state.generation),
      ("operation", .int state.counters.operation),
      ("catalog_revision", .int state.counters.catalog)]),
    ("expected_catalog_revision", .int state.counters.catalog)])
  match root.shelf.lookup ask.keys with
  | [] =>
    let lists ← (single ask.keys).mapM fun (name, _, key) =>
      listed "key_matches" ("key_name", .str name) shown (root.shelf.lookup key)
    return ⟨none, lists, ask.sources, command [("type", .str "lookup-miss")]⟩
  | first :: others =>
    let some entry := root.shelf.entry? first | throw (.object (.corrupt .graph))
    let named := [("type", .str "lookup-hit"), ("entry", entryValue first)]
    let bytes ← receipt hash root entry (command named)
    let list ← listed "other_matches" ("hit", entryValue first) ask.limit others
    return ⟨some entry, [list], ask.sources ++ [.record .deliveryReceipt bytes],
      command (("issuance", refValue ⟨.deliveryReceipt, hash bytes, bytes.size⟩) :: named)⟩

structure Reply where
  status : Nat
  body : Value

/-- What a reply says of an entry's archive. -/
def bundle (payload : Value) : Value :=
  let archive := field payload "archive"
  .object [("sha256", field archive "sha256"),
    ("path", .str ("/v1/bundles/" ++ textAt archive "sha256")),
    ("packed_bytes", field archive "bytes"), ("unpacked_bytes", field payload "unpacked_bytes")]

/-- What an answer shows of a list; `cursor` leads to the rest. -/
private def shows (count items : String) (page : Page) (cursor : Option String) :
    List (String × Value) :=
  [(count, .int page.total), (items, .arr page.items)] ++
    optionalValue "next_cursor" Value.str cursor

/-- L3: `cursors` = one for each list, `told` = what the store says of the command (V04b). -/
def Plan.reply (plan : Plan) (ask : Ask) (cursors : List (Option String)) (told : Value) : Reply :=
  let lists := (plan.lists.map Prod.snd).zip cursors
  match plan.hit with
  | some entry => ⟨200, .object ([("outcome", .str "hit"), ("entry", .str entry.identity.id),
      ("revision", .int entry.identity.revision), ("bundle", bundle entry.payload)] ++
      lists.map fun (page, cursor) =>
        ("other_matches", .object (shows "count" "items" page cursor)))⟩
  | none =>
    let row := field (field (field told "result") "row") "payload"
    ⟨404, .object [("error", .str "miss"), ("detail", .str "no entry holds every key"),
      ("keys", .arr (((single ask.keys).zip lists).map fun ((name, key, _), page, cursor) =>
        .object ([("key", .str name), ("value", .str key)] ++
          shows "matched_count" "matched" page cursor))),
      ("row", .object [("id", field row "id"), ("state", field row "state")])]⟩

/-- Why there is no answer. -/
structure Failure where
  error : Value
  /-- One may be on record all the same. -/
  unsure : Bool := false

private def failed {α : Type} (error : RuntimeError) (unsure : Bool := false) : Except Failure α :=
  .error ⟨DevRender.runtimeError error, unsure⟩

/-- The caller has no more time. -/
private def late : RuntimeError := .busy "time"

/-- L4–L7. An admission between the root + the commit starts it over, as often as `attempts` lets.
`still`: the caller's time is not over; behind it nothing is begun, submitted or told. -/
def lookup (engine : Engine) (ask : Ask) (still : IO Bool) :
    (attempts : Nat) → IO (Except Failure Reply)
  | 0 => return failed (.busy "catalog")
  | attempts + 1 => do
    unless ← still do return failed late
    let (plan, cursors) ← match ← engine.opening fun root pin => do
        let made ← plan sha256 root pin ask
        return (made, made.lists) with
      | .error error => return failed error
      | .ok found => pure found
    unless ← still do return failed late
    match ← engine.submit plan.sources plan.command with
    | .error error => return failed error
    | .ok ticket => match ← IO.wait ticket.answer with
      | some (.settled told _) => match member told "error" with
        | none =>
          unless ← still do return failed late (unsure := true)
          return .ok (plan.reply ask cursors told)
        | some error =>
          if textAt error "tag" == "stale_basis" then lookup engine ask still attempts
          else return .error ⟨error, textAt error "status" == "indeterminate"⟩
      | some (.refused error) => return .error ⟨error, false⟩
      | _ => return failed .unavailable (unsure := true)

/-- What a page of a list says, by the store's own text for it (V13). -/
def matchesReply (page : Value) : Value :=
  .object ([("count", field page "total"), ("items", field page "items")] ++
    optionalValue "next_cursor" id (member page "next_cursor"))

/-- A page behind a cursor that a lookup gave out: the cursor knows the rest. -/
def further (engine : Engine) (caller cursor : String) (limit : Nat) :
    IO (Except RuntimeError Value) :=
  return (← engine.follow "matches" caller cursor limit budget).map matchesReply

/-! ### The catalog (L10) -/

private def told (payload : Value) : List (String × Value) :=
  (["id", "revision", "title", "claim", "subject", "targets", "toolchain", "licence_spdx",
      "terms"].map fun name => (name, field payload name)) ++
    [("kind", field payload "entry_kind"),
      ("has_checker", .bool (member payload "checker").isSome)] ++
    optionalValue "code" id (member payload "code")

/-- An entry's revision by its record. -/
def described (payload : Value) : Value := .object (told payload ++
  optionalValue "checker" id (member payload "checker") ++
  [("bundle", bundle payload), ("admitted_ms", field payload "admitted_ms")])

/-- The most of the records' texts on one page of the catalog, but for a first one that is longer.
-/
def catalogBudget : Nat := 1048576

/-- What a page of the catalog says, by the store's own text for it (V13). -/
def catalogReply (page : Value) : Value := .object ([
  ("catalog_revision", field (field page "snapshot") "catalog_revision"),
  ("entries", .arr ((arrayAt page "items").map fun item =>
    .object (told (field item "payload"))))] ++
  optionalValue "next_cursor" id (member page "next_cursor"))

def catalog (engine : Engine) (caller : String) (cursor : Option String) (limit : Nat) :
    IO (Except RuntimeError Value) :=
  return (← match cursor with
    | none => engine.page { caller, collection := "catalog", filter := .object [], limit
                            budget := catalogBudget }
    | some cursor => engine.follow "catalog" caller cursor limit catalogBudget).map catalogReply

/-- This revision of an entry, its newest one without a number; `none` = there is none. -/
def SealedRoot.revision? (root : SealedRoot) (id : String) (number : Option Nat) : Option Entry :=
  match number, root.chunks.entryHeads.find? [.text id] with
  | some number, _ => root.shelf.entry? ⟨id, number⟩
  | none, some (.entryHead newest) => root.shelf.entry? newest
  | none, _ => none

def entry (engine : Engine) (id : String) (number : Option Nat) :
    IO (Except RuntimeError (Option Value)) :=
  engine.withRoot fun root _ => (SealedRoot.revision? root id number).map (described ·.payload)

/-! ### Bundles (`docs/contracts/U8-bundles.md` C1) -/

/-- The archive of this name, where a revision of an entry has it: no other blob is given. -/
def SealedRoot.archive? (root : SealedRoot) (sha256 : String) : Option Store.Bytes :=
  let has (entry : Entry) := textAt (field entry.payload "archive") "sha256" == sha256
  if root.state.entries.any has then match root.data.observe ⟨.blob, ⟨sha256⟩⟩ with
    | .bytes bytes => some bytes
    | _ => none
  else none

/-- What is known of a piece before its file is touched. -/
inductive Piece where
  /-- There is no such archive, or none that speaks of it. -/
  | missing
  /-- The archive is no bundle. -/
  | damaged
  | found (size : Nat)

/-- The piece of this name in that archive. -/
def SealedRoot.piece (hash : Hash) (root : SealedRoot) (archive sha256 : String) : Piece :=
  match SealedRoot.archive? root archive with
  | none => .missing
  | some bytes => match Bundle.read (hash · |>.hex) bytes with
    | .error _ => .damaged
    | .ok bundle => match Bundle.Manifest.pieceSize? bundle.manifest sha256 with
      | none => .missing
      | some size => .found size

end Fvapi.Lookup
