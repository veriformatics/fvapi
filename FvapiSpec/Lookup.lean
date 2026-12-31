import Fvapi.Lookup
import FvapiSpec.Bundle
import FvapiSpec.StoreReads
import FvapiSpec.StoreServe

/-! Which entries of a library answer a caller's keys, in which order, what is told of them, what
goes on record (contract `docs/contracts/U5-lookup.md` L1–L10; `docs/api.md` § Ranking, Routes).
-/
namespace FvapiSpec.Lookup

open Fvapi.Json FvapiSpec.Store
open FvapiSpec.StoreModel (toBytes toKeys)

/-! ## The entries + their order (L1, L2) -/

/-- L1: every revision on record that holds each supplied key, one that a newer one has replaced
too. -/
def Candidate (state : State) (keys : Keys) (entry : Entry) : Prop :=
  entry ∈ state.entries ∧ keyMatches keys entry

/-- What it proves. -/
def targets (entry : Entry) : List Value := arrayAt entry.payload "targets"

/-- It proves all that the other one does + more. -/
def Above (entry other : Entry) : Prop := (∀ target ∈ targets other, target ∈ targets entry) ∧
  ∃ target ∈ targets entry, target ∉ targets other

/-- What stays of `all` once its first layers are gone. A layer = those of what is left that nothing
left is above. -/
def Left (all : Entry → Prop) : (layers : Nat) → Entry → Prop
  | 0, entry => all entry
  | layers + 1, entry => Left all layers entry ∧
      ∃ other, Left all layers other ∧ Above other entry

def InLayer (all : Entry → Prop) (layer : Nat) (entry : Entry) : Prop :=
  Left all layer entry ∧ ¬ Left all (layer + 1) entry

/-- L2: by layers, in a layer the newest revision first, then the lowest id. -/
def Before (all : Entry → Prop) (first second : Entry) : Prop :=
  ∃ i j, InLayer all i first ∧ InLayer all j second ∧
    (i < j ∨ i = j ∧ (second.identity.revision < first.identity.revision ∨
      second.identity.revision = first.identity.revision ∧
        first.identity.id < second.identity.id))

/-- These are the candidates, each once, in their order. -/
def Ranked (state : State) (keys : Keys) (found : List EntryId) : Prop :=
  ∃ entries : List Entry, found = entries.map Entry.identity ∧
    (∀ entry, entry ∈ entries ↔ Candidate state keys entry) ∧
    entries.Pairwise (Before (Candidate state keys))

/-- The orders of a state, for any keys. -/
def Orders (state : State) (order : Keys → List EntryId) : Prop :=
  ∀ keys, keys.Nonempty → Ranked state keys (order keys)

/-! ## A request -/

/-- What the route lets through. -/
structure Proper (ask : Fvapi.Lookup.Ask) : Prop where
  keys : (toKeys ask.keys).Valid
  nonempty : (toKeys ask.keys).Nonempty
  limit : 0 < ask.limit ∧ ask.limit ≤ 1000
  /-- Who asks, when it was received, its content (V04a). -/
  context : Denotes StoreServe.contextSchema ask.context ∧ FvapiSpec.Json.Valid ask.context

/-- Each supplied key by its name, with its text, alone. -/
def each (keys : Keys) : List (String × String × Keys) :=
  (keys.spec.toList.map fun key => ("spec_id", key, ⟨some key, none, none⟩)) ++
  (keys.artifact.toList.map fun key => ("artifact_sha256", key, ⟨none, some key, none⟩)) ++
  keys.statement.toList.map fun key => ("statement_digest", key, ⟨none, none, some key⟩)

/-! ## What is told (L3, L8, L10) -/

/-- A list that goes with an answer: the collection that its pages are read from (V12), its entries
in their order, the most of them that the answer itself shows. -/
structure Listing where
  collection : Collection
  filters : Value
  found : List EntryId
  first : Nat

/-- A hit has one: the other matches. A miss has one for each key: all that match this key alone. -/
def listings (ask : Fvapi.Lookup.Ask) (order : Keys → List EntryId) : List Listing :=
  let keys := toKeys ask.keys
  let filters (more : String × Value) := jsonObject [("keys", keysValue keys), more]
  match order keys with
  | hit :: others => [⟨.otherMatches, filters ("hit", entryValue hit), others, ask.limit⟩]
  | [] => (each keys).map fun (name, _, key) =>
    ⟨.keyMatches, filters ("key_name", .str name), order key, 100⟩

/-- The asker of a request. -/
def caller (ask : Fvapi.Lookup.Ask) : String := textAt (field ask.context "actor") "caller_id"

/-- What the store is asked for to have its first page. -/
def Listing.query (list : Listing) (caller : String) : Fvapi.Store.PageQuery where
  caller
  collection := StoreReads.collectionName list.collection
  filter := list.filters
  limit := list.first
  budget := 262144

/-- What an answer says of a list: how many it holds, the first of them, the cursor to the rest. -/
def Listing.shown (list : Listing) (count items : String) (cursor : Option String) :
    List (String × Value) :=
  [(count, .int list.found.length), (items, .arr ((list.found.take list.first).map entryValue))] ++
    optionalValue "next_cursor" .str cursor

/-- Where an entry's finished proof is, by its payload. -/
def bundleText (payload : Value) : Value :=
  let archive := field payload "archive"
  jsonObject [("sha256", field archive "sha256"),
    ("path", .str ("/v1/bundles/" ++ textAt archive "sha256")),
    ("packed_bytes", field archive "bytes"), ("unpacked_bytes", field payload "unpacked_bytes")]

/-- The answer over `state`; `cursors` = one for each list, if it goes on, `row` = the payload of a
miss's row. -/
def reply (state : State) (ask : Fvapi.Lookup.Ask) (order : Keys → List EntryId)
    (cursors : List (Option String)) (row : Value) : Fvapi.Lookup.Reply :=
  let keys := toKeys ask.keys
  let lists := (listings ask order).zip cursors
  match (order keys).head?.bind (entryAt state) with
  | some entry => ⟨200, jsonObject ([("outcome", .str "hit"), ("entry", .str entry.identity.id),
      ("revision", .int entry.identity.revision), ("bundle", bundleText entry.payload)] ++
      lists.map fun (list, cursor) =>
        ("other_matches", jsonObject (list.shown "count" "items" cursor)))⟩
  | none => ⟨404, jsonObject [("error", .str "miss"), ("detail", .str "no entry holds every key"),
      ("keys", .arr (((each keys).zip lists).map fun ((name, key, _), list, cursor) =>
        jsonObject ([("key", .str name), ("value", .str key)] ++
          list.shown "matched_count" "matched" cursor))),
      ("row", jsonObject [("id", field row "id"), ("state", field row "state")])]⟩

/-- A page behind such a cursor. -/
def matchesText (count : Nat) (items : List Value) (cursor : Option String) : Value :=
  jsonObject ([("count", .int count), ("items", .arr items)] ++
    optionalValue "next_cursor" .str cursor)

/-- What a page that is told shows of its list: from its place on, up to where it ends. -/
def run {α : Type} (page : StoreReads.Told) (list : List α) : List α :=
  (list.drop page.position).take (arrayAt page.value "items").length

/-- What the catalog says of an entry, by its payload. -/
def entryFields (payload : Value) : List (String × Value) := [
  ("id", field payload "id"), ("revision", field payload "revision"),
  ("title", field payload "title"), ("claim", field payload "claim"),
  ("subject", field payload "subject"), ("targets", field payload "targets"),
  ("toolchain", field payload "toolchain"), ("licence_spdx", field payload "licence_spdx"),
  ("terms", field payload "terms"), ("kind", field payload "entry_kind"),
  ("has_checker", .bool (member payload "checker").isSome)] ++
  optionalValue "code" id (member payload "code")

/-- A page of the catalog over a state with `revision`, of the entries with these `payloads`. -/
def catalogText (revision : Nat) (payloads : List Value) (cursor : Option String) : Value :=
  jsonObject ([("catalog_revision", .int revision),
    ("entries", .arr (payloads.map fun payload => jsonObject (entryFields payload)))] ++
    optionalValue "next_cursor" .str cursor)

/-- One entry, by its payload. -/
def entryText (payload : Value) : Value := jsonObject (entryFields payload ++
  optionalValue "checker" id (member payload "checker") ++
  [("bundle", bundleText payload), ("admitted_ms", field payload "admitted_ms")])

/-- The entry that is meant by this id + this number, by the id alone the newest one. -/
def Meant (state : State) (id : String) (number : Option Nat) (entry : Entry) : Prop :=
  entry ∈ state.entries ∧ entry.identity.id = id ∧ match number with
    | some number => entry.identity.revision = number
    | none => ∀ other ∈ state.entries, other.identity.id = id →
        other.identity.revision ≤ entry.identity.revision

/-! ## Bundles (`docs/contracts/U8-bundles.md` C1) -/

/-- An entry's archive, by its name + its size. -/
def archived (entry : Entry) : Value := field entry.payload "archive"

/-- What there is under a name: nothing where no entry has an archive of that name; else the bytes
that the store holds under it, of this SHA-256, as many as each such entry says. -/
def ArchiveKnown (hash : ByteArray → String) (world : World) (entries : List Entry)
    (sha256 : String) : Option ByteArray → Prop
  | none => ∀ entry ∈ entries, textAt (archived entry) "sha256" ≠ sha256
  | some bytes => hash bytes = sha256 ∧
      world.bytes (.blob ⟨⟨sha256⟩, bytes.size⟩) = some bytes.data.toList ∧
      (∃ entry ∈ entries, textAt (archived entry) "sha256" = sha256) ∧
      ∀ entry ∈ entries, textAt (archived entry) "sha256" = sha256 →
        field (archived entry) "bytes" = .int bytes.size

/-- These bytes are a bundle's archive (B2). -/
def Packs (hash : ByteArray → String) (bytes : ByteArray) (bundle : Fvapi.Bundle.Bundle) : Prop :=
  FvapiSpec.Bundle.Whole hash bundle ∧
    bytes.data.toList = FvapiSpec.Bundle.archive (FvapiSpec.Bundle.content bundle)

/-- What is known of a piece, `archive` = the bytes under the name of its archive: its size where
that is a bundle whose manifest speaks of it. -/
inductive PieceKnown (hash : ByteArray → String) (archive : Option ByteArray) (sha256 : String) :
    Fvapi.Lookup.Piece → Prop
  | noArchive : archive = none → PieceKnown hash archive sha256 .missing
  | damaged {bytes : ByteArray} : archive = some bytes → (∀ bundle, ¬Packs hash bytes bundle) →
      PieceKnown hash archive sha256 .damaged
  | unnamed {bytes : ByteArray} {bundle : Fvapi.Bundle.Bundle} : archive = some bytes →
      Packs hash bytes bundle → (∀ each ∈ bundle.manifest.exports, sha256 ∉ each.pieces) →
      PieceKnown hash archive sha256 .missing
  | found {bytes : ByteArray} {bundle : Fvapi.Bundle.Bundle} {each : Fvapi.Bundle.Export}
      {place : Nat} : archive = some bytes → Packs hash bytes bundle →
      each ∈ bundle.manifest.exports → each.pieces[place]? = some sha256 →
      PieceKnown hash archive sha256 (.found (FvapiSpec.Bundle.sizeAt each place))

/-! ## What goes on record (L4, L6, L9) -/

/-- What an answer offers: this archive of this entry, then `more`, under these terms, to the
request that `audit` keeps; not that anything was handed over or checked. -/
def offer (context : Value) (entry : Entry) (admission : Value) (audit : AnyRecordRef)
    (more : List Value) : Value :=
  let actor := field context "actor"
  jsonObject [("event", .str "reference_issued"), ("request", refValue audit),
    ("entry", entryValue entry.identity),
    ("offered", .arr (field entry.payload "archive" :: more)),
    ("terms", field entry.payload "terms"), ("profile", field admission "profile"),
    ("caller_id", field actor "caller_id"), ("principal", field actor "principal"),
    ("credential_id", field actor "credential_id"), ("scope", field actor "scope"),
    ("policy", field actor "policy"), ("at_ms", field context "received_ms")]

/-- The lookup that the writer decides at the place `operation`: these keys, answered with `pick`
over `state`. -/
def recorded (ask : Fvapi.Lookup.Ask) (state : State) (operation : Nat) (pick : Option EntryId)
    (content : Value) (issuance : Option Value) : Lookup where
  context := ⟨StoreServe.actorAt (field ask.context "actor"), numberAt ask.context "received_ms",
    content⟩
  keys := toKeys ask.keys
  basis := ⟨state.store, state.generation, state.counters.operation, operation,
    state.counters.catalog⟩
  expectedCatalog := state.counters.catalog
  selected := pick
  issuance

/-- A command stands for it, whatever state its turn comes to: it has its form, + with what its
references lead to it reads as that lookup. -/
def Records (hash : Hash) (ask : Fvapi.Lookup.Ask) (state : State) (pick : Option EntryId)
    (offered : Option Value) (command : Value) : Prop :=
  (∃ schema, StoreServe.commandSchema command = some schema ∧ Denotes schema command) ∧
  ∀ load address turn content,
    load .requestContent (field ask.context "content") = .ok content →
    (∀ receipt ∈ offered, load .deliveryReceipt (field command "issuance") = .ok receipt) →
    StoreServe.commandAt hash load address turn command =
      .ok (.lookup (recorded ask state turn.counters.operation pick content offered))

/-- What comes with such an answer's command: the record of its offer, by the name that the command
calls it. -/
def Offers (hash : Hash) (context : Value) (more : List Value) (state : State) (entry : Entry)
    (offered command : Value) (bytes : Bytes) : Prop :=
  ∃ audit admission, StoreServe.owedAudit command = some audit ∧
    (entry.identity, admission) ∈ state.admissions ∧
    offered = offer context entry admission ⟨.requestRecord, hash audit, audit.length⟩ more ∧
    RecordEncoding .deliveryReceipt offered bytes ∧
    field command "issuance" = refValue ⟨.deliveryReceipt, hash bytes, bytes.length⟩

/-- The states of a store from `start` on, whatever its runs have been asked for. -/
inductive Since (hash : Hash) (start : State) : State → Prop
  | here : Since hash start start
  | run {before after : State} {now : Nat} {address : AddressMap} {more tape : List Entropy}
      {objects : ObjectObservations} {commands : List Value}
      {outcomes : List (Except DecisionError StoreServe.Outcome)} : Since hash start before →
      StoreServe.Settles hash now address more before objects commands tape after outcomes →
      Since hash start after

end FvapiSpec.Lookup
