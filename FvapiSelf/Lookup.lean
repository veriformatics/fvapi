import FvapiSpec.Lookup

/-! What a lookup promises (contract `docs/contracts/U5-lookup.md` L12), for every root that a store
shows its readers (`Ground`, `Shown`) + every request that its route lets through. That `lookup`
submits the command of its own plan, answers by that plan, its own ticket + its own cursors, +
starts over on `stale_basis` alone = tested (L13). -/
namespace FvapiSelf.Lookup

open Fvapi.Json (Value)
open Fvapi.Store (BoundCollection ReadPin SealedRoot)
open FvapiSpec.Lookup FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreReads
open FvapiSpec.StoreModel (toBytes toEntryId toKeys toState)

/-- It finds the revisions that hold the keys, each once, in their order; no other list is that. -/
def Finds : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (root : SealedRoot) (keys : Fvapi.Store.Keys),
    Ground hash dir limits engine → Shown hash dir root → (toKeys keys).Nonempty →
    let found := (root.shelf.lookup keys).map toEntryId
    Ranked (toState root.state) (toKeys keys) found ∧
      ∀ other, Ranked (toState root.state) (toKeys keys) other → other = found

/-- All that an answer tells but its row + its cursors comes from one root: the first one in the
order with its own proof, or nothing where nothing is; each list whole, behind its first page too
(`Followed`), with its count. -/
def Tells : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (root : SealedRoot) (pin : ReadPin) (ask : Fvapi.Lookup.Ask)
      (order : Keys → List EntryId) (made : Fvapi.Lookup.Plan),
    Ground hash dir limits engine → Viewed limits engine (Shown hash dir) root pin → Proper ask →
    Orders (toState root.state) order → Fvapi.Lookup.plan hash root pin ask = .ok made →
    RelatedLists (fun list (first : BoundCollection × Fvapi.Store.Page) => ∀ cell,
        Chosen hash limits engine (Shown hash dir) cell (list.query (caller ask)) none
          ⟨numeral (cell.opened + 1), root, list.query (caller ask), some list.found⟩
          first.1 0 first.2)
      (listings ask order) made.lists ∧
    ∀ cursors told, made.reply ask cursors told = reply (toState root.state) ask order cursors
      (field (field (field told "result") "row") "payload")

/-- What goes on record with it is made of the same: the same keys, the same first one | nothing,
the root it was found in; a hit's offer. -/
def Notes : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (root : SealedRoot) (pin : ReadPin) (ask : Fvapi.Lookup.Ask)
      (order : Keys → List EntryId) (made : Fvapi.Lookup.Plan),
    Ground hash dir limits engine → Shown hash dir root → Proper ask →
    Orders (toState root.state) order → Fvapi.Lookup.plan hash root pin ask = .ok made →
    (order (toKeys ask.keys) = [] → made.sources = ask.sources ∧
      Records (Convert.hash hash) ask (toState root.state) none none made.command) ∧
    ∀ pick others, order (toKeys ask.keys) = pick :: others → ∃ entry offered bytes,
      entryAt (toState root.state) pick = some entry ∧
      made.sources = ask.sources ++ [.record .deliveryReceipt bytes] ∧
      Offers (Convert.hash hash) ask.context [] (toState root.state) entry offered made.command
        (toBytes bytes) ∧
      Records (Convert.hash hash) ask (toState root.state) (some pick) (some offered) made.command

/-- It is still so when the store decides: whatever its runs + the commands before it have done
since, where its command is accepted, the answer on record names the first one in the order over the
state at its own place, nothing where nothing is; a row goes with a miss alone. -/
def Settled : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (root : SealedRoot) (pin : ReadPin) (ask : Fvapi.Lookup.Ask)
      (made : Fvapi.Lookup.Plan) (now : Nat) (address : AddressMap) (more tape : List Entropy)
      (before after : State) (objects : ObjectObservations) (earlier later : List Value)
      (outcomes : List (Except DecisionError FvapiSpec.StoreServe.Outcome))
      (outcome : FvapiSpec.StoreServe.Outcome),
    Ground hash dir limits engine → Shown hash dir root → Proper ask →
    Fvapi.Lookup.plan hash root pin ask = .ok made →
    Since (Convert.hash hash) (toState root.state) before →
    FvapiSpec.StoreServe.Settles (Convert.hash hash) now address more before objects
      (earlier ++ made.command :: later) tape after outcomes →
    outcomes[earlier.length]? = some (.ok outcome) →
    ∃ state left found answer row,
      FvapiSpec.StoreServe.Serves (Convert.hash hash) now address left before objects earlier tape
        state (outcomes.take earlier.length) ∧
      Ranked state (toKeys ask.keys) found ∧ outcome.result = .answer answer row ∧
      answer.result = .lookup (toKeys ask.keys) found.head? ∧ (row.isSome ↔ found = [])

/-- Every page of a list shows the entries from its place on, in the list's order, with the list's
count, a cursor exactly where more follow. So whoever goes on from the first one until none comes
has had each entry once, whatever was committed meanwhile. -/
def Followed : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (cell : Cell) (opening : Opening) (found : List EntryId),
    Ground hash dir limits engine → Cells hash limits engine (Shown hash dir) cell →
    opening.found = some found →
    (∀ page ∈ cell.told, page.opening = opening →
      Fvapi.Lookup.matchesReply page.value =
          matchesText found.length ((run page found).map entryValue) page.next ∧
        (page.next = none ↔ found.length ≤ page.ends)) ∧
    ∀ trail, Trail 0 trail → (∀ page ∈ trail, page ∈ cell.told ∧ page.opening = opening) →
      (trail.map fun page => run page found).flatten = found

/-- So does every page of the catalog, whose list = of each entry its newest revision, by the ids.
An entry is found by its id, the newest one, or by its number too. -/
def Catalogs : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String), Ground hash dir limits engine →
    (∀ (cell : Cell) (one : Told), Cells hash limits engine (Shown hash dir) cell →
      one ∈ cell.told → one.opening.query.collection = "catalog" →
      let state := toState one.opening.root.state
      ∃ entries : List Entry,
        entries.Pairwise (fun a b => a.identity.id < b.identity.id) ∧
        (∀ entry, entry ∈ entries ↔ Meant state entry.identity.id none entry) ∧
        (∀ page ∈ cell.told, page.opening = one.opening →
          Fvapi.Lookup.catalogReply page.value =
              catalogText state.counters.catalog ((run page entries).map Entry.payload) page.next ∧
            (page.next = none ↔ entries.length ≤ page.ends)) ∧
        ∀ trail, Trail 0 trail →
          (∀ page ∈ trail, page ∈ cell.told ∧ page.opening = one.opening) →
          (trail.map fun page => run page entries).flatten = entries) ∧
    (∀ root id number, Shown hash dir root →
      ∀ entry, (Fvapi.Lookup.SealedRoot.revision? root id number).map
          FvapiSpec.StoreModel.toEntry = some entry ↔
        Meant (toState root.state) id number entry) ∧
    ∀ payload, Fvapi.Lookup.described payload = entryText payload

/-- Which bytes there are to give. An archive: exactly where a revision of an entry has one of that
name, + then the store's own bytes of this SHA-256, as many as the entry says; no other blob. A
piece: what such an archive says of it. -/
def Gives : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (root : SealedRoot), Ground hash dir limits engine → Shown hash dir root →
    (∀ sha256, ArchiveKnown (fun bytes => (hash bytes).hex) (Convert.world root.data.world)
      (toState root.state).entries sha256 (Fvapi.Lookup.SealedRoot.archive? root sha256)) ∧
    ∀ archive sha256, PieceKnown (fun bytes => (hash bytes).hex)
      (Fvapi.Lookup.SealedRoot.archive? root archive) sha256
      (Fvapi.Lookup.SealedRoot.piece hash root archive sha256)

/-- A reply of the two match routes takes no more than 262,144 bytes, its cursors included, so its
lists are cut at their number of entries alone: an answer shows the first ones (`Tells`), each page
behind it as many as are asked for. A reply of the catalog takes no more than 1,048,576 bytes, or
it holds a single entry. -/
def Bounded : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String), Ground hash dir limits engine →
    (∀ (root : SealedRoot) (pin : ReadPin) (ask : Fvapi.Lookup.Ask) (made : Fvapi.Lookup.Plan)
        (cursors : List (Option String)) (told : Value),
      Viewed limits engine (Shown hash dir) root pin → Proper ask →
      Fvapi.Lookup.plan hash root pin ask = .ok made →
      (∀ cursor ∈ cursors, ∀ handle ∈ cursor, Hex 32 handle) →
      (made.hit = none → Denotes (payloadSchema .rowRevision)
        (field (field (field told "result") "row") "payload")) →
      (FvapiSpec.Json.canonical (made.reply ask cursors told).body).length ≤ 262144) ∧
    ∀ (cell : Cell) (page : Told), Cells hash limits engine (Shown hash dir) cell →
      page ∈ cell.told →
      (∀ found, page.opening.found = some found → page.query.budget = Fvapi.Lookup.budget →
        arrayAt page.value "items" =
          ((found.drop page.position).take page.query.limit).map entryValue ∧
        (FvapiSpec.Json.canonical (Fvapi.Lookup.matchesReply page.value)).length ≤ 262144) ∧
      (page.opening.query.collection = "catalog" →
        page.query.budget = Fvapi.Lookup.catalogBudget →
        (FvapiSpec.Json.canonical (Fvapi.Lookup.catalogReply page.value)).length ≤ 1048576 ∨
          (arrayAt (Fvapi.Lookup.catalogReply page.value) "entries").length = 1)

end FvapiSelf.Lookup
