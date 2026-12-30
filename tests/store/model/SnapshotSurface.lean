import FvapiRef.Store.Collections
import Fvapi.Store.DevFixture
import FvapiSpec.StoreModel
import tests.store.model.LiveCheck
import FvapiRef.Store.Fixture
import FvapiRef.Store.Prepare
import FvapiRef.Store.Seal

open Fvapi.Store Fvapi.Json

private def expect (name : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"store-snapshot: {name}: PASS"
  else throw (IO.userError s!"store-snapshot: {name}: FAIL")

private def must {ε α : Type} (name : String) : Except ε α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError s!"store-snapshot: {name}: unexpected error")

private def same {α : Type} [DecidableEq α] (name : String) (first second : α) : IO Unit :=
  expect name (Decidable.decide (first = second))

private def limits : Limits := ⟨16, 16777216, 16777216, 8, 16777216, 8, 16777216,
  16777216, 16777216, 16, 16777216, 1000⟩

private def sampleId (n : Char) : String := String.ofList (List.replicate 32 n)

private def snapshot (root : SealedRoot) : SnapshotData := {
  instanceId := sampleId '1'
  root := ⟨root.reference.digest, root.reference.bytes⟩
  state := root.state
  address := root.data.address
  world := cacheWorld root.data.cache
  worldBinding := ⟨root.data.cache, rfl⟩ }

private def pageSize (items : List Value) (next : Bool) : Nat :=
  (Fvapi.Json.print (.arr items)).size + if next then 64 else 0

private def extendRoot (root : SealedRoot) : IO SealedRoot := do
  let some origin := root.state.origins.find? (fun origin => origin.kind == .request) |
    throw (IO.userError "store-snapshot: missing request origin")
  let some intent := origin.intent | throw (IO.userError "store-snapshot: missing request intent")
  let some audit := root.state.audits.find? (fun audit => audit.ordinal == origin.request) |
    throw (IO.userError "store-snapshot: missing request audit")
  let command := Command.request audit.context intent none
  let prepared ← must "extend.prepare" (decideBatchPrepared structuralPolicy sha256 root.state
    0 [.candidate (sampleId 'e')] root.data [command]
    (fun _ _ command => (Except.ok (.ok command) : Except Unit (Except DecisionError Command)))
    (fun before => prepareRecords historyHead? root.state.founder sha256 before))
  expect "extend.accepted" (prepared.outcomes.all Except.isOk)
  let frozen ← must "extend.seal_frozen" (sealBatch root.state.founder sha256 limits root
    prepared.state prepared.data 0)
  let sealed ← must "extend.seal" (sealBatchLive root.state.founder sha256 limits root
    prepared.state prepared.data 0)
  expect "extend.live_seal" (LiveCheck.agrees root.live.contains frozen sealed &&
    LiveCheck.exact sha256 root && LiveCheck.exact sha256 sealed)
  return sealed

private def controls (root : SealedRoot) : IO Unit := do
  let data := snapshot root
  let [first, second] := root.state.entries.map Entry.identity |
    throw (IO.userError "store-snapshot: fixture needs two entry revisions")
  let forward : CollectionSelector := {
    structuralCollectionSelector with
    catalog := fun state caller => if caller = "founder" then state.entries.map Entry.identity
      else []
    otherMatches := fun state caller keys hit =>
      if caller = "founder" ∧ keys.spec = some "spec.synthetic" ∧ hit = first then
        ([second].filter fun identity => (entryAt state identity).isSome) else []
    keyMatches := fun state caller keys name =>
      if caller = "founder" ∧ keys.spec = some "spec.synthetic" ∧ name = "spec_id" then
        ([first].filter fun identity => (entryAt state identity).isSome) else [] }
  let reverse : CollectionSelector := {
    forward with
    rows := fun state caller filter => (forward.rows state caller filter).reverse
    catalog := fun state caller => (forward.catalog state caller).reverse }
  let catalog : Query := ⟨.catalog, "founder", .object []⟩
  let rows : Query := ⟨.rows, "founder", .object []⟩
  let firstCatalog ← must "catalog.forward" (readSnapshot sha256 limits forward data catalog)
  let secondCatalog ← must "catalog.reverse" (readSnapshot sha256 limits reverse data catalog)
  same "catalog.callbacks" secondCatalog firstCatalog.reverse
  same "catalog.selector_order" (firstCatalog.map fun value => field value "record")
    [refValue (root.data.address (.entry first)), refValue (root.data.address (.entry second))]
  expect "catalog.nontrivial" (firstCatalog.length = 2 && firstCatalog != secondCatalog)
  let foreignCatalog ← must "catalog.caller" (readSnapshot sha256 limits forward data
    { catalog with caller := "other" })
  same "catalog.caller" foreignCatalog []
  let firstRows ← must "rows.forward" (readSnapshot sha256 limits forward data rows)
  let secondRows ← must "rows.reverse" (readSnapshot sha256 limits reverse data rows)
  same "rows.callbacks" secondRows firstRows.reverse
  same "rows.selector_order" (firstRows.map fun value => field value "record")
    ((forward.rows root.state "founder" (.object [])).map fun row =>
      refValue (root.data.address (.row row.caller row.id row.revision)))
  expect "rows.nontrivial" (firstRows.length = 2 && firstRows != secondRows)
  let foreign ← must "rows.foreign" (readSnapshot sha256 limits reverse data
    ⟨.rows, "other", .object []⟩)
  same "rows.caller" foreign []
  let selected ← must "rows.filter" (readSnapshot sha256 limits reverse data
    ⟨.rows, "founder", .object [("state", .str "added")]⟩)
  expect "rows.filter" (selected.length = 1)
  let keys := Value.object [("spec_id", .str "spec.synthetic")]
  let other : Query := ⟨.otherMatches, "founder", .object [
    ("keys", keys), ("hit", entryValue first)]⟩
  let matched ← must "other.arguments" (readSnapshot sha256 limits forward data other)
  same "other.arguments" matched [entryValue second]
  let unmatched ← must "other.caller" (readSnapshot sha256 limits forward data
    { other with caller := "other" })
  same "other.caller" unmatched []
  let anotherHit ← must "other.hit" (readSnapshot sha256 limits forward data
    ⟨.otherMatches, "founder", .object [("keys", keys), ("hit", entryValue second)]⟩)
  same "other.hit" anotherHit []
  let anotherKeys ← must "other.keys" (readSnapshot sha256 limits forward data
    ⟨.otherMatches, "founder", .object [("keys", .object [("spec_id", .str "other.spec")]),
      ("hit", entryValue first)]⟩)
  same "other.keys" anotherKeys []
  let keyQuery : Query := ⟨.keyMatches, "founder", .object [
    ("keys", keys), ("key_name", .str "spec_id")]⟩
  let keyMembers ← must "key.arguments" (readSnapshot sha256 limits forward data keyQuery)
  same "key.arguments" keyMembers [entryValue first]
  let changedKeys := Value.object [("spec_id", .str "spec.synthetic"),
    ("artifact_sha256", .str (String.ofList (List.replicate 64 '0')))]
  let changedName ← must "key.name" (readSnapshot sha256 limits forward data
    ⟨.keyMatches, "founder", .object [("keys", changedKeys),
      ("key_name", .str "artifact_sha256")]⟩)
  same "key.name" changedName []
  let foreignKeys ← must "key.caller" (readSnapshot sha256 limits forward data
    { keyQuery with caller := "other" })
  same "key.caller" foreignKeys []
  let converted := FvapiSpec.StoreModel.toCollectionSelector forward
  let specKeys := FvapiSpec.StoreModel.toKeys ⟨some "spec.synthetic", none, none⟩
  same "bridge.key_arguments" (converted.keyMatches (FvapiSpec.StoreModel.toState root.state)
    "founder" specKeys "spec_id") [FvapiSpec.StoreModel.toEntryId first]
  same "bridge.other_arguments" (converted.otherMatches (FvapiSpec.StoreModel.toState root.state)
    "founder" specKeys (FvapiSpec.StoreModel.toEntryId first))
    [FvapiSpec.StoreModel.toEntryId second]
  let bad := { data with state := { data.state with
    counters := { data.state.counters with operation := data.state.counters.operation + 1 } } }
  expect "representation.refused" (match readSnapshot sha256 limits forward bad catalog with
    | .error .invalid => true | _ => false)
  let missing : Query := ⟨.entries, "founder", .object [("id", .str "absent")]⟩
  expect "named_target.refused" (match readSnapshot sha256 limits forward data missing with
    | .error .missingEntry => true | _ => false)
  let duplicate := { forward with catalog := fun _ _ => [first, first] }
  expect "duplicate.refused" (match readSnapshot sha256 limits duplicate data catalog with
    | .error .invalid => true | _ => false)
  let context : CursorContext := ⟨data.state.store, data.instanceId, sampleId '2',
    data.state.generation, data.root, "founder", .catalog, "catalog", .object [], none, 1⟩
  let pin ← must "bind.reverse" (bindCollection sha256 limits reverse {} data context catalog
    64 512)
  let emitted ← must "emit.first" (emitPage limits pin [] 0 none 1 1048576 pageSize {} 64 512
    [.candidate (sampleId 'a')])
  same "bind.callbacks" emitted.page.items (secondCatalog.take 1)
  let continued ← must "page.continued" (pagePinned pin emitted.table 1 emitted.next 1
    1048576 pageSize)
  same "pin.captured_order" continued.items (secondCatalog.drop 1)
  let retry ← must "page.retry" (pagePinned pin emitted.table 1 emitted.next 1 1048576 pageSize)
  same "pin.retry" retry.items continued.items
  let rowContext := { context with
    collectionId := sampleId '3'
    purpose := .rows
    consumingRoute := "rows" }
  let rowPin ← must "rows.bind" (bindCollection sha256 limits forward {} data rowContext rows
    64 512)
  let rowPage ← must "rows.emit" (emitPage limits rowPin [] 0 none 1 1048576 pageSize {} 64 512
    [.candidate (sampleId 'b')])
  let newerRoot ← extendRoot root
  let newItems ← must "new.snapshot" (readSnapshot sha256 limits reverse (snapshot newerRoot) rows)
  expect "new.snapshot" (newItems.length = 3)
  let oldItems ← must "old.continuation" (pagePinned rowPin rowPage.table 1 rowPage.next 1
    1048576 pageSize)
  same "old.captured_items" oldItems.items (firstRows.drop 1)
  expect "old.captured_total" (oldItems.total = 2)
  expect "pin.expired" (match pagePinned pin emitted.table 1000 emitted.next 1 1048576 pageSize with
    | .error .invalid => true | _ => false)
  expect "pin.closed" (match readPinned pin.release with | .error .closed => true | _ => false)
  let small := { limits with cursorHandles := 1, cursorLifetime := 1 }
  let used : Usage := { cursorCount := 1, cursorBytes := 64, pinnedBytes := 512 }
  expect "expiry.before_capacity" (match emitPage small pin emitted.table maxNumber none 1
      1048576 pageSize used 64 512 [.candidate (sampleId 'b')] with
    | .error .overflow => true | _ => false)
  let internalPage ← must "internal.index" (pageSnapshot sha256 limits forward data
    ⟨.entries, "founder", .object []⟩ 0 1 1048576 pageSize)
  expect "internal.index" (internalPage.total = 2 && internalPage.next = some 1)

def main : IO Unit := do
  let frame ← must "frame" (← DevProtocol.readFrame (← IO.getStdin))
  let some frame := frame | throw (IO.userError "store-snapshot: missing fixture")
  let (image, _) ← must "fixture" (DevFixture.decode frame.header frame.attachments)
  let current ← match sourceFromImage image.root image.live "CURRENT" with
    | .bytes bytes => pure bytes
    | _ => throw (IO.userError "store-snapshot: missing CURRENT")
  let (result, _) := startup sha256 limits current (fun key =>
    sourceFromImage image.root image.live (objectPath key))
  controls (← must "startup" result)
