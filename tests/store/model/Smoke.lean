import Fvapi
import FvapiRef.Store.Fixtures
import Fvapi.Store.ModelWriter
import Fvapi.Store.ModelObserve
import Fvapi.Store.DevFixture
import tests.store.model.LiveCheck
import FvapiRef.Store.Apply
import FvapiRef.Store.Checked
import FvapiRef.Store.Commands
import FvapiRef.Store.Fixture
import FvapiRef.Store.Handoff
import FvapiRef.Store.History
import FvapiRef.Store.ModelObserve
import FvapiRef.Store.Persistence
import FvapiRef.Store.Seal
import FvapiRef.Store.Snapshot
import FvapiRef.Store.Traversal

open Fvapi.Store Fvapi.Json

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := by
  intro first second
  cases first <;> cases second <;> simp only [Except.error.injEq, Except.ok.injEq, reduceCtorEq]
  all_goals infer_instance

private def expect (name : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"store-model: {name}: PASS"
  else throw (IO.userError s!"store-model: {name}: FAIL")

private def digest (c : Char) : Digest := ⟨String.ofList (List.replicate 64 c)⟩
private def sampleId (c : Char) : String := String.ofList (List.replicate 32 c)

private def limits : Limits := ⟨4, 4096, 4096, 2, 2048, 2, 4096, 4096,
  4096, 8, 4096, 10⟩

private def context : CursorContext :=
  ⟨sampleId '0', sampleId '1', sampleId '2', 0, ⟨digest '0', 1⟩, "founder", .catalog, "catalog",
    .object [], none, 1⟩

private def block (n : Nat) : Block :=
  ⟨.requests, ⟨n, n, 1⟩, ⟨.segment, digest 'a', 1⟩⟩

private def requireOk {ε α : Type} (label : String) : Except ε α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError s!"store-model: {label}: unexpected error")

private def basePersistence : Persistence :=
  ⟨⟨[], []⟩, [], [], ⟨false, none, none, false, false⟩, 1, 0, 2⟩

private def cyclicRecord (referencedBytes : Nat) (kind : Kind := .historyNode) : Bytes :=
  encodeRecord .historyNode (.object [("caller_id", .str "founder"),
    ("stream", .object [("name", .str "requests")]),
    ("level", .int (if kind = .segment then 0 else 1)), -- a leaf lists segments, others nodes
    ("first", .int 1), ("last", .int 1), ("count", .int 1), ("blocks", .int 1),
    ("children", .arr [.object [("first", .int 1), ("last", .int 1), ("count", .int 1),
      ("blocks", .int 1), ("object", refValue ⟨kind, digest '0', referencedBytes⟩)]])])

private def allowPolicy : OwnerPolicy where
  lookup := fun _ _ => true
  check := fun _ _ => true
  workflow := fun _ _ _ => true
  admission := fun _ _ => true
  issuance := fun _ _ _ => true
  semanticFailure := fun _ _ => true
  provision := fun _ _ => true

private def stored (kind : Kind) (payload : Value) : AnyRecordRef × Bytes :=
  let bytes := encodeRecord kind payload
  (⟨kind, sha256 bytes, bytes.size⟩, bytes)

private def requestInput (auditCaller : String := "founder") (omitRow : Bool := false) :
    CheckedInput := Id.run do
  let state : State := {
    store := sampleId '0', founder := "founder", generation := 0, counters := {} }
  let rowId := sampleId 'a'
  let empty : BlobRef := ⟨sha256 .empty, 0⟩
  let captures := "{}".toUTF8
  let capturesRef : BlobRef := ⟨sha256 captures, captures.size⟩
  let body := Fvapi.Json.print (.object [("statement", .str "synthetic")])
  let bodyRef : BlobRef := ⟨sha256 body, body.size⟩
  let content := Value.object [("caller_id", .str "founder"), ("route", .str "request"),
    ("body_mode", .str "json"), ("captures", blobValue capturesRef), ("query", blobValue empty),
    ("body", blobValue bodyRef)]
  let (contentRef, contentBytes) := stored .requestContent content
  let actor : Actor := ⟨"founder", "principal", "credential", empty, empty⟩
  let context : Context := ⟨actor, 0, content⟩
  let (auditRef, auditBytes) := stored .requestRecord (.object [
    ("caller_id", .str auditCaller), ("principal", .str actor.principal),
    ("credential_id", .str actor.credential), ("scope", blobValue empty),
    ("policy", blobValue empty), ("route", .str "request"), ("received_ms", .int 0),
    ("status", .int 202), ("outcome", .str "queued"), ("retention", .str "retained"),
    ("content", refValue contentRef)])
  let (originRef, originBytes) := stored .rowOrigin (.object [
    ("caller_id", .str "founder"), ("id", .str rowId), ("origin", .str "request"),
    ("keys", .object []), ("statement", .str "synthetic"), ("created_ms", .int 0),
    ("request", refValue auditRef)])
  let (rowRef, rowBytes) := stored .rowRevision (.object [
    ("caller_id", .str "founder"), ("id", .str rowId), ("revision", .int 1),
    ("origin", refValue originRef), ("state", .str "queued"), ("count", .int 1),
    ("attempts", .object [("count", .int 0), ("blocks", .int 0)]), ("attempt_count", .int 0),
    ("attempt_events", .int 0), ("seq", .int 1), ("updated_ms", .int 0)])
  let address : AddressMap := fun logical => match logical with
    | .audit 1 => auditRef
    | .origin _ _ => originRef
    | .row _ _ _ => rowRef
    | _ => ⟨.challenge, digest '0', 1⟩
  let objects : List (ObjectKey × Bytes) := [
    (objectKey (.blob empty), .empty), (objectKey (.blob capturesRef), captures),
    (objectKey (.blob bodyRef), body), (objectKey (.record contentRef), contentBytes),
    (objectKey (.record auditRef), auditBytes), (objectKey (.record originRef), originBytes)] ++
    (if omitRow then [] else [(objectKey (.record rowRef), rowBytes)])
  let observed : ObjectObservations := fun key =>
    ((objects.find? fun object => decide (object.1 = key)).map fun object =>
      SourceRead.bytes object.2).getD .missing
  return ⟨state, .request context ⟨"synthetic", none, none⟩ none,
    ⟨0, [.candidate rowId]⟩, address, observed⟩

private def refused (decision : CheckedDecision) (error : DecisionError) : Bool :=
  match decision.outcome with
  | .error actual => decide (actual = error)
  | .ok _ => false

def main : IO Unit := do
  expect "counter_last" (counter (maxNumber - 1) 1 = .ok maxNumber)
  expect "counter_overflow" (counter maxNumber 1 = .error (.overflow "counter"))
  expect "counter_invalid" (counter (maxNumber + 1) 0 = .error .invalid)
  let entropy := List.replicate 8 (.candidate (sampleId 'a')) ++ [.candidate (sampleId 'b')]
  let (result, remaining) := allocate [sampleId 'a'] 8 entropy
  expect "collision_budget" (result = .error .collisionExhausted ∧
    remaining = [.candidate (sampleId 'b')])
  let (result, remaining) := allocate [sampleId 'a'] 8
    [.candidate (sampleId 'a'), .candidate (sampleId 'b')]
  expect "collision_resample" (result = .ok (sampleId 'b') ∧ remaining = [])
  let state : State := {
    store := sampleId '0', founder := "founder", generation := 0, counters := {} }
  let state := { state with entries := Hist.ofList [
    ⟨⟨"entry.a", 1⟩, .object [("targets", .arr [
      .object [("spec_id", .str "spec.a")], .object [("spec_id", .str "spec.a")]])]⟩,
    ⟨⟨"entry.a", 2⟩, .object [("targets", .arr [.object [("spec_id", .str "spec.a")]])]⟩] }
  expect "index_all_revisions" (index state .entries = [
    .entry ⟨"entry.a", 1⟩, .entry ⟨"entry.a", 2⟩])
  expect "index_latest" (index state .entryHeads = [.entryHead ⟨"entry.a", 2⟩])
  expect "index_posting_dedup" (index state .spec = [
    .spec "spec.a" ⟨"entry.a", 1⟩, .spec "spec.a" ⟨"entry.a", 2⟩])
  let collection := [.int 1, .int 2, .int 3]
  let sized := page collection 0 3 15 (fun values _ => values.length * 10)
  expect "page_budget" (sized.items = [.int 1] ∧ sized.next = some 1 ∧ sized.total = 3)
  let oversized := page collection 0 3 1 (fun values _ => values.length * 10)
  expect "page_first_oversize" (oversized.items = [.int 1] ∧ oversized.next = some 1)
  let nonmonotone := page collection 0 3 2 (fun values _ =>
    if values.length = 2 then 3 else 1)
  expect "page_longest_nonmonotone" (nonmonotone.items = collection ∧ nonmonotone.next = none)
  let (allocated, _) ← requireOk "allocate_cursor" (allocateCursor limits [] 0 context 1 64 64
    [.candidate (sampleId '3')])
  let table ← requireOk "install_cursor" (installCursor [] allocated)
  expect "cursor_retry" (cursor table 1 (sampleId '3') context = .valid 1)
  expect "cursor_foreign" (cursor table 1 (sampleId '3')
    { context with caller := "other" } = .invalid)
  expect "cursor_expiry" (cursor table 10 (sampleId '3') context = .invalid)
  expect "cursor_drop_expired" ((expireCursors 10 table).isEmpty)
  expect "reservation_cursor_handles" (reserve limits { cursorCount := 2 }
    { cursorCount := 1 } = .error .cursorHandles)
  let oldRoot : Directory := .leaf ⟨digest 'b', 1⟩ .requests ⟨1, 128, 128⟩
    ((List.range' 1 128).map block)
  let old : Head := ⟨.requests, 128, 128, some oldRoot⟩
  let next ← requireOk "append_directory" (appendDirectory "founder" sha256 old [block 129])
  expect "history_root_growth" (next.count = 129 ∧ next.blocks = 129 ∧
    next.root.map Directory.level = some 1)
  let root ← requireOk "history_root" (require next.root)
  expect "history_left_reference" (match root with
    | .branch _ _ _ _ _ children => children.head?.map Directory.ref = some oldRoot.ref
    | _ => false)
  expect "history_seek" (match seek root 129 with
    | some (path, found) => path.length = 2 ∧ found = block 129
    | none => false)
  expect "history_seek_outside" ((seek root 130).isNone)
  let node : Inode := ⟨41, 1, .regular, ⟨#[65, 66, 67]⟩⟩
  let pending ← requireOk "file_create" (step basePersistence (.create node))
  let tornImage : Image := ⟨[{ node with bytes := ⟨#[65]⟩ }], []⟩
  expect "persistence_torn_prefix" (crashImage pending tornImage)
  expect "persistence_reject_foreign_byte" (!crashImage pending
    ⟨[{ node with bytes := ⟨#[255]⟩ }], []⟩)
  let synced ← requireOk "file_sync" (step pending (.syncFile 41))
  expect "persistence_barrier_exact" (!crashImage synced tornImage ∧
    crashImage synced ⟨[node], []⟩)
  let operation : PendingOperation := ⟨"batch", none, some 0, [], .empty⟩
  let paused ← requireOk "pause"
    (pause pending operation ⟨"after.create_file", "current_temp", 1⟩ 1)
  expect "pause_frozen" (observePause paused = pending)
  let resumed ← requireOk "continue" (continuePause paused 1)
  expect "continue_same_operation" (resumed.pending = operation ∧
    resumed.persistence = pending ∧ resumed.skipReachedHook = true)
  expect "continue_wrong_stop" (continuePause paused 2 = .error .wrongStop)
  expect "crash_chosen_after_pause" (crashPause paused 1 tornImage = .ok tornImage)
  let blobBytes : Bytes := ⟨#[0, 255, 10]⟩
  let blobRef : ObjectRef := .blob ⟨sha256 blobBytes, blobBytes.size⟩
  let observed : ObjectObservations := fun key =>
    if key = objectKey blobRef then .bytes blobBytes else .missing
  let (loaded, reads) := visitList sha256 observed [] [blobRef, blobRef]
  let cache ← requireOk "traversal_load" loaded
  expect "traversal_binary_dedup" (reads = [objectKey blobRef] ∧ cache.length = 1)
  expect "traversal_black_finished" ((cached cache (objectKey blobRef)).map CacheEntry.shade =
    some .black)
  let shorter : ObjectRef := .blob ⟨blobRef.digest, 2⟩
  let (rejected, reads) := visitList sha256 observed [] [blobRef, shorter]
  expect "traversal_cached_length" (rejected = .error (.corrupt .length) ∧
    reads = [objectKey blobRef])
  let (missing, reads) := visitList sha256 (fun _ => .missing) [] [blobRef]
  expect "traversal_missing_observed" (missing = .error (.corrupt .node) ∧
    reads = [objectKey blobRef])
  let (value, reads) := visit sha256 observed [] blobRef
  expect "traversal_single_value" (match value with
    | .ok (_, .blob bytes) => bytes = blobBytes ∧ reads = [objectKey blobRef]
    | _ => false)
  let (rejected, reads) := visitList sha256 observed [] [.blob ⟨digest 'g', 3⟩]
  expect "traversal_invalid_before_read" (rejected = .error (.corrupt .reference) ∧ reads = [])
  let constantHash : Hash := fun _ => digest '0'
  let draft := cyclicRecord 1
  let draft := cyclicRecord draft.size
  let cycleBytes := cyclicRecord draft.size
  expect "traversal_cycle_fixture_length" (cycleBytes.size = draft.size)
  let root : ObjectRef := .record ⟨.historyNode, digest '0', cycleBytes.size⟩
  let (rejected, reads) := visitList constantHash (fun _ => .bytes cycleBytes) [] [root]
  expect "traversal_cycle" (rejected = .error (.corrupt .graph) ∧ reads = [objectKey root])
  let shortCycle := cyclicRecord 1
  let shortRoot : ObjectRef := .record ⟨.historyNode, digest '0', shortCycle.size⟩
  let (rejected, _) := visitList constantHash (fun _ => .bytes shortCycle) [] [shortRoot]
  expect "traversal_length_before_cycle" (rejected = .error (.corrupt .length))
  let wrongKind := cyclicRecord draft.size .segment
  let wrongRoot : ObjectRef := .record ⟨.historyNode, digest '0', wrongKind.size⟩
  let wrongKind := cyclicRecord wrongKind.size .segment
  let (rejected, _) := visitList constantHash (fun _ => .bytes wrongKind) [] [wrongRoot]
  expect "traversal_kind_before_cycle" (rejected = .error (.corrupt .expectedKind))
  expect "selected_orphan_refused" (selectedReadPermission [] blobRef =
    .error (.semantic .callerReference))
  expect "selected_grammar_first" (selectedReadPermission [] (.blob ⟨digest 'g', 3⟩) =
    .error (.object (.corrupt .reference)))
  expect "selected_namespace_digest" (selectedReadPermission [objectKey blobRef] shorter = .ok ())
  expect "selected_wrong_namespace" (selectedReadPermission [objectKey blobRef]
    (.record ⟨.challenge, blobRef.digest, 3⟩) = .error (.semantic .callerReference))
  let unsupportedBytes := Fvapi.Json.print (.object [("format", .str "fvapi.store.v1"),
    ("kind", .str "challenge"), ("version", .int 2), ("requires", .arr []),
    ("payload", .object [])])
  let unsupported : ObjectRef := .record ⟨.challenge, sha256 unsupportedBytes,
    unsupportedBytes.size⟩
  let later : ObjectRef := .blob ⟨digest '0', 3⟩
  let observations : ObjectObservations := fun key =>
    if key = objectKey unsupported then .bytes unsupportedBytes else .bytes blobBytes
  let (rejected, reads) := visitList sha256 observations [] [unsupported, later]
  expect "traversal_first_unsupported" (rejected = .error (.unsupported (.version 2)) ∧
    reads = [objectKey unsupported])
  let input := requestInput
  let accepted := Fvapi.Store.decide allowPolicy sha256 input
  expect "checked_request_effect" (match accepted.outcome with
    | .ok effect => match effect.result with
      | .created row => row.id = sampleId 'a' ∧ row.revision = 1 ∧
          effect.state.counters.operation = 1 ∧ effect.state.counters.request = 1 ∧
          effect.state.counters.change = 1 ∧ effect.state.generation = 0
      | _ => false
    | .error _ => false)
  expect "checked_exact_entropy" (accepted.remaining = [] ∧ accepted.reads.length = 7)
  expect "checked_constructor_join" (refused
    (Fvapi.Store.decide allowPolicy sha256 (requestInput "other")) (.semantic .callerReference))
  expect "checked_missing_object" (refused
    (Fvapi.Store.decide allowPolicy sha256 (requestInput "founder" true))
    (.object (.corrupt .node)))
  let invalid := { input with command := .noop "", facts := ⟨0, []⟩ }
  let denied := Fvapi.Store.decide allowPolicy sha256 invalid
  expect "checked_semantic_before_objects" (refused denied (.semantic .invalid) ∧ denied.reads = [])
  let noop := { input with command := .noop "founder", facts := ⟨0, []⟩ }
  let batch := decideBatch allowPolicy sha256 input.before [input, invalid, noop]
  expect "checked_batch_serial" (match batch.results with
    | [.ok (.created row), .error (.semantic .invalid), .ok .noop] => row.revision = 1 ∧
        batch.state.generation = 1 ∧ batch.state.counters.operation = 1 ∧
        batch.state.counters.request = 1 ∧ batch.state.counters.change = 1
    | _ => false)
  let noEffects := decideBatch allowPolicy sha256 input.before [noop, invalid]
  expect "checked_batch_no_generation" (noEffects.state.generation = 0 ∧
    noEffects.state.counters.operation = 0)
  let some requestContext := commandContext input.command | throw (IO.userError "request context")
  let mut candidate : CandidateData := {}
  for reference in [ObjectRef.blob requestContext.actor.scope,
      .blob requestContext.actor.policy] ++ references requestContext.content do
    let .bytes bytes := input.objects (objectKey reference) |
      throw (IO.userError "candidate blob fixture")
    let (nextData, _) ← requireOk "candidate_blob" (candidate.putBlob sha256 bytes)
    candidate := nextData
  let generated := decidePrepared allowPolicy sha256 input.before input.command input.facts
    candidate
    (prepareRecords (fun _ _ _ _ => none) "founder" sha256 input.before)
  expect "prepared_request" (match generated.1.outcome with
    | .ok effect => effect.state.counters.operation = 1 ∧ generated.2.objectCount = 7
    | _ => false)
  expect "prepared_base_immutable" (candidate.objectCount = 3)
  let failed := decidePrepared allowPolicy sha256 input.before input.command input.facts candidate
    (fun _ _ _ => .error (.corrupt .payload))
  expect "prepared_failure_no_data" (refused failed.1 (.object (.corrupt .payload)) ∧
    failed.2.objectCount = candidate.objectCount)
  let (constantData, _) ← requireOk "candidate_constant"
    (({} : CandidateData).putBlob constantHash ⟨#[1]⟩)
  let equal ← requireOk "candidate_equal" (constantData.putBlob constantHash ⟨#[1]⟩)
  expect "candidate_equal_reuse" (equal.1.objectCount = 1 ∧ equal.1.byteCount = 1)
  expect "candidate_unequal_refused" (match constantData.putBlob constantHash ⟨#[2]⟩ with
    | .error (.corrupt .graph) => true
    | _ => false)
  let (differentSpace, _) ← requireOk "candidate_record_namespace"
    (constantData.putRecord constantHash .requestContent requestContext.content)
  expect "candidate_namespace_split" (differentSpace.objectCount = 2)
  let challenge : AnyRecordRef := ⟨.challenge, digest 'b', 1⟩
  let receipt := Value.object [("challenge", refValue challenge)]
  let committed : State := { input.before with
    generation := 1
    counters := { operation := 1 }
    descriptors := Hist.ofList [challenge]
    authority := Hist.ofList [⟨1, 1, "provision", "founder", [.descriptor challenge]⟩] }
  expect "committed_challenge_qualifies" (decide (CommittedChallenge committed receipt))
  expect "staged_challenge_refused" (!decide
    (CommittedChallenge { committed with generation := 0 } receipt))
  expect "orphan_challenge_refused" (!decide
    (CommittedChallenge { committed with authority := Hist.empty } receipt))
  expect "different_challenge_refused" (!decide (CommittedChallenge committed
    (.object [("challenge", refValue { challenge with bytes := 2 })])))
  let frozenGenesis ← requireOk "seal_genesis_frozen"
    (sealGenesis "founder" sha256 (sampleId '0') 0)
  let genesis ← requireOk "seal_genesis" (sealGenesisLive "founder" sha256 (sampleId '0') 0)
  expect "sealed_genesis_golden" (genesis.reference = Fixtures.genesisReference.erase ∧
    genesis.current = Fixtures.currentBytes ∧ genesis.live.objects = 1 ∧ genesis.fresh.length = 1)
  expect "live_genesis_agrees" (LiveCheck.agrees (fun _ => false) frozenGenesis genesis)
  expect "live_genesis_exact" (LiveCheck.exact sha256 genesis)
  let alternate ← requireOk "seal_alternate_genesis" (sealGenesis "other" sha256 (sampleId '1') 7)
  let .ok (.record _ alternatePayload) := readObject sha256 (.record alternate.reference)
      (alternate.data.observe (objectKey (.record alternate.reference))) |
    throw (IO.userError "alternate genesis")
  expect "sealed_genesis_parameterized" (textAt alternatePayload "caller_id" = "other" ∧
    textAt alternatePayload "store_id" = sampleId '1' ∧ numberAt alternatePayload "created_ms" = 7)
  let mut rootCandidate := genesis.data
  for reference in [ObjectRef.blob requestContext.actor.scope,
      .blob requestContext.actor.policy] ++ references requestContext.content do
    let .bytes bytes := input.objects (objectKey reference) |
      throw (IO.userError "sealed candidate blob fixture")
    let (nextData, _) ← requireOk "root_candidate_blob" (rootCandidate.putBlob sha256 bytes)
    rootCandidate := nextData
  let (prepared, rootData) := decidePrepared allowPolicy sha256 genesis.state input.command
    input.facts
    rootCandidate (prepareRecords historyHead? "founder" sha256 genesis.state)
  let .ok _ := prepared.outcome | throw (IO.userError "sealed candidate decision")
  let preparedInput : CheckedInput := ⟨genesis.state, input.command, input.facts,
    rootData.address, rootData.observe⟩
  let published := decideBatch allowPolicy sha256 genesis.state [preparedInput]
  let frozenSealed ← requireOk "seal_batch_frozen" (sealBatch "founder" sha256 limits genesis
    published.state rootData 0)
  let sealed ← requireOk "seal_batch" (sealBatchLive "founder" sha256 limits genesis
    published.state rootData 0)
  expect "live_batch_agrees" (LiveCheck.agrees genesis.live.contains frozenSealed sealed)
  expect "live_batch_exact" (LiveCheck.exact sha256 sealed)
  expect "sealed_batch_counters" (sealed.state.generation = 1 ∧
    sealed.layout.authority.count = 1 ∧ sealed.layout.requests.count = 1 ∧
    sealed.layout.changes.count = 1 ∧ sealed.layout.answers.count = 0)
  expect "sealed_old_root_preserved" (sealed.data.observe (objectKey (.record genesis.reference)) =
    genesis.data.observe (objectKey (.record genesis.reference)))
  expect "sealed_previous_not_selected"
    (!sealed.live.contains (objectKey (.record genesis.reference)))
  expect "sealed_tail_exact" (indexKinds.all fun kind =>
    let view := sealed.layout.views.get kind
    view.covered == 0 && view.tailCount == 1 && view.tailBytes > 0 && view.checkpoint.isNone)
  let frozenCheckpointed ← requireOk "seal_checkpoint_frozen" (sealBatch "founder" sha256
    { limits with tailBytes := 1 } genesis published.state rootData 0)
  let checkpointed ← requireOk "seal_checkpoint" (sealBatchLive "founder" sha256
    { limits with tailBytes := 1 } genesis published.state rootData 0)
  expect "live_checkpoint_agrees"
    (LiveCheck.agrees genesis.live.contains frozenCheckpointed checkpointed)
  expect "live_checkpoint_exact" (LiveCheck.exact sha256 checkpointed)
  expect "sealed_checkpoint_exact" (indexKinds.all fun kind =>
    let view := checkpointed.layout.views.get kind
    view.covered == 1 && view.tailCount == 0 && view.tailBytes == 0 && view.checkpoint.isSome)
  expect "sealed_history_read" (historyItems? sealed.state sealed.data.world
    (headValue sealed.layout.requests) .requests =
      some [refValue (sealed.data.address (.audit 1))])
  let (stagedData, contentReference) ← requireOk "runtime_content"
    (rootCandidate.putRecord sha256 .requestContent requestContext.content)
  let actorValue := Value.object [("caller_id", .str requestContext.actor.caller),
    ("principal", .str requestContext.actor.principal),
    ("credential_id", .str requestContext.actor.credential),
    ("scope", blobValue requestContext.actor.scope),
    ("policy", blobValue requestContext.actor.policy)]
  let rawRequest := Value.object [("type", .str "request"), ("statement", .str "synthetic"),
    ("context", .object [("actor", actorValue), ("received_ms", .int 0),
      ("content", refValue contentReference)])]
  let frame : DevProtocol.Frame := ⟨.object [("op", .str "apply"),
    ("command", rawRequest), ("blobs", .arr [])], []⟩
  let runtimeLimits := { limits with
    queueRetainedBytes := 4194304
    batchRetainedBytes := 4194304 }
  let tinyLimits := { runtimeLimits with replyBytes := 1 }
  let config : DevConfig.Config := ⟨0, 0, [.candidate (sampleId 'a')], [], [], [], true,
    tinyLimits, .renameNoReplace, 65536, 16777216, 65536, none, none⟩
  let runtime : DevRuntime.State := {
    config := some config
    root := some genesis
    staged := stagedData
    founder := "founder"
    instanceId := sampleId '1'
    opened := true }
  let refusedReply ← requireOk "runtime_tiny_reply" (DevRuntime.dispatch .pure runtime frame)
  expect "runtime_reply_busy_atomic" (field refusedReply.header "error" =
    .object [("tag", .str "busy"), ("resource", .str "driver_reply")] ∧
    refusedReply.state.config.map DevConfig.Config.ids = some config.ids ∧
    (refusedReply.state.root.map fun root => root.state.counters.operation) = some 0)
  let roomy := { config with limits := { runtimeLimits with replyBytes := 1048576 } }
  let wideState := { runtime with config := some roomy }
  let acceptedReply ← requireOk "runtime_wide_reply" (DevRuntime.dispatch .pure wideState frame)
  expect "runtime_apply_inert" (textAt acceptedReply.header "decision" = "ok" ∧
    (acceptedReply.state.root.map fun root => root.state.counters.operation) = some 0 ∧
    acceptedReply.state.staged.objectCount = stagedData.objectCount)
  let complete ← requireOk "complete_runtime_header"
    (DevProtocol.completeHeader acceptedReply.header)
  let exactSize := (Fvapi.Json.print complete).size
  let exactConfig := { config with limits := { runtimeLimits with replyBytes := exactSize } }
  let exactReply ← requireOk "runtime_exact_reply" (DevRuntime.dispatch .pure
    { runtime with config := some exactConfig } frame)
  expect "runtime_reply_exact_boundary" (textAt exactReply.header "decision" = "ok")
  let belowConfig := { config with limits := { runtimeLimits with replyBytes := exactSize - 1 } }
  let belowReply ← requireOk "runtime_below_reply" (DevRuntime.dispatch .pure
    { runtime with config := some belowConfig } frame)
  expect "runtime_reply_below_boundary" (textAt (field belowReply.header "error") "resource" =
    "driver_reply" ∧ belowReply.state.config.map DevConfig.Config.ids = some config.ids)
  let model := ModelIO.fresh 65536 16777216 65536
    (List.replicate 64 (.candidate (sampleId 'a')))
  let initProgram := ModelWriter.initialization model .renameNoReplace genesis
  let initialized ← requireOk "model_initialization" (ModelIO.run initProgram)
  expect "model_init_current_bytes"
    (sourceFromImage 1 initialized.persistence.project.live "CURRENT" = .bytes genesis.current)
  expect "model_init_barriers" (initialized.persistence.selector.initialized ∧
    initialized.persistence.selector.rootBarrier ∧ initialized.installed ∧
    initialized.persistence.selector.durable.map Selector.number = some 0)
  let initSource := observationsFromImage 1 initialized.persistence.project.live
  let (initTraversal, _) := visitList sha256 initSource [] [.record genesis.reference]
  expect "model_init_selected_bytes" initTraversal.isOk
  let publication := ModelWriter.publication initialized .renameNoReplace genesis sealed
    [sampleId 'b']
  let committedModel ← requireOk "model_publication" (ModelIO.run publication)
  expect "model_batch_current_bytes"
    (sourceFromImage 1 committedModel.persistence.project.live "CURRENT" =
    .bytes sealed.current ∧
    committedModel.persistence.selector.durable.map Selector.number = some 1)
  expect "model_batch_ack" (committedModel.acknowledged.map id = [⟨sampleId 'b', 1⟩] ∧
    committedModel.installed ∧ committedModel.persistence.selector.rootBarrier)
  let (modelTraversal, _) := visitList sha256
    (observationsFromImage 1 committedModel.persistence.project.live) [] [.record sealed.reference]
  expect "model_batch_selected_bytes" modelTraversal.isOk
  let some observed ← requireOk "model_observation"
    (ModelObserve.encode (committedModel.map ModelTables.Tables.project)) |
    throw (IO.userError "store-model: model_observation_inline_fit")
  expect "model_target_calls_positive" (committedModel.counts.any fun count =>
    count.call == "replace_current" && count.role == "current_temp" && count.ok == 1)
  expect "model_observation_attachments" ((arrayAt observed.1 "attachments").length =
    observed.2.length ∧ observed.2.length > 0)
  let cut := ModelIO.Cut.mk "after.create_file" 2 (some "current_temp")
  let paused ← requireOk "model_writer_pause" (ModelIO.run { publication with cut := some cut })
  expect "model_writer_pause_new_inode" (paused.stopped.isSome ∧
    sourceFromImage 1 paused.persistence.project.live (".fvapi-tmp-" ++ sampleId 'a') =
      .bytes .empty)
  let some again ← requireOk "model_pause_observation"
    (ModelObserve.encode (paused.map ModelTables.Tables.project)) |
    throw (IO.userError "store-model: model_pause_observation_inline_fit")
  let some again2 ← requireOk "model_pause_observation_retry"
    (ModelObserve.encode (paused.map ModelTables.Tables.project)) |
    throw (IO.userError "store-model: model_pause_observation_retry_inline_fit")
  expect "model_writer_pause_identical" (again.1 = again2.1)
  let continued ← requireOk "model_writer_continue" (ModelIO.run { paused with stopped := none })
  expect "model_writer_continue_once"
    (continued.persistence.project = committedModel.persistence.project ∧
    continued.counts.map ModelIO.Count.attempts = committedModel.counts.map ModelIO.Count.attempts)
  let stableImage : Image := ⟨paused.persistence.project.files.filterMap FileWindow.stable,
    paused.persistence.project.directories.flatMap DirectoryWindow.stable⟩
  expect "model_writer_crash_old_choice" (crashImage paused.persistence.project stableImage)
  let fixture := DevFixture.encode (DevFixture.rootNodes sealed sealed.data false) {}
  let importedHeader := match fixture.1 with
    | .obj members => Value.object (("op", .str "import") :: ("blobs", .arr []) :: members)
    | _ => .null
  let imported ← requireOk "fixture_import" (DevFixture.decode importedHeader fixture.2)
  expect "fixture_import_preserves_current" (sourceFromImage 1 imported.1.live "CURRENT" =
    .bytes sealed.current)
  let (importTraversal, _) := visitList sha256 (observationsFromImage 1 imported.1.live) []
    [.record sealed.reference]
  expect "fixture_import_preserves_closure" importTraversal.isOk
  let pinReads ← requireOk "pin_bind" (bindPin { roomy.limits with pinnedBytes := 16777216 } {}
    (sampleId '1') (sampleId '0') genesis)
  let [readPin] := pinReads.pins | throw (IO.userError "store-model: pin_bind: one pin")
  expect "pin_live_view" (readPin.root.data.holds (objectKey (.record genesis.reference)) ∧
    readPin.root.live.objects = 0 ∧ readPin.root.fresh.isEmpty ∧
    readPin.root.data.objectCount = genesis.live.objects)
  let lastCollection ← requireOk "collection_final_counter" ((firstPage sha256 roomy.limits
    { lastCollection := maxNumber - 1 } readPin genesis.data "founder" "catalog" (.object [])
    none 0 100 1048576 0).run []).1
  let expectedCollection := Fvapi.Hash.hex ((List.range 16).map fun index =>
    UInt8.ofNat (maxNumber / 256 ^ (15 - index) % 256)).toByteArray
  expect "collection_final_usable" (lastCollection.1.lastCollection = maxNumber ∧
    textAt lastCollection.2 "collection_id" = expectedCollection)
  let exhaustedCollection := ((firstPage sha256 roomy.limits lastCollection.1 readPin genesis.data
    "founder" "catalog" (.object []) none 0 100 1048576 0).run []).1
  expect "collection_exhaustion_bounded" (match exhaustedCollection with
    | .error (.semantic (.overflow field)) => field == "collection_id"
    | _ => false)
  let entropy := Entropy.candidate (sampleId 'a')
  let rng := ModelIO.fresh 65536 16777216 65536 [entropy, .candidate (sampleId 'b')]
  let rngProgram := { rng with program := [.before (.entropy entropy)] }
  let beforeRng ← requireOk "before_entropy_cut" (ModelIO.run { rngProgram with
    cut := some ⟨"before.entropy", 1, none⟩ })
  expect "before_cut_no_target_call" (beforeRng.counts.isEmpty ∧
    beforeRng.temporaries = rng.temporaries)
  let lost := (DevCrash.install (beforeRng.map ModelTables.Tables.project)
    beforeRng.persistence.project.live).map ModelTables.Tables.ofPersistence
  let nextRng ← requireOk "after_before_cut_crash" (ModelIO.run { lost with
    program := [.before (.entropy entropy)] })
  let beforeIds := (nextRng.events.toList.filter fun event =>
      textAt event "kind" == "call_before").map
    (fun event => numberAt event "call_id")
  expect "before_cut_call_identity_not_reused" (beforeIds = [1, 2] ∧
    nextRng.counts.any (fun count => count.call == "entropy" && count.attempts == 1))
  let shortRng := { rngProgram with faults := { script := [
    ⟨"entropy", some "store", 1, .short 1⟩] } }
  let filled ← requireOk "short_entropy_source" (ModelIO.run shortRng)
  let lengths := (filled.events.toList.filter fun event => textAt event "kind" == "call_after").map
    (fun event => numberAt (field event "result") "value")
  expect "entropy_short_fill_once" (lengths = [1, 15] ∧
    filled.temporaries = [.candidate (sampleId 'b')] ∧ filled.lastEntropy = some (sampleId 'a'))
  let linkInitialized ← requireOk "model_link_initialization"
    (ModelIO.run (ModelWriter.initialization model .linkUnlink genesis))
  let linkCommitted ← requireOk "model_link_publication"
    (ModelIO.run (ModelWriter.publication linkInitialized .linkUnlink genesis sealed
      [sampleId 'b']))
  expect "model_link_bytes_and_calls"
    (sourceFromImage 1 linkCommitted.persistence.project.live "CURRENT" =
    .bytes sealed.current ∧ linkCommitted.counts.any (fun count =>
      count.call == "publish_link" && count.ok > 0) ∧ linkCommitted.counts.any (fun count =>
      count.call == "unlink_temp" && count.ok > 0))
  expect "model_link_temp_cleanup" (!(imageFixture 1 linkCommitted.persistence.project.live).any
    (fun node => (node.path.splitOn "/").any (fun part => part.startsWith ".fvapi-tmp-")))
