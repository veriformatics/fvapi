import Fvapi
import Fvapi.Store.DevFixture
import Fvapi.Store.ModelWriter
import FvapiProof.Store.StartupForward
import tests.store.model.LiveCheck
import FvapiRef.Store.Fixture

open Fvapi.Store Fvapi.Json

deriving instance DecidableEq for Context, Entry, Audit, State

private def expect (name : String) (ok : Bool) : IO Unit :=
  if ok then do
    IO.println s!"store-startup: {name}: PASS"
    (← IO.getStdout).flush
  else throw (IO.userError s!"store-startup: {name}: FAIL")

private def requireOk {ε α : Type} (name : String) : Except ε α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError s!"store-startup: {name}: unexpected error")

private def sampleId (c : Char) : String := String.ofList (List.replicate 32 c)

private def limits : Limits := ⟨16, 16777216, 16777216, 16, 16777216, 8, 16777216,
  16777216, 16777216, 16, 16777216, 1000⟩

private def put (value : Value) (name : String) (replacement : Value) : Value :=
  match value with
  | .obj members => .object ((name, replacement) :: members.filter (fun kv => kv.1 != name))
  | _ => value

private def encoded (value : Value) : Bytes := Fvapi.Json.print value

private def stateValue (root : SealedRoot) : Value := .object [
  ("store", .str root.state.store), ("founder", .str root.state.founder),
  ("generation", .int root.state.generation),
  ("counters", .arr ((counterPairs root.state).map fun pair => .int pair.2)),
  ("authority", .arr (root.state.authority.map (eventValue root.data.address))),
  ("entries", .arr (root.state.entries.map Entry.payload)),
  ("origins", .arr (root.state.origins.map (originValue root.data.address))),
  ("rows", .arr (root.state.revisions.map fun row => .object [
    ("payload", rowValue root.data.address (.object []) row),
    ("attempts", .arr (row.attempts.map (attemptValue row.caller row.id)))])),
  ("audits", .arr (root.state.audits.map fun audit => .object [
    ("content", audit.context.content), ("payload", auditValue
      ⟨.requestContent, sha256 (encodeRecord .requestContent audit.context.content),
        (encodeRecord .requestContent audit.context.content).size⟩ audit)])),
  ("answers", .arr (root.state.answers.map (answerValue root.data.address))),
  ("admissions", .arr (root.state.admissions.map Prod.snd)),
  ("deliveries", .arr (root.state.deliveries.map Prod.snd)),
  ("descriptors", .arr (root.state.descriptors.map refValue))]

/-- Store walks SW-K2: each kind's sidecar as comparable rows (bounds, items, refs; short). -/
private def chunkRows (side : IndexSidecar) :
    List (List (List KeyAtom × List IndexItem × Option AnyRecordRef) × Option (List KeyAtom)) :=
  indexKinds.map fun kind =>
    let chunks := side.get kind
    (chunks.parts.toList.map fun (bound, part) => (bound, part.items, part.ref), chunks.short)

/-- The shipped opening over bytes that are all at hand: no demand is left open. -/
private def opened (hash : Hash) (profile : Limits) (current : Bytes)
    (observed : ObjectObservations) : Except ReadError SealedRoot × List ObjectKey :=
  match openingBegin hash profile current fun key => some (observed key) with
  | .done outcome => outcome
  | .need key _ => (.error (.unsupported (.kind s!"asked for {key.digest.hex}")), [])

private def roundtrip (name : String) (root : SealedRoot) (profile : Limits := limits)
    (hash : Hash := sha256) (chunked : Bool := true) : IO Unit := do
  let (result, reads) := opened hash profile root.current root.data.observe
  let loaded ← requireOk name result
  -- Store walks SW-K2: startup seeds each kind's sidecar = the writer's (covered checkpoint +
  -- the effects after it).
  if chunked then
    expect (name ++ "_chunks") (chunkRows loaded.chunks == chunkRows root.chunks)
  expect name (stateValue loaded = stateValue root ∧ loaded.reference = root.reference ∧
    loaded.current = root.current ∧ loaded.frozenSelected = reads ∧
    reads.length = root.live.objects ∧ reads.all root.live.contains)
  -- Store walks SW-K1: startup's live set (built from its visit) = the seals' incremental one.
  expect (name ++ "_live") (LiveCheck.exact hash loaded && LiveCheck.exact hash root &&
    LiveCheck.rows loaded.live == LiveCheck.rows root.live && loaded.fresh.isEmpty)
  expect (name ++ "_bindings") ((root.state.authority.flatMap Event.roots).all fun logical =>
    loaded.data.address logical == root.data.address logical)

private def prepared (before : SealedRoot) (data : CandidateData) (commands : List Command)
    (now : Nat) (entropy : List Entropy) (hash : Hash := sha256) : IO PreparedBatch :=
  requireOk "prepare_batch" (decideBatchPrepared structuralPolicy hash before.state
    now entropy data commands
    (fun _ _ command => (Except.ok (.ok command) : Except Unit (Except DecisionError Command)))
    (fun state => prepareRecords historyHead? before.state.founder hash state))

private def sealBoth (before : SealedRoot) (state : State) (data : CandidateData) (now : Nat)
    (profile : Limits := limits) (hash : Hash := sha256) (chunked : Bool := true) :
    IO SealedRoot := do
  let frozen ← requireOk "seal_batch_frozen"
    (sealBatch before.state.founder hash profile before state data now)
  let sealed ← requireOk "seal_batch"
    (sealBatchLive before.state.founder hash profile before state data now)
  expect "live_seal_agrees" (LiveCheck.agrees before.live.contains frozen sealed &&
    LiveCheck.exact hash sealed)
  if !chunked then return sealed
  -- Store walks SW-K2: the driver's seal; every index here stays within one part, so its root
  -- equals the frozen writer's byte for byte.
  let chunks ← requireOk "seal_batch_chunks"
    (sealBatchChunks before.state.founder sha256 profile before state data now)
  expect "chunks_seal_agrees" (chunks.reference == sealed.reference &&
    chunks.current == sealed.current && LiveCheck.exact hash chunks &&
    indexKinds.all fun kind => (chunks.chunks.get kind).wellFormed &&
      (chunks.chunks.get kind).flatten == index chunks.state kind)
  return chunks

private def batch (before : SealedRoot) (data : CandidateData) (commands : List Command)
    (now : Nat) (entropy : List Entropy := []) (profile : Limits := limits)
    (hash : Hash := sha256) (chunked : Bool := true) : IO SealedRoot := do
  let result ← prepared before data commands now entropy hash
  if ¬ result.outcomes.all Except.isOk then
    throw (IO.userError s!"store-startup: command rejected: {repr (result.outcomes.map
      (fun outcome => outcome.map fun settled => settled.counters))}")
  if result.state.counters.operation = before.state.counters.operation then return before
  sealBoth before result.state result.data now profile hash chunked

private def provisionUnchanged (name : String) (before : SealedRoot) (data : CandidateData)
    (caller : String) (reference : AnyRecordRef) (reject : Bool := true) : IO Unit := do
  let entropy := [Entropy.candidate (sampleId '9')]
  let result ← prepared before data [.provision caller reference] 7 entropy
  let outcome := match result.outcomes with
    | [.error (.semantic .callerReference)] => reject
    | [.ok settled] => match settled.result with
      | .provisioned actual => !reject && actual == reference
      | _ => false
    | _ => false
  let bindings := (before.state.authority.flatMap Event.roots).all fun logical =>
    result.data.address logical == data.address logical
  expect name (outcome && Decidable.decide (result.state = before.state) && bindings &&
    result.data.cache == data.cache && result.remaining == entropy)

private def context (initial : CandidateData) (route : String) (now : Nat)
    (body : Bytes := ⟨#[0, 255, 10]⟩) (hash : Hash := sha256) : IO (CandidateData × Context) := do
  let (data, empty) ← requireOk "empty" (initial.putBlob hash .empty)
  let (data, captures) ← requireOk "captures" (data.putBlob hash (encoded (.object [])))
  let (data, body) ← requireOk "body" (data.putBlob hash body)
  let content := Value.object [
    ("caller_id", .str "founder"), ("route", .str route),
    ("body_mode", .str (bodyMode route)), ("captures", blobValue captures),
    ("query", blobValue empty), ("body", blobValue body)]
  return (data, ⟨⟨"founder", "principal", "key", empty, empty⟩, now, content⟩)

private def source (root : SealedRoot) : Basis := ⟨root.state.store, root.state.generation,
  root.state.counters.operation, root.state.counters.operation, root.state.counters.catalog⟩

private def typed (name : String) (reference : BlobRef) : Value :=
  .object [("format", .str name), ("version", .int 1), ("blob", blobValue reference)]

private def profile (initial : CandidateData) (caller : String) :
    IO (CandidateData × AnyRecordRef) := do
  let (data, binary) ← requireOk "profile_binary" (initial.putBlob sha256 ⟨#[1]⟩)
  let (data, runtime) ← requireOk "profile_runtime" (data.putBlob sha256 ⟨#[2]⟩)
  let (data, executable) ← requireOk "profile_executable" (data.putBlob sha256 ⟨#[3]⟩)
  let (data, source) ← requireOk "profile_source" (data.putBlob sha256 ⟨#[4]⟩)
  let targets := Value.arr [.str "A", .str "B"]
  let raw := Value.object [("version", .int 2),
    ("runtime", .object [("sha256", .str runtime.digest.hex)]),
    ("kernels", .arr [.object [("name", .str "leanchecker")]]),
    ("comparator", .object [("sha256", .str executable.digest.hex),
      ("source_sha256", .str source.digest.hex), ("targets", targets)])]
  let profileId := "sha256:" ++ (sha256 (encoded raw)).hex
  let (data, raw) ← requireOk "profile_raw" (data.putBlob sha256
    (encoded (put raw "id" (.str profileId))))
  let (data, targetBytes) ← requireOk "profile_targets" (data.putBlob sha256 (encoded
    (.object [("format", .str "fvapi.comparator-targets.v1"), ("version", .int 1),
      ("targets", targets)])))
  let (data, execution) ← requireOk "profile_execution" (data.putBlob sha256 (encoded
    (.object [("format", .str "fvapi.execution-identity.v1"), ("version", .int 1),
      ("profile_id", .str profileId),
      ("build", .object [("label", .str "build"), ("binary", blobValue binary)]),
      ("runtime", blobValue runtime), ("comparator", .object [
        ("label", .str "comparator"), ("executable", blobValue executable),
        ("source", blobValue source), ("targets", targets)])])))
  requireOk "profile_descriptor" (data.putRecord sha256 .verificationProfile (.object [
    ("caller_id", .str caller), ("profile_id", .str profileId),
    ("profile", typed "fvapi.verification-profile" raw),
    ("execution", typed "fvapi.execution-identity.v1" execution),
    ("build", .object [("label", .str "build"), ("binary", blobValue binary),
      ("runtime", blobValue runtime)]),
    ("comparator", .object [("label", .str "comparator"), ("executable", blobValue executable),
      ("source", blobValue source), ("targets", typed "fvapi.comparator-targets.v1" targetBytes)]),
    ("recorded_ms", .int 0)]))

private def challenge (initial : CandidateData) : IO (CandidateData × AnyRecordRef) := do
  let (data, challenge) ← requireOk "challenge_bytes" (initial.putBlob sha256 ⟨#[12]⟩)
  let (data, source) ← requireOk "source_bytes" (data.putBlob sha256 ⟨#[13]⟩)
  requireOk "challenge_descriptor" (data.putRecord sha256 .challenge (.object [
    ("caller_id", .str "founder"), ("format", .str "fvapi.challenge.v1"), ("version", .int 1),
    ("challenge", blobValue challenge), ("expected_source", blobValue source),
    ("snapshot_sha256", .str source.digest.hex), ("provenance", .str "founder_provisioned"),
    ("provisioned_ms", .int 0)]))

private def admission (initial : CandidateData) (generation : Nat)
    (profile challenge : AnyRecordRef)
    (now : Nat) : IO (CandidateData × Entry × Value × BlobRef) := do
  let identity : EntryId := ⟨"entry.synthetic", 1⟩
  let (data, archive) ← requireOk "archive" (initial.putBlob sha256 ⟨#[42]⟩)
  let (data, evidenceBlob) ← requireOk "evidenceBlob" (data.putBlob sha256 (encoded (.object [])))
  let target := Value.object [("spec_id", .str "spec.synthetic"),
    ("statement_digest", .str ("v1:" ++ String.ofList (List.replicate 64 '0'))),
    ("module", .str "Synthetic"), ("declaration", .str "claim")]
  let (data, evidence) ← requireOk "evidence" (data.putRecord sha256 .evidence (.object [
    ("caller_id", .str "founder"), ("entry", entryValue identity), ("target", target),
    ("profile", refValue profile), ("challenge", refValue challenge),
    ("challenge_export", blobValue evidenceBlob), ("solution_export", blobValue evidenceBlob),
    ("config", typed "fvapi.comparator-config.v1" evidenceBlob),
    ("allowlist", typed "fvapi.axiom-allowlist.v1" evidenceBlob),
    ("report", typed "fvapi.replay-report.v1" evidenceBlob), ("kernels", .arr [.object [
      ("name", .str "leanchecker"), ("status", .str "accept"), ("wall_ms", .int 0),
      ("rc", .int 0)]]), ("at_ms", .int now)]))
  let stream := Stream.evidence identity
  let (data, segment) ← requireOk "evidence_segment" (data.putRecord sha256 .segment (.object [
    ("caller_id", .str "founder"), ("stream", streamValue stream),
    ("generation", .int generation), ("first", .int 1), ("last", .int 1), ("count", .int 1),
    ("items", .arr [refValue evidence])]))
  let head ← requireOk "evidence_head" (appendDirectory "founder" sha256 ⟨stream, 0, 0, none⟩
    [⟨stream, ⟨1, 1, 1⟩, segment⟩])
  let some directory := head.root | throw (IO.userError "evidence directory")
  let data ← requireOk "evidence_directory" (prepareDirectory "founder" sha256 data directory)
  let subject := Value.object [("name", .str "synthetic"),
    ("artifact_sha256", .str archive.digest.hex)]
  let binding := Value.object [("subject", subject), ("targets", .arr [target]),
    ("archive", blobValue archive), ("unpacked_bytes", .int 1)]
  let receipt := Value.object [("caller_id", .str "founder"), ("entry", entryValue identity),
    ("binding", binding), ("challenge", refValue challenge), ("profile", refValue profile),
    ("evidence", headValue head), ("at_ms", .int now)]
  let (data, receiptRef) ← requireOk "admission_receipt"
    (data.putRecord sha256 .admissionReceipt receipt)
  let payload := Value.object [("caller_id", .str "founder"), ("id", .str identity.id),
    ("revision", .int 1), ("title", .str "synthetic"), ("entry_kind", .str "checker"),
    ("claim", .str "synthetic"), ("subject", subject), ("targets", .arr [target]),
    ("checker", .object [("spec_id", .str "spec.synthetic"), ("declaration", .str "claim"),
      ("coverage", .str "full")]), ("toolchain", .str "lean-4.35.0"),
    ("licence_spdx", .str "Apache-2.0"), ("terms", .str "provisional: internal evaluation only"),
    ("archive", blobValue archive), ("unpacked_bytes", .int 1),
    ("admission", refValue receiptRef), ("admitted_ms", .int now)]
  return (data, ⟨identity, payload⟩, receipt, archive)

private def delivery (initial : CandidateData) (root : SealedRoot) (ctx : Context)
    (result : AnswerResult) (answerId : String) (profile : AnyRecordRef)
    (offered : List BlobRef) (now : Nat) : IO (CandidateData × Value) := do
  let (data, content) ← requireOk "delivery_content"
    (initial.putRecord sha256 .requestContent ctx.content)
  let operation := textAt ctx.content "route"
  let (data, audit) ← requireOk "delivery_audit" (data.putRecord sha256 .requestRecord
    (auditValue content (auditFor root.state ctx operation 200
      (if operation = "lookup" then "hit" else "accept"))))
  let answer : Answer := ⟨ctx.actor.caller, answerId, root.state.counters.request + 1,
    now, source root, result⟩
  let address : AddressMap := fun logical =>
    if logical = .audit (root.state.counters.request + 1) then audit else root.data.address logical
  let (data, reference) ← requireOk "delivery_answer"
    (data.putRecord sha256 .answer (answerValue address answer))
  let identity := match result with
    | .lookup _ identity => identity.getD ⟨"", 0⟩ | .check identity _ _ _ _ _ _ => identity
  return (data, .object [("caller_id", .str ctx.actor.caller),
    ("event", .str "reference_issued"), ("request", refValue audit),
    ("answer", refValue reference), ("entry", entryValue identity),
    ("offered", .arr (offered.map blobValue)),
    ("terms", .str "provisional: internal evaluation only"),
    ("profile", refValue profile), ("principal", .str ctx.actor.principal),
    ("credential_id", .str ctx.actor.credential), ("scope", blobValue ctx.actor.scope),
    ("policy", blobValue ctx.actor.policy), ("at_ms", .int now)])

private def current (reference : AnyRecordRef) (number : Nat) : Bytes :=
  encodeCurrent (.object [("format", .str "fvapi.store.current.v1"),
    ("generation", refValue reference), ("number", .int number)])

private def observations (root : SealedRoot) (adoption : Except ReadError Unit := .ok ()) :
    StartupObservations := ⟨.ok (), .bytes root.current, root.data.observe, adoption⟩

private def corrupt (name : String) (bytes : Bytes) (observed : ObjectObservations)
    (wanted : ReadError) (expectedReads : List ObjectKey) : IO Unit := do
  let (result, reads) := opened sha256 limits bytes observed
  expect name (match result with
    | .error error => error == wanted && reads == expectedReads
    | .ok _ => false)

private def single (bytes : Bytes) (number : Nat := 0) : Bytes × ObjectObservations × ObjectKey :=
  let reference : AnyRecordRef := ⟨.generation, sha256 bytes, bytes.size⟩
  let key := objectKey (.record reference)
  (current reference number, (fun asked => if asked = key then .bytes bytes else .missing), key)

private def refusalControls (genesis normal : SealedRoot) : IO Unit := do
  let key := objectKey (.record genesis.reference)
  corrupt "current_shape" ⟨#[0, 255]⟩ genesis.data.observe (.corrupt .current) []
  corrupt "missing_root" genesis.current (fun _ => .missing) (.corrupt .node) [key]
  corrupt "wrong_node" genesis.current (fun _ => .wrongNode) (.corrupt .node) [key]
  corrupt "root_io" genesis.current (fun _ => .io "read" 5 (some ("close", 9)))
    (.io "read" 5 (some ("close", 9))) [key]
  corrupt "asserted_length"
    (current { genesis.reference with bytes := genesis.reference.bytes + 1 } 0)
    genesis.data.observe (.corrupt .length) [key]
  let .bytes bytes := genesis.data.observe key | throw (IO.userError "genesis bytes")
  corrupt "digest_before_decode" genesis.current (fun _ => .bytes ⟨bytes.data.map fun _ => 0⟩)
    (.corrupt .digest) [key]
  let (control, observed, rootKey) := single (encoded (.object []))
  corrupt "generic_envelope" control observed (.corrupt .genericEnvelope) [rootKey]
  let (control, observed, rootKey) := single (encodeRecord .generation (.object []))
  corrupt "local_payload" control observed (.corrupt .payload) [rootKey]
  let (control, observed, rootKey) := single (encodeRecord .challenge (.object []))
  corrupt "expected_kind_before_payload" control observed (.corrupt .expectedKind) [rootKey]
  let unsupported := encoded (.object [("format", .str "fvapi.store.v1"),
    ("kind", .str "generation"), ("version", .int 2), ("requires", .arr []),
    ("payload", .object [])])
  let (control, observed, rootKey) := single unsupported
  corrupt "unsupported_before_local" control observed (.unsupported (.version 2)) [rootKey]
  corrupt "number_after_closure" (current genesis.reference 1) genesis.data.observe
    (.corrupt .current) [key]
  let some generation := normal.data.world.records normal.reference |
    throw (IO.userError "normal generation")
  let changed := put generation "catalog_revision" (.int (normal.state.counters.catalog + 1))
  let changedBytes := encodeRecord .generation changed
  let reference : AnyRecordRef := ⟨.generation, sha256 changedBytes, changedBytes.size⟩
  let changedKey := objectKey (.record reference)
  let observed : ObjectObservations := fun asked =>
    if asked = changedKey then .bytes changedBytes else normal.data.observe asked
  let (_, trace) := visitList sha256 observed [] [.record reference]
  corrupt "global_counters" (current reference normal.state.generation) observed
    (.corrupt .graph) trace
  let childBytes := encoded (.object [("format", .str "fvapi.store.v1"),
    ("kind", .str "history-node"), ("version", .int 2), ("requires", .arr []),
    ("payload", .object [])])
  let childRef : AnyRecordRef := ⟨.historyNode, sha256 childBytes, childBytes.size⟩
  let head := put (field generation "authority") "root" (refValue childRef)
  let generationBytes := encodeRecord .generation (put generation "authority" head)
  let generationRef : AnyRecordRef := ⟨.generation, sha256 generationBytes, generationBytes.size⟩
  let parentKey := objectKey (.record generationRef)
  let childKey := objectKey (.record childRef)
  let ordered : ObjectObservations := fun asked =>
    if asked = parentKey then .bytes generationBytes
    else if asked = childKey then .bytes childBytes else .io "read" 5 none
  corrupt "earlier_child_before_number_and_io" (current generationRef 999) ordered
    (.unsupported (.version 2)) [parentKey, childKey]
  let (refused, trace) := startupObserved sha256 limits (observations genesis
    (.error (.io "sync_directory" 5 none)))
  expect "adoption_refusal_no_state" (match refused with
    | .error (.io "sync_directory" 5 none) => trace = [.beforeRead, .currentRead,
        .objectRead key, .globalValidation, .adoption]
    | _ => false)
  let (_, trace) := startupObserved sha256 limits { observations genesis with
    beforeRead := .error (.io "lock" 11 none) }
  expect "before_current_refusal_trace" (trace = [.beforeRead])
  let (_, trace) := startupObserved sha256 limits { observations genesis with current := .missing }
  expect "current_refusal_trace" (trace = [.beforeRead, .currentRead])
  let (_, trace) := startupObserved sha256 limits { observations genesis with
    current := .bytes (current genesis.reference 1) }
  expect "number_refusal_trace" (trace = [.beforeRead, .currentRead, .objectRead key,
    .globalValidation])

private def genesisRoot (founder : String) (hash : Hash) (store : String) (now : Nat) :
    IO SealedRoot := do
  let frozen ← requireOk "genesis_frozen" (sealGenesis founder hash store now)
  let sealed ← requireOk "genesis" (sealGenesisLive founder hash store now)
  expect "live_genesis_agrees" (LiveCheck.agrees (fun _ => false) frozen sealed &&
    LiveCheck.exact hash sealed)
  return sealed

private def candidateId (n : Nat) : String :=
  Fvapi.Hash.hex ((List.range 16).map fun index =>
    UInt8.ofNat (n / 256 ^ (15 - index) % 256)).toByteArray

/-- One SW-K2 seal (`sealBatchChunks`, the driver's seal): after it every kind's sidecar is well
formed (E-A56 P23) and flattens to `index`; with `reopen`, startup over the sealed bytes seeds the
same sidecar (every 8th batch: startup replays the whole history). -/
private def k2Seal (before : SealedRoot) (data : CandidateData) (commands : List Command)
    (now : Nat) (entropy : List Entropy) (profile : Limits) (reopen : Bool) : IO SealedRoot := do
  let result ← prepared before data commands now entropy
  if ¬ result.outcomes.all Except.isOk then
    throw (IO.userError (s!"store-startup: k2 command rejected at operation " ++
      s!"{before.state.counters.operation}: {repr ((result.outcomes.filter (!·.isOk)).take 1 |>.map
        fun outcome => outcome.map fun settled => settled.counters)}"))
  -- K2's size-cache seal layer (scientist-22 F1) vs the frozen seal: same root, exact cache.
  let sealed ← requireOk "k2_seal"
    (sealBatchChunksSized before.state.founder sha256 profile before result.state result.data now)
  let frozen ← requireOk "k2_seal_frozen"
    (sealBatchChunks before.state.founder sha256 profile before result.state result.data now)
  if sealed.current != frozen.current || chunkRows sealed.chunks != chunkRows frozen.chunks then
    throw (IO.userError (s!"store-startup: k2 sized seal differs from the frozen seal at " ++
      s!"{sealed.state.generation}: FAIL"))
  for kind in indexKinds do
    for (_, part) in (sealed.chunks.get kind).parts.toList do
      if let some reference := part.ref then
        match (sealed.sizes.get kind).get? reference.digest.hex with
        | some n =>
          if n != part.items.length then
            throw (IO.userError s!"store-startup: k2 size cache {repr kind}: FAIL")
        | none =>
          throw (IO.userError
            s!"store-startup: k2 size cache misses a clean part {repr kind}: FAIL")
  for kind in indexKinds do
    let chunks := sealed.chunks.get kind
    if !(chunks.wellFormed && chunks.flatten == index sealed.state kind) then
      throw (IO.userError
        s!"store-startup: k2 sidecar {repr kind} at generation {sealed.state.generation}: FAIL")
  if reopen then
    let (loaded, _) := opened sha256 profile sealed.current sealed.data.observe
    let loaded ← requireOk "k2_startup" loaded
    if chunkRows loaded.chunks != chunkRows sealed.chunks then
      throw (IO.userError
        s!"store-startup: k2 reopen sidecar at generation {sealed.state.generation}: FAIL")
  return sealed

/-- SW-K2 scenario: 1,120 idempotent requests, 1,152 misses, then 704 closed misses, 16 commands
per batch, every batch a crossing (tail bytes 1): parts split, shrink, merge and borrow; each seal
checked against `index` and against startup's seed. -/
private def k2Scenario (genesis : SealedRoot) : IO Unit := do
  let profile := { limits with tailBytes := 1 }
  let mut root := genesis
  let mut ids := 0
  for b in [0:70] do
    let (data, ctx) ← context root.data "request" (100 + b)
    let commands := (List.range 16).map fun i =>
      Command.request ctx ⟨"synthetic", none, some ""⟩ (some s!"key-{b * 16 + i}")
    let entropy := (List.range 16).map fun i => Entropy.candidate (candidateId (ids + i + 1))
    ids := ids + 16
    root ← k2Seal root data commands (100 + b) entropy profile (b % 8 == 7 || b == 69)
  IO.println s!"store-startup: k2 requests {root.state.counters.operation}: PASS"
  for b in [0:72] do
    let (data, ctx) ← context root.data "lookup" (200 + b)
    let base := source root
    let commands := (List.range 16).map fun i =>
      Command.lookup ⟨ctx, ⟨some s!"spec.k2.{b * 16 + i}", none, none⟩,
        { base with decisionOperation := base.decisionOperation + i }, 0, none, none⟩
    let entropy := (List.range 48).map fun i => Entropy.candidate (candidateId (ids + i + 1))
    ids := ids + 48
    root ← k2Seal root data commands (200 + b) entropy profile (b % 8 == 7 || b == 71)
  IO.println s!"store-startup: k2 misses {root.state.counters.operation}: PASS"
  let open_ := (currentRows root.state).filter fun row => row.origin.kind = .miss
  for b in [0:44] do
    let (data, ctx) ← context root.data "decline" (300 + b)
    let commands := ((open_.drop (b * 16)).take 16).map fun row =>
      Command.update ⟨ctx, row.id, row.revision, "decline", .declined, none, none,
        some "k2 closure", none⟩
    root ← k2Seal root data commands (300 + b) [] profile (b % 4 == 3 || b == 43)
  let sizes := (root.chunks.get .openMiss).parts.toList.map fun entry => entry.2.items.length
  IO.println (s!"store-startup: k2 seals=186 rows={(index root.state .rows).length} " ++
    s!"idempotency={(index root.state .idempotency).length} " ++
    s!"open-miss={(index root.state .openMiss).length} open-miss-parts={sizes}: PASS")

def main (args : List String) : IO Unit := do
  let genesis ← genesisRoot "founder" sha256 (sampleId '0') 0
  roundtrip "genesis" genesis
  -- 186 seals of 16 commands through the reference decision = minutes: for a change of the parts.
  if args.contains "--parts" then k2Scenario genesis
  let alternate ← genesisRoot "other" sha256 (sampleId '1') 13
  roundtrip "alternate_genesis" alternate
  let alternateHash : Hash := fun bytes =>
    let ordinary := sha256 bytes
    match Fvapi.Json.decode bytes with
    | .ok envelope =>
      if textAt envelope "kind" = "history-node" then ordinary
      else ⟨String.ofList ordinary.hex.toList.reverse⟩
    | .error _ => ⟨String.ofList ordinary.hex.toList.reverse⟩
  let alternateRoot ← genesisRoot "founder" alternateHash (sampleId '2') 0
  let (data, alternateContext) ← context alternateRoot.data "request" 1
    (hash := alternateHash)
  let alternateRoot ← batch alternateRoot data [.request alternateContext
    ⟨"alternate digest observation", none, none⟩ none] 2 [.candidate (sampleId 'e')]
    (hash := alternateHash) (chunked := false)
  roundtrip "non_sha256_observation" alternateRoot (hash := alternateHash) (chunked := false)
  let (data, ctx) ← context genesis.data "request" 1
  let created ← batch genesis data [.request ctx ⟨"synthetic", none, some ""⟩ (some "key"),
    .request ctx ⟨"synthetic", none, some ""⟩ (some "key")] 2 [.candidate (sampleId 'a')]
  roundtrip "created_replay_same_group" created
  expect "replay_audit_only" (created.state.counters.operation = 2 ∧
    created.state.counters.request = 2 ∧ created.state.counters.change = 1)
  let (data, ctx) ← context created.data "lookup" 3
  let lookup : Lookup := ⟨ctx, ⟨some "spec.synthetic", none, none⟩, source created,
    0, none, none⟩
  let misses ← batch created data [.lookup lookup, .lookup { lookup with
    basis := { source created with decisionOperation := created.state.counters.operation + 1 } }]
    4 [.candidate (sampleId 'b'), .candidate (sampleId 'c'), .candidate (sampleId 'd')]
  roundtrip "miss_create_coalesce" misses
  let some old := latestRow misses.state "founder" (sampleId 'b') |
    throw (IO.userError "miss row")
  let (data, claim) ← context misses.data "claim" 5
  let (data, release) ← context data "release" 5
  let (data, resolve) ← context data "resolve" 5
  let active : Attempt := ⟨1, 1, 1, .active, 5, 15, none⟩
  let ended : Attempt := ⟨1, 2, 2, .released, 5, 15, some 5⟩
  let updates ← batch misses data [
    .update ⟨claim, old.id, old.revision, "claim", .beingProved, none, none, none, some active⟩,
    .update ⟨release, old.id, old.revision + 1, "release", .queued, none, none, none, some ended⟩,
    .update ⟨resolve, old.id, old.revision + 2, "resolve", .queued,
      some ⟨"resolved synthetic", misses.state.counters.request + 3⟩, none, none, none⟩] 5
  roundtrip "updates_attempts_resolve" updates
  let some resolvedRow := latestRow updates.state "founder" (sampleId 'b') |
    throw (IO.userError "resolved row")
  let (data, declined) ← context updates.data "decline" 6
  let updates ← batch updates data [.update ⟨declined, resolvedRow.id, resolvedRow.revision,
    "decline", .declined, resolvedRow.resolved, none, some "synthetic closure", none⟩] 6
  roundtrip "retained_resolution_after_resolve" updates
  let (data, failed) ← context updates.data "check" 6
  let audited ← batch updates data [.semanticFailure
    ⟨failed, "check", 404, "unknown_entry", source updates⟩] 6
  roundtrip "semantic_failure_audit" audited
  let checkpointed ← sealBoth genesis created.state created.data 2 { limits with tailBytes := 1 }
  roundtrip "checkpoint_all_indexes" checkpointed { limits with tailBytes := 1 }
  let checkpointTail ← batch checkpointed misses.data [.noop "founder"] 4 [] limits
  roundtrip "checkpoint_noop_base" checkpointTail
  let (data, profileRef) ← profile audited.data "founder"
  let provisioned ← batch audited data [.provision "founder" profileRef] 7
  roundtrip "profile_provision" provisioned
  let (data, challengeRef) ← challenge provisioned.data
  let challenged ← batch provisioned data [.provision "founder" challengeRef] 8
  if args.contains "--probe-forward-entry" then
    let (data, entry, receipt, archive) ← admission challenged.data
      (challenged.state.generation + 2) profileRef challengeRef 10
    let (data, ctx) ← context data "admit" 10
    FvapiProof.Store.StartupForward.probe limits challenged data ctx entry receipt archive
      profileRef
  let (data, entry, receipt, archive) ← admission challenged.data
    (challenged.state.generation + 1) profileRef challengeRef 10
  let (data, ctx) ← context data "admit" 10
  let admitted ← batch challenged data [.admit ⟨ctx, entry, 0, receipt,
    some (sampleId 'a', 1), none⟩] 10
  roundtrip "admission_evidence_and_row" admitted
  let (data, ctx) ← context admitted.data "lookup" 11
  let hitKeys : Keys := ⟨some "spec.synthetic", none, none⟩
  let (data, receipt) ← delivery data admitted ctx (.lookup hitKeys (some entry.identity))
    (sampleId 'e') profileRef [archive] 11
  let hit ← batch admitted data [.lookup ⟨ctx, hitKeys, source admitted,
    admitted.state.counters.catalog, some entry.identity, some receipt⟩] 11
    [.candidate (sampleId 'e')]
  roundtrip "lookup_hit_delivery" hit
  let issued ← batch hit hit.data [.issue "founder" (put receipt "at_ms" (.int 12))] 12
  roundtrip "reference_issuance" issued
  let (data, ctx) ← context issued.data "check" 13
  let (data, output) ← requireOk "check_output" (data.putBlob sha256 ⟨#[90]⟩)
  let (data, certificate) ← requireOk "check_certificate" (data.putBlob sha256 ⟨#[91]⟩)
  let input : BlobRef := ⟨⟨textAt (field ctx.content "body") "sha256"⟩,
    numberAt (field ctx.content "body") "bytes"⟩
  let result := AnswerResult.check entry.identity "spec.synthetic" input output true true
    (.certificate certificate)
  let (data, receipt) ← delivery data issued ctx result (sampleId 'f') profileRef
    [archive, certificate] 13
  let checked ← batch issued data [.check ⟨ctx, source issued, issued.state.counters.catalog,
    entry.identity, "spec.synthetic", input, output, true, true, .certificate certificate,
    receipt⟩] 13 [.candidate (sampleId 'f')] { limits with tailBytes := 1 }
  roundtrip "certificate_check_full_checkpoint" checked { limits with tailBytes := 1 }
  let tail ← batch checked checked.data [.issue "founder" (put receipt "at_ms" (.int 14))] 14
  roundtrip "checkpoint_prefix_and_tail" tail
  expect "all_authority_command_tags"
    ((tail.state.authority.map Event.command).eraseDups.length = 11)
  let (data, foreignRef) ← profile provisioned.data "other"
  provisionUnchanged "profile_foreign_command_fresh" audited data "other" profileRef
  provisionUnchanged "profile_foreign_descriptor_fresh" audited data "founder" foreignRef
  provisionUnchanged "profile_foreign_both_fresh" audited data "other" foreignRef
  provisionUnchanged "profile_foreign_command_existing" provisioned data "other" profileRef
  provisionUnchanged "profile_existing_founder_noop" provisioned data "founder" profileRef false
  -- E-A27 excludes this image from healthy publication; import must preserve its refusal.
  let malformed := extend audited.state "provision" "founder" [] [] [] [] [] [] [] [foreignRef]
  let data ← requireOk "foreign_profile_fixture" (prepareRecords historyHead? "founder" sha256
    audited.state data malformed (.provisioned foreignRef))
  let mismatched ← sealBoth audited { malformed with generation := audited.state.generation + 1 }
    data 7
  provisionUnchanged "profile_foreign_descriptor_existing" mismatched data "founder" foreignRef
  provisionUnchanged "profile_foreign_both_existing" mismatched data "other" foreignRef
  let fixture := DevFixture.encode (DevFixture.rootNodes mismatched mismatched.data false) {}
  let header := match fixture.1 with
    | .obj members => Value.object (("op", .str "import") :: ("blobs", .arr []) :: members)
    | _ => .null
  let (imported, _) ← requireOk "foreign_profile_import" (DevFixture.decode header fixture.2)
  let .bytes importedCurrent := sourceFromImage 1 imported.live "CURRENT" |
    throw (IO.userError "foreign profile CURRENT")
  let (refused, _) := opened sha256 limits importedCurrent (observationsFromImage 1 imported.live)
  expect "profile_founder_Q8" (match refused with
    | .error (.corrupt .graph) => true | _ => false)
  IO.println "store-startup: Q8 producer=caller_reference; import=corrupt(graph); firing=b1982be"
  refusalControls genesis created
  let observed : ObjectObservations := fun key =>
    if key = objectKey (.record genesis.reference) then .io "read" 5 none
    else provisioned.data.observe key
  let (loaded, _) := opened sha256 limits provisioned.current observed
  expect "previous_generation_provenance_only" loaded.isOk
  let binary : BlobRef := ⟨sha256 ⟨#[0, 255, 10]⟩, 3⟩
  let loaded ← requireOk "binary_roundtrip" loaded
  expect "binary_bytes_preserved" (loaded.data.observe (objectKey (.blob binary)) =
    SourceRead.bytes ⟨#[0, 255, 10]⟩)
  let model : ModelIO.Machine := ModelIO.fresh 65536 16777216 65536
    ((List.range' 1 256).map fun n => .candidate (Fvapi.Hash.hex
      ((List.range 16).map fun index => UInt8.ofNat (n / 256 ^ (15 - index) % 256)).toByteArray))
  let initialized ← requireOk "model_init" (ModelIO.run
    (ModelWriter.initialization model .renameNoReplace genesis))
  let committed ← requireOk "model_commit" (ModelIO.run
    (ModelWriter.publication initialized .renameNoReplace genesis created [sampleId 'f']))
  let .bytes current := sourceFromImage 1 committed.persistence.project.live "CURRENT" |
    throw (IO.userError "model CURRENT")
  let (result, _) := opened sha256 limits current
    (observationsFromImage 1 committed.persistence.project.live)
  let recovered ← requireOk "model_image_startup" result
  expect "actual_model_image" (stateValue recovered = stateValue created ∧
    committed.acknowledged.map id = [⟨sampleId 'f', 1⟩])
