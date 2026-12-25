import Fvapi.Store.DevCommand
import Fvapi.Store.Seal
import Fvapi.Store.TraversalFast
import Fvapi.Store.TraversalDemand

namespace Fvapi.Store

open Fvapi.Json

namespace Startup

private def graph {α : Type} : Except ReadError α := .error (.corrupt .graph)

private def required {α : Type} : Option α → Except ReadError α
  | none => graph
  | some value => .ok value

private def record (world : World) (value : Value) (kind : Kind) :
    Except ReadError (AnyRecordRef × Value) := do
  let some (.record ref) := objectRefOf value | graph
  if ref.kind ≠ kind then graph else return (ref, ← required (world.records ref))

private def entry (value : Value) : EntryId :=
  ⟨textAt value "id", numberAt value "revision"⟩

/-- Initial authority extraction defers stream-generation checks until replay supplies their
independent state oracle. The shared directory decoder still checks every stored summary. -/
private def historyValues (world : World) (head : Value) (stream : Stream) :
    Except ReadError (List Value) := do
  if ¬ HeadLocal head then graph
  else if numberAt head "count" = 0 then return []
  else
    let ref ← required (historyRef? (field head "root"))
    let directory ← required (directoryAt? 6 world stream ref)
    return directory.flatten.flatMap (blockItems world)

/-- The stored request record's typed context: actor fields + receipt time from the audit
payload, the exact content payload from its request-content record. -/
private def contextOf (world : World) (effect : Value) : Except ReadError Context := do
  let (_, audit) ← record world (field effect "request") .requestRecord
  let (_, content) ← record world (field audit "content") .requestContent
  return ⟨DevCommand.actor audit, numberAt audit "received_ms", content⟩

private def appendedAttempt (world : World) (old : Row) (payload : Value) :
    Except ReadError (Option Value) := do
  let items ← historyValues world (field payload "attempts") (.attempts old.caller old.id)
  match items.drop old.attempts.length with
  | [] => return none
  | [value] => return some value
  | _ => graph

private def attemptAt (world : World) : Option Value → Except ReadError (Option Attempt)
  | none => .ok none
  | some reference => do
    let (_, payload) ← record world reference .rowAttempt
    let some attempt := DevCommand.attemptOf payload | graph
    return some attempt

/-- Stored authority → a typed command + facts that re-derive it. Reviewed `ReplayFrom`
quantifies typed commands, so the witness projects stored records directly (decode's field
projections over `world.records`); `replayTyped`'s guards + reconstruct's final checks decide
validity, so a witness can only fail to find an accepted command, never admit an invalid store.
request-replay names the first caller-owned keyed origin: replay appends only its audit + event. -/
private def witness (state : State) (world : World) (effect : Value) :
    Except ReadError (Command × Facts) := do
  let caller := textAt effect "caller_id"
  match textAt effect "command" with
  | "provision" =>
    let some (.record ref) := objectRefOf (field effect "descriptor") | graph
    return (.provision caller ref, ⟨0, []⟩)
  | "issue-reference" =>
    let (_, receipt) ← record world (field effect "receipt") .deliveryReceipt
    return (.issue caller receipt, ⟨0, []⟩)
  | "request-created" =>
    let ctx ← contextOf world effect
    let (_, origin) ← record world (field effect "origin") .rowOrigin
    let (_, row) ← record world (field effect "row") .rowRevision
    return (.request ctx ⟨textAt origin "statement",
        DevCommand.optionalString (field origin "keys") "artifact_sha256",
        DevCommand.optionalString origin "note"⟩
        (DevCommand.optionalString origin "idempotency_key"),
      ⟨numberAt row "updated_ms", [.candidate (textAt origin "id")]⟩)
  | "request-replay" =>
    let ctx ← contextOf world effect
    let origin ← required (state.origins.find? fun origin =>
      origin.caller == caller && origin.kind == .request && origin.idempotency.isSome)
    let intent ← required origin.intent
    return (.request ctx intent origin.idempotency, ⟨ctx.received, []⟩)
  | "lookup-hit" | "lookup-miss-new" | "lookup-miss-coalesce" =>
    let ctx ← contextOf world effect
    let (_, answer) ← record world (field effect "answer") .answer
    let result := field answer "result"
    let hit := textAt effect "command" == "lookup-hit"
    let rowEntropy ← if textAt effect "command" = "lookup-miss-new" then do
        let (_, row) ← record world (field effect "row") .rowRevision
        pure [Entropy.candidate (textAt row "id")]
      else pure []
    let issuance ← if hit then do
        let (_, receipt) ← record world (field effect "receipt") .deliveryReceipt
        pure (some receipt)
      else pure none
    let basis := field answer "basis"
    return (.lookup ⟨ctx, DevCommand.keys (field result "keys"), DevCommand.basis basis,
        numberAt basis "catalog_revision",
        if hit then some (DevCommand.entry (field result "entry")) else none, issuance⟩,
      ⟨numberAt answer "at_ms", rowEntropy ++ [.candidate (textAt answer "id")]⟩)
  | "check-answer" =>
    let ctx ← contextOf world effect
    let (_, answer) ← record world (field effect "answer") .answer
    let result := field answer "result"
    let (_, issued) ← record world (field effect "receipt") .deliveryReceipt
    let some verified := DevCommand.verificationOf (field result "verification") | graph
    let basis := field answer "basis"
    return (.check ⟨ctx, DevCommand.basis basis, numberAt basis "catalog_revision",
        DevCommand.entry (field result "entry"), textAt result "spec_id",
        DevCommand.blob (field result "input"),
        DevCommand.blob (field (field result "output") "blob"),
        textAt result "verdict" == "accept", textAt result "coverage" == "full", verified, issued⟩,
      ⟨numberAt answer "at_ms", [.candidate (textAt answer "id")]⟩)
  | "row-update" =>
    let ctx ← contextOf world effect
    let (_, payload) ← record world (field effect "row") .rowRevision
    let old ← required (latestRow state caller (textAt payload "id"))
    let attempt ← attemptAt world (← appendedAttempt world old payload)
    let (_, audit) ← record world (field effect "request") .requestRecord
    let some status := DevCommand.rowState (textAt payload "state") | graph
    -- A retained resolution is immutable; a new one names this command's audit ordinal.
    let resolved := match old.resolved with
      | some retained => some retained
      | none => (member payload "resolved").map fun supplied =>
          ⟨textAt supplied "statement", state.counters.request + 1⟩
    return (.update ⟨ctx, old.id, old.revision, textAt audit "route", status, resolved,
        (member payload "entry").map DevCommand.entry, DevCommand.optionalString payload "reason",
        attempt⟩,
      ⟨numberAt payload "updated_ms", []⟩)
  | "admit" =>
    let ctx ← contextOf world effect
    let (_, payload) ← record world (field effect "entry") .entryRevision
    let (_, receipt) ← record world (field effect "receipt") .admissionReceipt
    let (row, attempt) ← match member effect "row" with
      | none => pure (none, none)
      | some reference => do
        let (_, rowPayload) ← record world reference .rowRevision
        let old ← required (latestRow state caller (textAt rowPayload "id"))
        let attempt ← attemptAt world (← appendedAttempt world old rowPayload)
        pure (some (old.id, old.revision), attempt)
    return (.admit ⟨ctx, ⟨⟨textAt payload "id", numberAt payload "revision"⟩, payload⟩,
        latestEntryRevision state (textAt payload "id"), receipt, row, attempt⟩,
      ⟨numberAt payload "admitted_ms", []⟩)
  | "semantic-failure" =>
    let ctx ← contextOf world effect
    let (_, audit) ← record world (field effect "request") .requestRecord
    let source : Basis := ⟨state.store, prefixGeneration state state.counters.operation,
      state.counters.operation, state.counters.operation, state.counters.catalog⟩
    return (.semanticFailure ⟨ctx, textAt audit "route", numberAt audit "status",
        textAt audit "outcome", source⟩, ⟨ctx.received, []⟩)
  | _ => graph

private def bindMember (world : World) (data : CandidateData) (effect : Value)
    (name : String) (kind : Kind) (logical : Value → LogicalRef) :
    Except ReadError CandidateData :=
  match member effect name with
  | none => .ok data
  | some value => do
    let (ref, payload) ← record world value kind
    data.bind (logical payload) ref

private def bindReceipt (world : World) (data : CandidateData) (effect : Value) :
    Except ReadError CandidateData :=
  match member effect "receipt" with
  | none => pure data
  | some value => do
    let some (.record ref) := objectRefOf value | graph
    match ref.kind with
    | .admissionReceipt =>
      let (_, payload) ← record world value .admissionReceipt
      data.bind (.admission (entry (field payload "entry"))) ref
    | .deliveryReceipt => data.bind (.delivery (numberAt effect "operation")) ref
    | _ => graph

private def bindDescriptor (data : CandidateData) (effect : Value) :
    Except ReadError CandidateData :=
  match member effect "descriptor" with
  | none => pure data
  | some value => do
    let some (.record ref) := objectRefOf value | graph
    data.bind (.descriptor ref) ref

private def bindEffect (state : State) (world : World) (initial : CandidateData)
    (effect : Value) : Except ReadError CandidateData := do
  let data ← bindMember world initial effect "request" .requestRecord
    (fun _ => .audit (state.counters.request + 1))
  let data ← bindMember world data effect "origin" .rowOrigin
    (fun p => .origin (textAt p "caller_id") (textAt p "id"))
  let data ← bindMember world data effect "row" .rowRevision
    (fun p => .row (textAt p "caller_id") (textAt p "id") (numberAt p "revision"))
  let data ← bindMember world data effect "entry" .entryRevision (fun p => .entry (entry p))
  let data ← bindMember world data effect "answer" .answer
    (fun p => .answer (textAt p "caller_id") (textAt p "id"))
  let data ← bindReceipt world data effect
  bindDescriptor data effect

private def retainCache (hash : Hash) (cache : ReadCache) : Except ReadError CandidateData :=
  cache.foldlM (fun data item => do
    match item.key.space with
    | .blob =>
      let (data, ref) ← data.putBlob hash item.bytes
      if objectKey (.blob ref) = item.key then pure data else graph
    | .record =>
      let .ok (.obj members) := Fvapi.Json.decode item.bytes.toByteArray | graph
      let some kind := kindOfName (textAt (.obj members) "kind") | graph
      let (data, ref) ← data.putRecord hash kind (field (.obj members) "payload")
      if objectKey (.record ref) = item.key then pure data else graph) {}

/-- A group's stored events in order, each re-derived by the typed transition. -/
private def replayEvents (world : World) :
    State → CandidateData → List Value → Except ReadError (State × CandidateData)
  | working, data, [] => .ok (working, data)
  | working, data, value :: rest => do
    let data ← bindEffect working world data value
    let (command, facts) ← witness working world value
    let some next := replayTyped working command facts | graph
    if next.counters.operation ≠ working.counters.operation + 1 then graph
    let event ← required next.authority.getLast?
    if eventValue data.address event ≠ value then graph
    replayEvents world next data rest

/-- One committed group = one reviewed typed `Batch` step of `ReplayFrom`: every stored event
re-derived by the typed transition from its witness, then the group's single generation publish.
Closure, meaning, cross-record, history + view agreement are checked once over the final state
(`reconstruct`); the reviewed replay carries no per-prefix public construction. -/
private def replayGroup (world : World) (before : State)
    (initial : CandidateData) (values : List Value) :
    Except ReadError (State × CandidateData) := do
  let (working, data) ← replayEvents world before initial values
  if before.generation < maxNumber then
    return ({ working with generation := before.generation + 1 }, data)
  else graph

private def replayGroups (world : World) :
    Nat → State → CandidateData → List Value → Except ReadError (State × CandidateData)
  | _, state, data, [] => .ok (state, data)
  | 0, _, _, _ :: _ => graph
  | fuel + 1, state, data, value :: rest => do
    let generation := numberAt value "generation"
    if generation ≠ state.generation + 1 then graph
    let group := value :: rest.takeWhile (fun v => numberAt v "generation" == generation)
    let remaining := rest.dropWhile (fun v => numberAt v "generation" == generation)
    let (state, data) ← replayGroup world state data group
    if state.generation ≠ generation then graph
    replayGroups world fuel state data remaining

private def history (state : State) (world : World) (head : Value) (stream : Stream)
    (items : List Value) : Except ReadError Head := do
  let selected ← required (historyHead? state world head stream)
  let actual := selected.root.toList.flatMap fun d => d.flatten.flatMap (blockItems world)
  if actual = items then return selected else graph

/-- E-A56 P21/P23: at most one selected chunk of the checkpoint holds fewer than 512 items. -/
private def chunkOccupancy (world : World) (head : Value) (kind : IndexKind) :
    Except ReadError Unit := do
  if numberAt head "count" = 0 then return ()
  let ref ← required (historyRef? (field head "root"))
  let directory ← required (directoryAt? 6 world (.checkpoint kind) ref)
  if (directory.flatten.filter fun block => block.range.count < 512).length ≤ 1 then return ()
  else graph

private def view (limits : Limits) (state : State) (data : CandidateData) (world : World)
    (kind : IndexKind) (value : Value) : Except ReadError IndexView := do
  let covered := numberAt value "covered_operation"
  let count := numberAt value "tail_count"
  let bytes := numberAt value "tail_bytes"
  if ¬ (covered ≤ state.counters.operation ∧ count = state.counters.operation - covered ∧
      bytes = tailBytes (eventValue data.address) (state.authority.drop covered) ∧
      count ≤ limits.tailOperations ∧ bytes ≤ limits.tailBytes) then graph
  match member value "checkpoint" with
  | none => if covered = 0 then return ⟨none, covered, count, bytes⟩ else graph
  | some reference =>
    let (ref, checkpoint) ← record world reference .indexCheckpoint
    let source := field checkpoint "source"
    if textAt checkpoint "index" ≠ indexName kind ∨ numberAt source "operation" ≠ covered then
      graph
    let _ ← history state world (field source "authority") .authority
      ((state.authority.take covered).map (eventValue data.address))
    let _ ← history state world (field checkpoint "chunks") (.checkpoint kind)
      ((index (restrict state covered) kind).map (indexItemValue data.address))
    chunkOccupancy world (field checkpoint "chunks") kind
    return ⟨some ref, covered, count, bytes⟩

/-- SW-K2 seed (both startup routes): each kind's covered partition from its selected checkpoint's
chunk directory (validated by `view`), then the effects after its covered prefix. -/
private def sidecars (state : State) (world : World) (views : IndexViews) : IndexSidecar :=
  indexKinds.foldl (init := {}) fun side kind =>
    let view := views.get kind
    let blocks := match view.checkpoint with
      | none => []
      | some reference =>
        match (world.records reference).bind fun payload =>
            historyHead? state world (field payload "chunks") (.checkpoint kind) with
        | some head => head.root.toList.flatMap Directory.flatten
        | none => []
    side.set kind (IndexChunks.ofStartup kind state view.covered blocks)

private def reconstruct (hash : Hash) (limits : Limits) (current generation : Value)
    (root : AnyRecordRef) (cache : ReadCache) (selected : List ObjectKey) :
    Except ReadError SealedRoot := do
  if ¬ limits.Valid then graph
  let world := cacheWorld cache
  let values ← historyValues world (field generation "authority") .authority
  let initial ← retainCache hash cache
  let genesis : State := {
    store := textAt generation "store_id"
    founder := textAt generation "caller_id"
    generation := 0
    counters := {} }
  let (state, data) ← replayGroups world values.length genesis initial values
  if ¬ (state.generation = numberAt generation "number" ∧
      state.counters.operation = numberAt generation "last_operation" ∧
      state.counters.request = numberAt generation "last_request" ∧
      state.counters.answer = numberAt generation "last_answer" ∧
      state.counters.change = numberAt generation "last_change_seq" ∧
      state.counters.catalog = numberAt generation "catalog_revision") then graph
  -- Reviewed State.Valid is a replay theorem (StartupSound.replay_reviewed: the typed replay
  -- from a valid genesis preserves it), so startup checks only the generation grouping.
  if generationGroups (state.authority.map Event.generation) ≠ List.range' 1 state.generation then
    graph
  if ¬ deliveryEventsExact state data.address then graph
  if ¬ (state.authority.flatMap Event.roots).all (logicalMeaning state data.address world) then
    graph
  if ¬ cache.all (recordCrossValid hash state world) then graph
  if ¬ cache.all (structuralCallerMatches world state.founder) then graph
  let authority ← history state world (field generation "authority") .authority
    (state.authority.map (eventValue data.address))
  let requests ← history state world (field generation "requests") .requests
    (state.audits.map fun audit => refValue (data.address (.audit audit.ordinal)))
  let answers ← history state world (field generation "answers") .answers
    (state.answers.map fun answer => refValue (data.address (.answer answer.caller answer.id)))
  let changes ← history state world (field generation "changes") .changes
    (state.revisions.map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let mut views : IndexViews := {}
  for kind in indexKinds do
    let selected ← view limits state data world kind (field (field generation "views")
      (indexName kind))
    views := views.set kind selected
  return { state, data, layout := ⟨authority, requests, answers, changes, views⟩
           reference := root, current := encodeCurrent current, frozenSelected := selected
           live := LiveSet.ofCache cache data root
           gens := GenIndex.ofState state
           rows := RowIndex.ofState state
           chunks := sidecars state world views
           positions := PositionIndex.ofState state
           points := PointSidecars.ofState state
           basisIdx := BasisIndex.ofState state }

/-- Closure success is separate from post-read validity, preserving P04e's global-check event. -/
def afterCurrent (hash : Hash) (limits : Limits) (current : Value)
    (objects : ObjectObservations) : Except ReadError SealedRoot × List ObjectKey × Bool :=
  match objectRefOf (field current "generation") with
  | some (.record root) =>
    let (loaded, reads) := visitList hash objects [] [.record root]
    match loaded with
    | .error error => (.error error, reads, false)
    | .ok cache =>
      match (cacheWorld cache).records root with
      | none => (graph, reads, true)
      | some generation =>
        if numberAt current "number" ≠ numberAt generation "number" then
          (.error (.corrupt .current), reads, true)
        else (reconstruct hash limits current generation root cache reads, reads, true)
  | _ => (graph, [], false)

/-- `afterCurrent` after its closure visit; the model backend resumes that visit per object. -/
def afterVisit (hash : Hash) (limits : Limits) (current : Value) (root : AnyRecordRef)
    (loaded : Except ReadError ReadCache) (reads : List ObjectKey) :
    Except ReadError SealedRoot × List ObjectKey × Bool :=
  match loaded with
  | .error error => (.error error, reads, false)
  | .ok cache =>
    match (cacheWorld cache).records root with
    | none => (graph, reads, true)
    | some generation =>
      if numberAt current "number" ≠ numberAt generation "number" then
        (.error (.corrupt .current), reads, true)
      else (reconstruct hash limits current generation root cache reads, reads, true)

theorem afterCurrent_visit (hash : Hash) (limits : Limits) (current : Value)
    (objects : ObjectObservations) :
    afterCurrent hash limits current objects =
      match objectRefOf (field current "generation") with
      | some (.record root) =>
        let (loaded, reads) := visitList hash objects [] [.record root]
        afterVisit hash limits current root loaded reads
      | _ => (.error (.corrupt .graph), [], false) := by
  unfold afterCurrent afterVisit
  rfl

end Startup

/-- CURRENT bytes → the exact ordered operational closure → independent authority replay.
Acquisition/lock and the adoption barrier belong to the IO owner, never to byte validation. -/
def startup (hash : Hash) (limits : Limits) (current : Bytes) (objects : ObjectObservations) :
    Except ReadError SealedRoot × List ObjectKey :=
  match decodeCurrent current with
  | .error error => (.error error, [])
  | .ok value =>
    let (result, reads, _) := Startup.afterCurrent hash limits value objects
    (result, reads)

/-- Startup with its closure visit frozen at an object not yet acquired (model backend). -/
structure StartupSuspended where
  current : Value
  root : AnyRecordRef
  traversal : TraversalState

inductive StartupStep where
  | need (key : ObjectKey) (suspended : StartupSuspended)
  | done (result : Except ReadError SealedRoot × List ObjectKey)

def startupResume (hash : Hash) (limits : Limits) (acquired : ObjectKey → Option SourceRead)
    (suspended : StartupSuspended) : StartupStep :=
  match traverseUntil hash acquired suspended.traversal.fuel suspended.traversal.cache
      suspended.traversal.tasks suspended.traversal.readsRev with
  | .need key traversal => .need key { suspended with traversal }
  | .done (result, reads) =>
    let (out, reads, _) := Startup.afterVisit hash limits suspended.current suspended.root
      (result.map FastCache.toList) reads
    .done (out, reads)

/-- `startup`, one acquisition demand at a time: each `.need` names `startup`'s next read. -/
def startupBegin (hash : Hash) (limits : Limits) (current : Bytes)
    (acquired : ObjectKey → Option SourceRead) : StartupStep :=
  match decodeCurrent current with
  | .error error => .done (.error error, [])
  | .ok value =>
    match objectRefOf (field value "generation") with
    | some (.record root) => startupResume hash limits acquired
        ⟨value, root, ⟨addressKeyBudget, {}, [.enter (.record root)], []⟩⟩
    | _ => .done (.error (.corrupt .graph), [])

/-- What a suspended startup computes once every remaining read comes from `observed`. -/
def StartupSuspended.target (hash : Hash) (limits : Limits) (observed : ObjectObservations)
    (suspended : StartupSuspended) : Except ReadError SealedRoot × List ObjectKey :=
  let (result, reads) := traverseFast hash observed suspended.traversal.fuel
    suspended.traversal.cache suspended.traversal.tasks suspended.traversal.readsRev
  let (out, reads, _) := Startup.afterVisit hash limits suspended.current suspended.root
    (result.map FastCache.toList) reads
  (out, reads)

def StartupStep.Sound (acquired : ObjectKey → Option SourceRead) (hash : Hash) (limits : Limits)
    (observed : ObjectObservations) (target : Except ReadError SealedRoot × List ObjectKey) :
    StartupStep → Prop
  | .done result => result = target
  | .need key suspended => acquired key = none ∧ suspended.target hash limits observed = target

theorem startupResume_sound (hash : Hash) (limits : Limits)
    (acquired : ObjectKey → Option SourceRead) (observed : ObjectObservations)
    (agree : Agrees acquired observed) (suspended : StartupSuspended) :
    (startupResume hash limits acquired suspended).Sound acquired hash limits observed
      (suspended.target hash limits observed) := by
  have step := traverseUntil_sound hash acquired observed agree suspended.traversal.fuel
    suspended.traversal.cache suspended.traversal.tasks suspended.traversal.readsRev
  unfold startupResume StartupSuspended.target
  revert step
  cases traverseUntil hash acquired suspended.traversal.fuel suspended.traversal.cache
    suspended.traversal.tasks suspended.traversal.readsRev with
  | need key traversal =>
    rintro ⟨missing, same⟩
    simp only [StartupStep.Sound, StartupSuspended.target]
    exact ⟨missing, by rw [same]⟩
  | done result =>
    intro same
    simp only [TraversalStep.Sound] at same
    simp only [StartupStep.Sound]
    rw [← same]

/-- Every demand chain ends at `startup`'s exact result over the acquired observations. -/
theorem startupBegin_sound (hash : Hash) (limits : Limits) (current : Bytes)
    (acquired : ObjectKey → Option SourceRead) (observed : ObjectObservations)
    (agree : Agrees acquired observed) :
    (startupBegin hash limits current acquired).Sound acquired hash limits observed
      (startup hash limits current observed) := by
  unfold startupBegin startup
  cases decodeCurrent current with
  | error => rfl
  | ok value =>
    dsimp only
    rw [Startup.afterCurrent_visit]
    cases hr : objectRefOf (field value "generation") with
    | none => rfl
    | some ref =>
      cases ref with
      | blob => rfl
      | record root =>
        dsimp only
        have sound := startupResume_sound hash limits acquired observed agree
          ⟨value, root, ⟨addressKeyBudget, {}, [.enter (.record root)], []⟩⟩
        rw [visitList_eq_fast]
        exact sound

structure StartupObservations where
  beforeRead : Except ReadError Unit
  current : SourceRead
  objects : ObjectObservations
  adoption : Except ReadError Unit

inductive StartupEvent where
  | beforeRead | currentRead | objectRead (key : ObjectKey) | globalValidation | adoption
  deriving Repr, DecidableEq

def startupCurrent : SourceRead → Except ReadError Value
  | .missing | .wrongNode => .error (.corrupt .current)
  | .io op errno secondary => .error (.io op errno secondary)
  | .bytes bytes => decodeCurrent bytes

/-- Observed pure seam; adoption failure returns no installed/read-success state. -/
def startupObserved (hash : Hash) (limits : Limits) (observed : StartupObservations) :
    Except ReadError SealedRoot × List StartupEvent :=
  match observed.beforeRead with
  | .error error => (.error error, [.beforeRead])
  | .ok () =>
    match startupCurrent observed.current with
    | .error error => (.error error, [.beforeRead, .currentRead])
    | .ok current =>
      let (result, reads, checked) := Startup.afterCurrent hash limits current observed.objects
      let trace := [.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++
        (if checked then [.globalValidation] else [])
      match result with
      | .error error => (.error error, trace)
      | .ok root =>
        let trace := trace ++ [.adoption]
        match observed.adoption with
        | .error error => (.error error, trace)
        | .ok () => (.ok root, trace)

end Fvapi.Store
