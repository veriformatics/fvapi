import Fvapi.Store.DevState
import Fvapi.Store.DevModel
import Fvapi.Store.DevBudget
import Fvapi.Store.DevProtocol
import Fvapi.Store.DevRender
import Fvapi.Store.Queue
import Fvapi.Store.DevReply
import Fvapi.Store.DevFixture
import Fvapi.Store.ModelWriter
import Fvapi.Store.ModelObserve
import Fvapi.Store.A3Overlay
import Fvapi.Store.DevCapture
import Fvapi.Store.ObserveEvents
import Fvapi.Store.ObservePage

namespace Fvapi.Store.DevRuntime

open Fvapi.Json

variable {σ : Type}

private def success (state : StateOf σ) (operation : String) (result : Value) : ResponseOf σ :=
  ⟨state, .value (DevRender.ok operation result) []⟩
private def failure (state : StateOf σ) (operation : String) (error : RuntimeError) :
    ResponseOf σ :=
  ⟨state, .value (DevRender.error operation error) []⟩
private def invalid (state : StateOf σ) (operation : String) : ResponseOf σ :=
  failure state operation (.semantic .invalid)

private def checked (schema : Schema) (value : Value) : Except Trap Bool :=
  if ¬ DevCommand.transportShape schema value then .error .usage
  else if Denotes schema value then .ok true else .ok false

private def noBlobs : Field := required "blobs" (.array 0 0 .object)
private def operationSchema (name : String) (fields : List Field) : Schema :=
  .record (required "op" (literal name) :: fields ++ [noBlobs])

private def counterSchema := operationSchema "counter"
  [required "old" (atom .number), required "amount" (atom .number)]
private def clockSchema := operationSchema "clock"
  [required "clock_ms" (atom .number), required "monotonic_ms" (atom .number)]
private def initSchema := operationSchema "init"
  [required "store_id" (atom .id128), required "founder" (atom .token)]
private def applySchema := operationSchema "apply" [required "command" .object]
private def batchSchema := operationSchema "batch" [required "commands" (.array 1 1024 .object)]

private def stageSchema : Schema := .union [
  .record [required "op" (literal "stage"), required "class" (literal "blob"),
    required "id" (atom .id128), required "blobs" (.array 1 1 .object)],
  .record [required "op" (literal "stage"), required "class" (literal "record"),
    required "id" (atom .id128), required "kind" (enumeration (kinds.map kindName)),
    required "blobs" (.array 1 1 .object)]]

private def replyFits (config : DevConfig.Config) (used : Nat) (header : Value) : Bool :=
  let bytes := headerBytes header
  used + bytes ≤ config.limits.replyBytes && bytes ≤ 16777216

/-- `commandParser` over a row lookup (SW-A3: the serial overlay's; `commandParser hash state` =
`commandParserBy hash (latestRow state) state`). -/
private def commandParserBy (hash : Hash) (latest : String → String → Option Row)
    (state : Fvapi.Store.State) (data : CandidateData) (value : Value) :
    Except Trap (Except DecisionError Command) :=
  match DevCommand.decode state data value hash (latest := latest) with
  | .ok command => .ok (.ok command)
  | .error .usage => .error .usage
  | .error (.decision error) => .ok (.error error)

private def renderOutcome (hash : Hash) (data : CandidateData)
    (outcome : Except DecisionError Settled) : Except Trap Value :=
  match DevRender.outcome hash data outcome with
  | .ok value => .ok value
  | .error _ => .error (.capability "result_rendering")

/-- E-A25b acknowledged epoch boundary: the still-live observation transfer of this closed,
idle machine, fully delivered, naming the current epoch + run sequence. -/
private def epochAcknowledged (state : StateOf σ) (ack : String × Nat × Nat) : Bool :=
  match state.transfer, state.model with
  | some transfer, some machine =>
    let (id, epoch, sequence) := ack
    transfer.kind == "observation" && transfer.id == id && state.pending.isNone &&
      state.queue.waiting.isEmpty &&
      DevTransfer.delivered transfer &&
      numberAt transfer.start "epoch" == epoch && machine.epoch == epoch &&
      numberAt transfer.start "sequence" == sequence && machine.sequence == sequence
  | _, _ => false

private def configure (backend : Backend) (state : StateOf σ) (header : Value) :
    Except Trap (ResponseOf σ) := do
  if state.opened then return invalid state "configure"
  let config ← match DevConfig.decode header with
    | .error .usage => throw .usage
    | .error (.decision error) =>
      return failure state "configure" (RuntimeError.ofDecision error)
    | .ok config => pure config
  -- E-A25b: the first configure fixes the capture mode (absent = inline); epoch-paged is
  -- model-only; a later explicit change is invalid.
  let previous := state.config.bind (·.captureMode)
  let paged := config.captureMode.getD (previous.getD false)
  let modelBackend := match backend with | .model => true | _ => false
  if (previous.isSome && config.captureMode.isSome && previous != config.captureMode) ||
      -- E-A67c: one epoch on real files, nothing there acknowledges a capture.
      ((paged || config.captureAck.isSome) && !modelBackend) then
    return invalid state "configure"
  let acknowledged ← match config.captureAck with
    | none => pure false
    | some ack =>
      if ¬ epochAcknowledged state ack then return invalid state "configure"
      if state.model.any (maxNumber ≤ ·.epoch) then throw (.capability "capture_epoch_overflow")
      pure true
  let model := state.model.map fun machine =>
    let machine := if acknowledged then ModelIO.acknowledgeEpoch machine else machine
    { machine with
      temporaries := config.temporaries
      ids := config.ids
      cursors := config.cursors
      instances := config.instances
      eventLimit := config.observationEvents
      byteLimit := config.observationBytes
      windowLimit := config.observationWindows }
  let config := { config with captureMode := some paged, captureAck := none }
  let state := { state with
    config := some config
    model
    transfer := if acknowledged then none else state.transfer }
  return success state "configure" (.object [])

private def clock (state : StateOf σ) (config : DevConfig.Config) (header : Value) :
    Except Trap (ResponseOf σ) := do
  if ¬ (← checked clockSchema header) then return invalid state "clock"
  let now := numberAt header "monotonic_ms"
  if now < config.monotonic then return invalid state "clock"
  let reads := state.reads.expire now
  let config := { config with clock := numberAt header "clock_ms", monotonic := now }
  return success { state with config := some config, reads } "clock" (.object [
    ("clock_ms", .int config.clock), ("monotonic_ms", .int now),
    ("expired_cursors", .int (state.reads.cursors.length - reads.cursors.length))])

variable [ModelIO.World σ] [ModelOps.Host σ]

private def initStore (backend : Backend) (state : StateOf σ) (config : DevConfig.Config)
    (header : Value) : Except Trap (ResponseOf σ) := do
  if ¬ (← checked initSchema header) then return invalid state "init"
  if state.root.isSome ∨ state.model.any ModelOps.Host.occupied then
    return failure state "init" .exists
  let (allocation, remaining) := match backend with
    | .pure => allocate [] 8 config.instances
    | _ => (.ok "", config.instances)
  let config := { config with instances := remaining }
  let state := { state with config := some config }
  let instanceId ← match allocation with
    | .error error => return failure state "init" (.semantic (allocationError error))
    | .ok instanceId => pure instanceId
  let founder := textAt header "founder"
  let root ← match sealGenesisLive founder (ModelIO.World.hash σ) (textAt header "store_id")
      config.clock with
    | .error error => return failure state "init" (.object error)
    | .ok root => pure root
  let opened := { state with
    root := some root
    staged := root.data
    founder := founder
    instanceId := instanceId
    opened := true
    poisoned := false }
  let response := success opened "init" (DevRender.summary root.state)
  match backend with
  | .pure => return response
  | .model | .native _ =>
    let machine := state.model.getD (ModelOps.Host.fresh config)
    ModelOps.drive state response (ModelWriter.initialization machine config.filesystem root) header

private def openStore (state : StateOf σ) (config : DevConfig.Config) (header : Value) :
    Except Trap (ResponseOf σ) := do
  let operation := textAt header "op"
  if state.opened then return failure state operation .storeLocked
  let machine := state.model.getD (ModelOps.Host.fresh config)
  let target := success { state with reads := {}, queue := {} } operation (.object [])
  ModelOps.drive state target (ModelWriter.opening machine config.limits) header

private def stage (state : StateOf σ) (header : Value) (attachments : List DevProtocol.Attachment) :
    Except Trap (ResponseOf σ) := do
  if ¬ (← checked stageSchema header) then return invalid state "stage"
  let [attachment] := attachments | throw .usage
  if attachment.id ≠ textAt header "id" then throw .usage
  let bytes := attachment.data
  if textAt header "class" = "blob" then
    match state.staged.putBlob (ModelIO.World.hash σ) bytes with
    | .error error => return failure state "stage" (.object error)
    | .ok (data, reference) =>
      let result := Value.object [("reference", blobValue reference)]
      return success { state with staged := data } "stage" result
  else
    let some kind := kindOfName (textAt header "kind") | throw .usage
    match decodeRecord kind bytes with
    | .error error => return failure state "stage" (.object error)
    | .ok payload =>
      match state.staged.putRecord (ModelIO.World.hash σ) kind payload with
      | .error error => return failure state "stage" (.object error)
      | .ok (data, reference) =>
        let result := Value.object [("reference", refValue reference)]
        return success { state with staged := data } "stage" result

/-- Explicit commands past the active bound: their envelope E over the current state (E-A40; first,
as its closure walk stops inside the bound), then their input charge F (E-A54). -/
private def overBudget (hash : Hash) (config : DevConfig.Config) (root : SealedRoot)
    (staged : CandidateData) (header : Value) (commands : List Value) : Bool :=
  let view := ActiveWork.auditView hash staged commands
  !ActiveWork.admits config.limits root staged.objectCount view commands ||
    DevBudget.chargedExceeds hash config.limits.batchRetainedBytes root.live.contains view
      ⟨header, []⟩ commands

/-- The pure `apply` over a construction checker read at the decision's tentative overlay (SW-A3:
the driver passes `constructionValidA1` (SW-A1); `G4Driver.apply_idx` = the same wrapper over
`constructionValidIdx` on every reached state). -/
private def applyWith (checker : A3Overlay → ConstructionChecker) (state : StateOf σ)
    (config : DevConfig.Config) (root : SealedRoot) (header : Value) :
    Except Trap (ResponseOf σ) := do
  if ¬ (← checked applySchema header) then return invalid state "apply"
  let input := field header "command"
  if overBudget (ModelIO.World.hash σ) config root state.staged header [input] then
    return failure state "apply" (.busy "batch_retained_bytes")
  let overlay := A3Overlay.ofRoot root
  let (outcome, data, remaining) ←
      match ← commandParserBy (ModelIO.World.hash σ) (latestRowA3 overlay) root.state state.staged
          input with
    | .error error => pure (.error error, state.staged, config.ids)
    | .ok command =>
      let (decision, data) := decidePreparedFastBy a3Source checker config.policy
        (ModelIO.World.hash σ) root.state overlay command ⟨config.clock, config.ids⟩ state.staged
        (prepareRecordsA7 root.gens root.state state.founder (ModelIO.World.hash σ) overlay
          root.state)
      pure (decision.outcome, data, decision.remaining)
  if DevBudget.chargedExceeds (ModelIO.World.hash σ) config.limits.batchRetainedBytes
      root.live.contains data.observe ⟨header, []⟩ [input] then
    return failure state "apply" (.busy "batch_retained_bytes")
  let rendered ← renderOutcome (ModelIO.World.hash σ) data (outcome.map Effect.settle)
  let proposed := match outcome with | .ok effect => effect.state | .error _ => root.state
  let effects := proposed.authority.drop root.state.authority.length
  -- E-A62: the summary the proposal would install; its effect names the next generation.
  let snapshot := { proposed with
    generation := (effects.head?.map Event.generation).getD root.state.generation }
  let response := success { state with config := some { config with ids := remaining } }
    "apply" (.object [("outcome", rendered), ("snapshot", DevRender.summary snapshot),
      ("effects", .arr (effects.map (eventValue data.address)))])
  if replyFits config state.queue.replyBytes response.header then return response
  return failure state "apply" (.busy "driver_reply")

private def apply (state : StateOf σ) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) : Except Trap (ResponseOf σ) :=
  applyWith (constructionValidA1 root.gens root.state) state config root header

private def stoppedOutcomes (outcomes : List (Except DecisionError Settled)) : List Value :=
  outcomes.map fun outcome => .object [("error", match outcome with
    | .error error => DevRender.runtimeError (RuntimeError.ofDecision error)
    | .ok _ => DevRender.runtimeError (.stopped .knownNotCommitted))]

/-- The commands decided in order, sealed + answered as one V04 result; `none` = their charge over
the writer's own data exceeds the active bound (a defensive test: admission covered it). -/
private def runBatch (state : StateOf σ) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) (commands : List Value) : Except Trap (Option (ResponseOf σ)) := do
  let prepared ← decideBatchPreparedBy a3Source
    (constructionValidA1 root.gens root.state) config.policy (ModelIO.World.hash σ) root.state
    (A3Overlay.ofRoot root) config.clock config.ids state.staged commands
    (fun pre overlay => commandParserBy (ModelIO.World.hash σ) (latestRowA3 overlay) pre)
    (fun pre overlay =>
      prepareRecordsA7 root.gens root.state state.founder (ModelIO.World.hash σ) overlay pre)
  if DevBudget.chargedExceeds (ModelIO.World.hash σ) config.limits.batchRetainedBytes
      root.live.contains prepared.data.observe ⟨header, []⟩ commands then return none
  let outcomes ← prepared.outcomes.mapM (renderOutcome (ModelIO.World.hash σ) prepared.data)
  let rootResult :=
    if prepared.state.counters.operation = root.state.counters.operation then .ok root
    else sealBatchRenewed state.founder (ModelIO.World.hash σ) config.limits root prepared.state
      prepared.data config.clock
  match rootResult with
  | .error _ =>
    let failed := { state with
      poisoned := true
      config := some { config with ids := prepared.remaining } }
    return some (success failed "batch" (.object [
      ("results", .arr (stoppedOutcomes prepared.outcomes)),
      ("snapshot", DevRender.summary root.state), ("effects", .arr [])]))
  | .ok installed =>
    let effects := (prepared.state.authority.drop root.state.authority.length).map
      (eventValue prepared.data.address)
    let staged := if prepared.state.counters.operation = root.state.counters.operation then
      prepared.data else installed.data
    let settled := { state with
      root := some installed
      staged := staged
      config := some { config with ids := prepared.remaining } }
    return some (success settled "batch" (.object [
      ("results", .arr outcomes), ("snapshot", DevRender.summary installed.state),
      ("effects", .arr effects)]))

private def batch (state : StateOf σ) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) : Except Trap (ResponseOf σ) := do
  if ¬ (← checked batchSchema header) then return invalid state "batch"
  let commands := arrayAt header "commands"
  if config.limits.batchCommands < commands.length then
    return failure state "batch" (.busy "batch_commands")
  if overBudget (ModelIO.World.hash σ) config root state.staged header commands then
    return failure state "batch" (.busy "batch_retained_bytes")
  let some response ← runBatch state config root header commands |
    return failure state "batch" (.busy "batch_retained_bytes")
  if ¬ replyFits config state.queue.replyBytes response.header then
    return failure state "batch" (.busy "driver_reply")
  return response

private def evaluatedBatch (state : StateOf σ) (config : DevConfig.Config) (root : SealedRoot)
    (prepared : DemandBatch) (operation : String) (tickets : List String) :
    Except Trap Evaluated := do
  let outcomes ← prepared.outcomes.mapM (renderOutcome (ModelIO.World.hash σ) prepared.data)
  let rootResult :=
    if prepared.state.counters.operation = root.state.counters.operation then .ok root
    else sealBatchRenewed state.founder (ModelIO.World.hash σ) config.limits root prepared.state
      prepared.data config.clock
  let response ← match rootResult with
    | .error _ =>
      pure (success { state with poisoned := true } "batch" (.object [
        ("results", .arr (stoppedOutcomes prepared.outcomes)),
        ("snapshot", DevRender.summary root.state), ("effects", .arr [])]))
    | .ok installed =>
      let effects := (prepared.state.authority.drop root.state.authority.length).map
        (eventValue prepared.data.address)
      let staged := if prepared.state.counters.operation = root.state.counters.operation then
        prepared.data else installed.data
      pure (success { state with root := some installed, staged } "batch" (.object [
        ("results", .arr outcomes), ("snapshot", DevRender.summary installed.state),
        ("effects", .arr effects)]))
  let body := field response.header "result"
  let outcomes := arrayAt body "results"
  let some installed := response.state.root | throw (.capability "model_batch_root")
  let response ← if operation = "drain" then do
      let selected := state.queue.waiting.take tickets.length
      let queue ← match settleTickets state.queue selected outcomes
          (DevReply.terminalCharge installed.state) with
        | .error _ => throw (.capability "terminal_reply_reservation")
        | .ok queue => pure queue
      let settled := (tickets.zip outcomes).map fun (ticket, outcome) => Value.object [
        ("ticket", .str ticket), ("result", outcome)]
      pure (success { response.state with queue } "drain" (.object [
        ("settled", .arr settled), ("snapshot", DevRender.summary installed.state)]))
    else pure response
  let successful := (tickets.zip outcomes).filterMap fun (ticket, outcome) =>
    if present outcome "result" then some ticket else none
  let unkeyed := if tickets.isEmpty then (outcomes.zipIdx).filterMap fun (outcome, index) =>
      if present outcome "result" then some index else none
    else []
  let publication := if response.state.poisoned then none
    else some (DeferredPublication.mk config.filesystem root successful unkeyed)
  return ⟨saveState response.state, response.header, publication⟩

private def batchEvaluation (state : StateOf σ) (config : DevConfig.Config) (root : SealedRoot)
    (commands : List Value) (operation : String) (tickets : List String) :
    EntropyDemand (Except Trap Evaluated) :=
  (decideBatchPreparedDemandBy a3Source
    (constructionValidA1 root.gens root.state) config.policy (ModelIO.World.hash σ) root.state
    (A3Overlay.ofRoot root) ⟨config.clock, config.ids⟩ state.staged commands
    (fun pre overlay => commandParserBy (ModelIO.World.hash σ) (latestRowA3 overlay) pre)
    (fun pre overlay =>
      prepareRecordsA7 root.gens root.state state.founder (ModelIO.World.hash σ) overlay pre)).map
    fun result => do
      let prepared ← result
      evaluatedBatch state config root prepared operation tickets

private def modelBatch (state : StateOf σ) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) : Except Trap (ResponseOf σ) := do
  if ¬ (← checked batchSchema header) then return invalid state "batch"
  let commands := arrayAt header "commands"
  if config.limits.batchCommands < commands.length then
    return failure state "batch" (.busy "batch_commands")
  if overBudget (ModelIO.World.hash σ) config root state.staged header commands then
    return failure state "batch" (.busy "batch_retained_bytes")
  let program := batchEvaluation state config root commands "batch" []
  match ← ModelOps.Host.predict state program header "batch" [] with
  | .noNormalHeader =>
    ModelOps.driveEvaluation state program .ids header "batch" (noNormalHeader := true)
  | .normal predicted =>
    if config.limits.replyBytes < state.queue.replyBytes + predicted ∨ 16777216 < predicted then
      return failure state "batch" (.busy "driver_reply")
    ModelOps.driveEvaluation state program .ids header "batch"

private def modelDrainPrefix : Nat → StateOf σ → DevConfig.Config → SealedRoot → Value →
    List PendingTicket → Except Trap (ResponseOf σ)
  | 0, _, _, _, _, _ => .error (.capability "accepted_reply_reservation")
  | fuel + 1, state, config, root, request, selected => do
    if selected.isEmpty then throw (.capability "accepted_reply_reservation")
    let tickets := selected.map PendingTicket.id
    let program := batchEvaluation state config root (selected.map PendingTicket.command)
      "drain" tickets
    let reservation := (selected.map PendingTicket.reply).sum
    match ← ModelOps.Host.predict state program request "drain" tickets with
    -- Accepted tickets keep their prefix + ceilings: no dropLast for a run without a header.
    | .noNormalHeader =>
      ModelOps.driveEvaluation state program .ids request "drain" tickets (noNormalHeader := true)
    | .normal predicted =>
      if config.limits.replyBytes < state.queue.replyBytes - reservation + predicted ∨
          16777216 < predicted then
        modelDrainPrefix fuel state config root request selected.dropLast
      else ModelOps.driveEvaluation state program .ids request "drain" tickets

private def ticketSchema (operation : String) : Schema :=
  operationSchema operation [required "ticket" (atom .id128)]

private def enqueueSchema : Schema := operationSchema "enqueue" [
  required "ticket" (atom .id128), required "command" .object,
  optional "cancelled" (atom .boolean)]

/-- The next ticket's certified active work (E-A40; first, as its closure walk stops inside the
active bound) + input charge A (E-A54), both over the staged data + the audits the commands ahead
name; `none` = no fitting envelope: `enqueueTicket` refuses it as a charge over the bound. -/
private def certified (hash : Hash) (config : DevConfig.Config) (root : SealedRoot)
    (staged : CandidateData) (queue : QueueState) (header : Value) :
    Option (ActiveWork.Load × Nat) := do
  let command := field header "command"
  let resident := DevBudget.admissionResidentBy (!queue.waiting.isEmpty) root.live.contains
  let view := ActiveWork.auditView hash staged
    (queue.waiting.map PendingTicket.command ++ [command])
  let load ← ActiveWork.certify config.limits root staged.objectCount resident view queue.load
    queue.waiting.length command
  let charged ← DevBudget.admissionBytesCut hash config.limits.batchRetainedBytes resident view
    ⟨header, []⟩ command
  return (load, charged)

private def enqueue (state : StateOf σ) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) : Except Trap (ResponseOf σ) := do
  if ¬ (← checked enqueueSchema header) then return invalid state "enqueue"
  let id := textAt header "ticket"
  if state.queue.contains id then throw .usage
  if member header "cancelled" = some (.bool true) then
    return success state "enqueue" (.object [("state", .str "cancelled_before_accept")])
  let (load, retained) := (certified (ModelIO.World.hash σ) config root state.staged state.queue
    header).getD ({}, config.limits.batchRetainedBytes + 1)
  let command := field header "command"
  let reply := DevReply.reservation command
  if 16777216 < reply then return failure state "enqueue" (.busy "driver_reply")
  match enqueueTicket config.limits state.queue { id, command, retained, reply, load } with
  | .error error => return failure state "enqueue" error
  | .ok queue => return ⟨{ state with queue }, .value (.object [
      ("op", .str "enqueue"), ("decision", .str "pending"), ("ticket", .str id)]) []⟩

private def ticketOperation (state : StateOf σ) (operation : String) (header : Value) :
    Except Trap (ResponseOf σ) := do
  if ¬ (← checked (ticketSchema operation) header) then return invalid state operation
  let id := textAt header "ticket"
  match operation with
  | "cancel" =>
    match cancelTicket state.queue id with
    | .error error => return failure state operation error
    | .ok (queue, status) =>
      return success { state with queue } operation (.object [("state", .str status)])
  | "release-completion" =>
    match releaseCompletion state.queue id with
    | .error error => return failure state operation error
    | .ok queue => return success { state with queue } operation (.object [])
  | _ =>
    if let some terminal := state.queue.completed.find? (fun ticket => ticket.id == id) then
      return success state operation (.object [("ticket", .str id), ("result", terminal.result)])
    if state.queue.waiting.any (fun ticket => ticket.id == id) then
      return ⟨state, .value (.object [("op", .str operation), ("decision", .str "pending"),
        ("ticket", .str id)]) []⟩
    return invalid state operation

/-- A drain's reply: the selected tickets leave the queue with the answers `response` lists. -/
private def settleDrain (state : StateOf σ) (selected : List PendingTicket)
    (response : ResponseOf σ) : Except Trap (ResponseOf σ) := do
  let outcomes := arrayAt (field response.header "result") "results"
  let some installed := response.state.root | throw (.capability "drain_root")
  let queue ← match settleTickets state.queue selected outcomes
      (DevReply.terminalCharge installed.state) with
    | .ok queue => pure queue
    | .error _ => throw (.capability "terminal_reply_reservation")
  let settled := (selected.zip outcomes).map fun (ticket, result) =>
    Value.object [("ticket", .str ticket.id), ("result", result)]
  let acknowledged := (selected.zip outcomes).filterMap fun (ticket, result) =>
    if present result "result" then some (Acknowledgment.mk ticket.id installed.state.generation)
    else none
  let next := { response.state with
    queue := queue
    acknowledged := response.state.acknowledged ++ acknowledged }
  return success next "drain" (.object [
    ("settled", .arr settled), ("snapshot", DevRender.summary installed.state)])

/-- E-A60 on the pure backend: like `modelDrainPrefix`, a prefix whose reply misses the reply arena
or one frame gives up its last ticket (one ticket fits its own ceiling, E-A20). -/
private def pureDrainPrefix : Nat → StateOf σ → DevConfig.Config → SealedRoot →
    List PendingTicket → Except Trap (ResponseOf σ)
  | 0, _, _, _, _ => .error (.capability "accepted_reply_reservation")
  | fuel + 1, state, config, root, selected => do
    if selected.isEmpty then throw (.capability "accepted_reply_reservation")
    let commands := selected.map PendingTicket.command
    let input := Value.object [("op", .str "batch"), ("commands", .arr commands),
      ("blobs", .arr [])]
    let some response ← runBatch state config root input commands |
      throw (.capability "accepted_batch_reservation")
    let response ← settleDrain state selected response
    let reservation := (selected.map PendingTicket.reply).sum
    if replyFits config (state.queue.replyBytes - reservation) response.header then
      return response
    pureDrainPrefix fuel state config root selected.dropLast

private def drain (state : StateOf σ) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) (persistent : Bool := false) (request : Option Value := none) :
    Except Trap (ResponseOf σ) := do
  if ¬ (← checked (operationSchema "drain" []) header) then return invalid state "drain"
  let accepted := drainPrefix config.limits state.queue
  if accepted.isEmpty then
    return success state "drain" (.object [("settled", .arr []),
      ("snapshot", DevRender.summary root.state)])
  if state.poisoned then
    return ← settleDrain state accepted (success state "batch" (.object [
      ("results", .arr (accepted.map fun _ =>
        .object [("error", DevRender.runtimeError .unavailable)]))]))
  let selected := drainSelection config.limits root state.staged.objectCount state.queue
  if persistent then
    let selected := ModelOps.Host.fitting state config selected
    modelDrainPrefix (selected.length + 1) state config root (request.getD header) selected
  else pureDrainPrefix (selected.length + 1) state config root selected

/-- Settles the queue batch by batch. A batch that pauses ends it: its reply answers the close. -/
private def closeQueue : Nat → StateOf σ → Except Trap (StateOf σ × Option ObserveReply.Reply)
  | 0, state => if state.queue.waiting.isEmpty then .ok (state, none)
      else .error (.capability "close_queue_progress")
  | remaining + 1, state => do
    if state.queue.waiting.isEmpty then return (state, none)
    let some config := state.config | throw (.capability "close_configuration")
    let some root := state.root | throw (.capability "close_root")
    let closing := Value.object [("op", .str "close"), ("blobs", .arr [])]
    -- `closeStore` enters opened; a later pass re-checks it here, so the driver invariant
    -- (G4) needs no "a drain keeps the store opened" lemma.
    if ¬ state.opened then throw (.capability "close_queue_closed")
    let response ← drain state config root (.object [("op", .str "drain"), ("blobs", .arr [])])
      state.model.isSome (some closing)
    if response.state.pending.isSome then return (response.state, some response.reply)
    closeQueue remaining response.state

private def closeStore (state : StateOf σ) (header : Value) : Except Trap (ResponseOf σ) := do
  if ¬ (← checked (operationSchema "close" []) header) then return invalid state "close"
  if ¬ state.opened then return failure state "close" .closed
  let (settled, paused) ← closeQueue (state.queue.waiting.length + 1) state
  if let some reply := paused then return ⟨settled, reply⟩
  -- E-A73: pins, cursors + terminal diagnostics go with the instance, however its teardown ends.
  let settled := { settled with reads := {}, queue := {} }
  let target := success { settled with opened := false, queue := {}, pending := none } "close"
    (.object [])
  match settled.model with
  | none => return target
  | some machine => ModelOps.drive settled target (ModelWriter.closing machine) header

private def pinSchema (operation : String) : Schema :=
  operationSchema operation [required "pin" (atom .id128)]

private def collectionFields : List Field := [required "collection" (enumeration collectionNames),
  required "caller" (atom .token), required "filter" .object]

private def firstReadSchema (operation : String) : Schema :=
  operationSchema operation ([required "pin" (atom .id128)] ++ collectionFields ++
    [optional "owner_collection" blobSchema] ++ if operation = "page" then
      [required "limit" (atom .positive), required "byte_budget" (atom .positive),
        optional "position" (atom .number)] else [])

private def continuationSchema : Schema := operationSchema "page"
  ([required "cursor" (atom .id128)] ++ collectionFields ++ [required "limit" (atom .positive),
    required "byte_budget" (atom .positive), optional "pin" (atom .id128)])

/-- A page as a program over the read state, or what refuses it before its first draw. -/
private def pageProgram (state : StateOf σ) (config : DevConfig.Config) (header : Value)
    (continuing : Bool) (limit budget : Nat) :
    Except RuntimeError (EntropyDemand (Except RuntimeError (ReadState × Value))) := do
  let hash := ModelIO.World.hash σ
  let caller := textAt header "caller"
  let collection := textAt header "collection"
  let filter := field header "filter"
  if continuing then
    return continuePage hash config.limits state.reads state.instanceId (textAt header "cursor")
      caller collection filter ((member header "pin").bind Value.asStr?) limit budget
      config.monotonic
  let pin ← readPin state.reads (textAt header "pin")
  if present header "position" ∧
      ((purposeOfCollection collection).isSome ∨ collection = "changes") then
    throw (.semantic .invalid)
  let owner ← match member header "owner_collection" with
    | none => pure none
    | some reference => match objectRefOf reference with
      | some (.blob reference) => pure (some reference)
      | _ => throw (.semantic .invalid)
  if owner.isSome ∧ collection ∉ ["other_matches", "key_matches"] then
    throw (.semantic .invalid)
  return firstPage hash config.limits state.reads pin state.staged caller collection filter owner
    (numberAt header "position") limit budget config.monotonic

/-- The pure backend answers a page over its tape; the model stops before each draw. -/
private def pageOperation (state : StateOf σ) (config : DevConfig.Config) (operation : String)
    (header : Value) (continuing : Bool) (limit budget : Nat) : Except Trap (ResponseOf σ) :=
  match pageProgram state config header continuing limit budget with
  | .error error => return failure state operation error
  | .ok program =>
    if state.model.isSome then
      let program := program.map fun result => Except.ok <| match result with
        | .error error => ⟨saveState state, DevRender.error operation error, none⟩
        | .ok (reads, value) => ⟨saveState { state with reads }, DevRender.ok operation value, none⟩
      ModelOps.driveEvaluation state program .cursors header operation
    else
      let (result, cursors) := program.run config.cursors
      let state := { state with config := some { config with cursors } }
      match result with
      | .error error => return failure state operation error
      | .ok (reads, value) => return success { state with reads } operation value

private def readOperation (state : StateOf σ) (config : DevConfig.Config) (root : SealedRoot)
    (operation : String) (header : Value) : Except Trap (ResponseOf σ) := do
  if operation = "pin" then
    if ¬ (← checked (pinSchema operation) header) then return invalid state operation
    match bindPin config.limits state.reads state.instanceId (textAt header "pin") root with
    | .error error => return failure state operation error
    | .ok reads => return success { state with reads } operation (.object [
        ("pin", field header "pin"), ("instance_id", .str state.instanceId),
        ("snapshot", DevRender.summary root.state)])
  if operation = "release" then
    if ¬ (← checked (pinSchema operation) header) then return invalid state operation
    match releasePin state.reads (textAt header "pin") with
    | .error error => return failure state operation error
    | .ok reads => return success { state with reads } operation (.object [])
  if operation = "read-object" then
    let schema := operationSchema operation [required "pin" (atom .id128),
      required "reference" .object]
    if ¬ (← checked schema header) then return invalid state operation
    let result := do
      let pin ← readPin state.reads (textAt header "pin")
      let referenceSchema := Schema.union (blobSchema :: kinds.map refSchema)
      if ¬ Denotes referenceSchema (field header "reference") then
        throw (RuntimeError.object (.corrupt .reference))
      let some reference := objectRefOf (field header "reference") |
        throw (RuntimeError.object (.corrupt .reference))
      let bytes ← readSelectedObject (ModelIO.World.hash σ) pin reference
      pure bytes
    match result with
    | .error error => return failure state operation error
    | .ok bytes =>
      let id := String.ofList (List.replicate 31 '0') ++ "1"
      return ⟨state, .value (DevRender.ok operation (.object [
        ("reference", field header "reference"), ("data", .str id)])) [⟨id, bytes⟩]⟩
  let continuing := operation = "page" && present header "cursor"
  let schema := if continuing then continuationSchema else firstReadSchema operation
  if ¬ (← checked schema header) then return invalid state operation
  let limit := if operation = "read" then 100 else numberAt header "limit"
  let budget := if operation = "read" then 1048576 else numberAt header "byte_budget"
  pageOperation state config operation header continuing limit budget

private def observeSchema : Schema := operationSchema "observe" [optional "paged" (atom .boolean)]

/-- Inline V15 (`inline` answers it) unless paging is requested, the run is epoch-paged or the
complete reply does not fit; then an E-A25b observation transfer (at a pause: of that frozen
machine + its stop id). -/
private def observeWith (inline : ModelIO.Machine → Except String (Option ObserveReply.Reply))
    (backend : Backend) (state : State) (config : DevConfig.Config)
    (header : Value) : Except Trap Response := do
  if ¬ (← checked observeSchema header) then return invalid state "observe"
  let paged := member header "paged" = some (.bool true)
  match backend with
  | .native _ => throw (.capability "native_observation")
  | .pure =>
    if ¬ paged then return success state "observe" (.object [("sequence", .int 0),
      ("counts", .arr []), ("events", .arr []), ("attachments", .arr [])])
    let (state, start) ← startObservation state header none state.acknowledged []
      config.observationBytes none (DevRender.ok "observe")
    return success state "observe" start
  | .model =>
    let machine := state.model.getD (ModelIO.fresh config.observationEvents
      config.observationBytes config.observationWindows config.temporaries)
    let answer ← if paged ∨ config.captureMode = some true then pure none else
      match inline machine with
      | .error error => throw (.capability error)
      | .ok result => pure result
    if let some reply := answer then return ⟨state, reply⟩
    -- E-A25b: the captured machine is the run's, so its epoch can be acknowledged.
    let state := { state with model := some machine }
    let (state, start) ← startObservation state header (some machine) machine.acknowledged
      ((state.pending.map (·.accepted)).getD []) machine.byteLimit (machine.stopped.map (·.1))
      (DevRender.ok "observe")
    return success state "observe" start

/-- The shipped inline arm: decided on counts, written from the frozen machine. -/
private def observeInline (machine : ModelIO.Machine) :
    Except String (Option ObserveReply.Reply) :=
  .ok ((ObserveReply.observe machine).map .inline)

/-- The shipped observe: N26-H's held check in its route order (after the schema check, on the
model arm), then SW-N26a's seam `observeWith observeInline`
(`FvapiProof.Store.N26Sites.observe_eq`: = the frozen encoder's, an oversized complete header turned
to the paged alternative). -/
private def observe (backend : Backend) (state : State) (config : DevConfig.Config)
    (header : Value) : Except Trap Response := do
  if (← checked observeSchema header) then
    if let .model := backend then
      let machine := state.model.getD (ModelIO.fresh config.observationEvents
        config.observationBytes config.observationWindows config.temporaries)
      let paged : Bool := Decidable.decide (member header "paged" = some (.bool true)) ||
        Decidable.decide (config.captureMode = some true)
      if heldRefuses state machine paged then throw (.capability "observation_limit")
  observeWith observeInline backend state config header

/-- V15 of a run on real files (E-A67c). -/
def observeEvents (state : StateOf σ) (config : DevConfig.Config) (header : Value) :
    Except Trap (ResponseOf σ) := do
  if ¬ (← checked observeSchema header) then return invalid state "observe"
  let machine := state.model.getD (ModelOps.Host.fresh config)
  let paged := member header "paged" = some (.bool true)
  let held := machine.events.size ≤ machine.eventLimit ∧ machine.eventBytes ≤ machine.byteLimit
  let spent := 2 ^ 128 ≤ state.transferNext
  if ¬ held ∧ ¬ (paged ∧ spent) then throw (.capability "observation_limit")
  if ¬ paged then
    if let some value := ObserveEvents.inline machine (DevRender.ok "observe") then
      return success state "observe" value
  if spent then throw (.capability "diagnostic_id_overflow")
  let some transfer := ObserveEvents.start machine (DevTransfer.hex32 state.transferNext) header
      (DevRender.ok "observe") (DevRender.ok "diagnostic-page") |
    throw (.capability "observation_limit")
  return success { state with
    transfer := some transfer
    transferNext := state.transferNext + 1 } "observe" transfer.start

private def includesUnselected (header : Value) : Bool :=
  Decidable.decide (member header "include_unselected" = some (.bool true))

private def exportSchema : Schema := operationSchema "export"
  [optional "include_unselected" (atom .boolean), optional "paged" (atom .boolean)]

/-- `header` = an export that covers `path`: asked by a host that finds there what no fixture can
hold (E-A67b). -/
def exportCovers (state : StateOf σ) (header : Value) (path : String) : Bool :=
  Decidable.decide (Denotes exportSchema header) && (includesUnselected header ||
    state.root.any fun root => (DevFixture.rootNodes root state.staged false).any (·.path == path))

/-- The nodes that an export covers, in the order of its reads; `image` = the nodes under the root,
in the depth-first order of an export's reads (E-A72), for `own` = the ones whose bytes the driver
holds. -/
private def exportScope (image : ModelIO.MachineOf σ → List FixtureNode → List FixtureNode)
    (own : List FixtureNode) (machine : ModelIO.MachineOf σ) (header : Value) :
    List FixtureNode :=
  let actual := image machine own
  if includesUnselected header then actual else DevFixture.selectedNodes actual own

/-- An export's answer once its acquisition has ended: the scope, each file read for it with the
bytes that read gave. A stopped or failed acquisition answers for itself. -/
private def exportAnswer (response : ResponseOf σ) (root : SealedRoot) (nodes : List FixtureNode)
    (header : Value) (wrap : Value → Value := id) : Except Trap (ResponseOf σ) := do
  if response.state.pending.isSome || present response.header "error" then return response
  let some machine := response.state.model | throw (.capability "model_export_machine")
  let nodes := nodes.map fun node => match machine.exported.find? (·.1 == node.path) with
    | some (_, bytes) => { node with bytes }
    | none => node
  ModelOps.exportResponse response.state header nodes machine.acknowledged
    (DevRender.summary root.state) none wrap

/-- The end of an export that had stopped: nothing ran beside it, so its scope is the one it started
with; `wrap` = the frame around its reply. -/
def finishExport (image : ModelIO.MachineOf σ → List FixtureNode → List FixtureNode)
    (wrap : Value → Value) (response : ResponseOf σ) (header : Value) :
    Except Trap (ResponseOf σ) := do
  let (some root, some machine) := (response.state.root, response.state.model) |
    throw (.capability "model_export_machine")
  let own := DevFixture.rootNodes root response.state.staged false
  exportAnswer response root (exportScope image own machine header) header wrap

def exportFixture (image : ModelIO.MachineOf σ → List FixtureNode → List FixtureNode)
    (state : StateOf σ) (root : SealedRoot) (header : Value) : Except Trap (ResponseOf σ) := do
  if ¬ (← checked exportSchema header) then return invalid state "export"
  let some machine := state.model |
    return ← ModelOps.exportResponse state header
      (DevFixture.rootNodes root state.staged (includesUnselected header)) state.acknowledged
      (DevRender.summary root.state) none
  let own := DevFixture.rootNodes root state.staged false
  let nodes := exportScope image own machine header
  -- E-A24b: bytes this run has not observed — outside the validated selected cache (CURRENT +
  -- selected objects) and a LOCK it did not create — are acquired by modeled reads at export
  -- start (imported LOCK, unselected orphans/temps).
  let cached : Std.HashSet String := Std.HashSet.ofList (own.filterMap fun node =>
    if node.kind == .regular && (node.path != "LOCK" || machine.lockCreated) then
      some node.path else none)
  let reads := nodes.filterMap fun node =>
    if node.kind == .regular && !cached.contains node.path then some node.path else none
  -- E-A72: one operation like any other: it stops at a cut, continues, cleans up after a failure.
  let response ← ModelOps.drive state (success state "export" (.object []))
    (ModelWriter.exportAcquisition machine reads) header
  exportAnswer response root nodes header

/-- E-A24b + E-A25b section registry (export ∪ observation); kind membership is checked per
transfer, so a valid name outside its kind is typed `invalid`, an unknown name rc2. -/
private def sectionNames : List String := ["nodes", "files", "data", "acknowledgments", "model",
  "counts", "events", "inodes", "bindings", "file_windows", "file_pending", "directory_windows",
  "directory_stable", "directory_pending", "directory_pending_bindings", "accepted"]

/-- SW-N26b w1: a lazy observation page = `ObservePage.sourcePage` (the window from the frozen
source, counted; materialized per page, bounded by the page limit, until the page plans stream it);
the frontier advances as on the eager path. -/
private def lazyPage (state : StateOf σ) (transfer : DevTransfer.Transfer)
    (source : DevTransfer.ObsSource) (index : Nat) (sect : DevTransfer.Section) (position : Nat) :
    Except Trap (ResponseOf σ) := do
  let some (count, reply, attachments) := ObservePage.sourcePage source transfer.id sect.name
      transfer.chunkBytes (transfer.totals.getD index 0) position
      (min DevTransfer.pageBytes transfer.limit) |
    throw (.capability "observation_limit")
  let advanced := { sect with frontier := max sect.frontier (position + count) }
  return ⟨{ state with transfer := some { transfer with
      sections := transfer.sections.set! index advanced } }, .value reply attachments⟩

/-- A response as a frame plan. -/
private def planOf (response : ResponseOf σ) : StateOf σ × ObservePage.FramePlan :=
  (response.state, .reply response.reply)

/-- SW-N26s c1 + c4: `lazyPage` as a plan: the same page from the frozen source, its rows read in
batches of `batch` (`ObservePage.sourceBatchPlan`: every count tested on carried sums, the last
fit kept), and the same frontier advance; `ObservePage.write` builds each item, id and digest when
it writes it, and streams the parts (no item list, no copy). -/
private def lazyPagePlan (batch : Nat) (state : StateOf σ) (transfer : DevTransfer.Transfer)
    (source : DevTransfer.ObsSource) (index : Nat) (sect : DevTransfer.Section) (position : Nat) :
    Except Trap (StateOf σ × ObservePage.FramePlan) := do
  let some bp := ObservePage.sourceBatchPlan source transfer.id sect.name transfer.chunkBytes
      (transfer.totals.getD index 0) position (min DevTransfer.pageBytes transfer.limit) batch |
    throw (.capability "observation_limit")
  let advanced := { sect with frontier := max sect.frontier (position + bp.count) }
  return ({ state with transfer := some { transfer with
      sections := transfer.sections.set! index advanced } }, .batch bp)

def diagnosticPage (state : StateOf σ) (transfer : DevTransfer.Transfer) (header : Value) :
    Except Trap (ResponseOf σ) := do
  if textAt header "transfer_id" ≠ transfer.id then return invalid state "diagnostic-page"
  let name := textAt header "section"
  let some index := transfer.sections.findIdx? (fun sect => sect.name == name) |
    return invalid state "diagnostic-page"
  let sect := transfer.sections[index]!
  let position := numberAt header "position"
  if sect.frontier < position then return invalid state "diagnostic-page"
  if let some source := transfer.source then
    return ← lazyPage state transfer source index sect position
  let wrap := DevRender.ok "diagnostic-page"
  let some (count, attachments) := DevTransfer.fitPage wrap transfer sect position |
    throw (.capability (if transfer.kind == "observation" then "observation_limit"
      else "diagnostic_transfer_failed"))
  let advanced := { sect with frontier := max sect.frontier (position + count) }
  return ⟨{ state with transfer := some { transfer with
      sections := transfer.sections.set! index advanced } },
    .value (wrap (DevTransfer.pageValue transfer sect position count)) attachments⟩

/-- SW-N26s c1: `diagnosticPage` on a lazy transfer as a plan: the same checks (a refusal stays a
materialized reply), the page itself `lazyPagePlan`. -/
private def diagnosticPagePlan (batch : Nat) (state : StateOf σ) (transfer : DevTransfer.Transfer)
    (source : DevTransfer.ObsSource) (header : Value) :
    Except Trap (StateOf σ × ObservePage.FramePlan) := do
  if textAt header "transfer_id" ≠ transfer.id then
    return planOf (invalid state "diagnostic-page")
  let name := textAt header "section"
  let some index := transfer.sections.findIdx? (fun sect => sect.name == name) |
    return planOf (invalid state "diagnostic-page")
  let sect := transfer.sections[index]!
  let position := numberAt header "position"
  if sect.frontier < position then return planOf (invalid state "diagnostic-page")
  lazyPagePlan batch state transfer source index sect position

private def diagnosticRelease (state : StateOf σ) (transfer : DevTransfer.Transfer)
    (header : Value) : Except Trap (ResponseOf σ) := do
  if textAt header "transfer_id" ≠ transfer.id then return invalid state "diagnostic-release"
  let ack := member header "ack" = some (Value.bool true)
  if ack ∧ !DevTransfer.delivered transfer then
    return invalid state "diagnostic-release"
  return success { state with transfer := none } "diagnostic-release" (.object [
    ("transfer_id", .str transfer.id), ("state", .str (if ack then "complete" else "aborted"))])

/-- How a world keeps the store's files as a fixture (V08, V14–V16), with the operations that look
at a store from outside: a statement about `dispatch` over any world reaches none of their text. -/
class Fixtures (σ : Type) where
  /-- An import's destination is taken. -/
  present : Option (ModelIO.MachineOf σ) → Bool
  /-- The run over an import's image. -/
  install : Persistence → ModelIO.MachineOf σ → ModelIO.MachineOf σ
  exportFixture : StateOf σ → SealedRoot → Value → Except Trap (ResponseOf σ)
  pausedExport : StateOf σ → Value → Except Trap (ResponseOf σ)
  finishExport : (Value → Value) → ResponseOf σ → Value → Except Trap (ResponseOf σ)
  observe : Backend → StateOf σ → DevConfig.Config → Value → Except Trap (ResponseOf σ)
  diagnosticPage : StateOf σ → DevTransfer.Transfer → Value → Except Trap (ResponseOf σ)
  crash : StateOf σ → DevProtocol.Frame → Except Trap (ResponseOf σ)

/-- The model's file system under its root. -/
private def modelImage (machine : ModelIO.Machine) (_ : List FixtureNode) : List FixtureNode :=
  imageFixture machine.persistence.root machine.persistence.project.live

instance : Fixtures ModelTables.Tables where
  present model := model.any fun machine => (machine.persistence.binding 0 "store").isSome
  install image machine :=
    { machine with persistence := ModelTables.Tables.ofPersistence image }
  exportFixture := exportFixture modelImage
  pausedExport := ModelOps.pausedExport
  finishExport := finishExport modelImage
  observe := observe
  diagnosticPage := diagnosticPage
  crash := ModelOps.crashOperation

variable [Fixtures σ]

private def importFixture (backend : Backend) (state : StateOf σ) (config : DevConfig.Config)
    (frame : DevProtocol.Frame) : Except Trap (ResponseOf σ) := do
  match backend with
  | .pure => return invalid state "import"
  | .model | .native _ => pure ()
  if ¬ DevCommand.transportShape DevFixture.schema frame.header then throw .usage
  if state.root.isSome ∨ Fixtures.present state.model then
    return failure state "import" .exists
  let machine := state.model.getD (ModelOps.Host.fresh config)
  let (persistence, acknowledged) ←
    match DevFixture.decode frame.header frame.attachments (machine.nextInode - 1) with
    | .error _ => throw .usage
    | .ok fixture => pure fixture
  let next := ((persistence.live.inodes.map Inode.id).foldl max 0) + 1
  -- E-A74: an import installs an image, the run goes on (observer, counters, faults, cut, ids).
  let model := { Fixtures.install persistence machine with
    nextInode := next
    lockCreated := false
    acknowledged := machine.acknowledged.pushMany acknowledged }
  return success { state with model := some model } "import" (.object [
    ("nodes", .int (arrayAt frame.header "nodes").length)])

/-- What follows a run that had stopped, once it ends: the rest of a close after one of its drains,
an export's answer (`wrap` = the frame around it). -/
def finishRun (wrap : Value → Value) (pending : Deferred) (response : ResponseOf σ) :
    Except Trap (ResponseOf σ) := do
  if textAt pending.request "op" = "close" ∧ textAt pending.header "op" = "drain" then
    closeStore response.state pending.request
  else if textAt pending.request "op" = "export" then
    Fixtures.finishExport wrap response pending.request
  else pure response

private def inputSchema (operation : String) : Option Schema :=
  match operation with
  | "configure" => some DevConfig.schema
  | "counter" => some counterSchema
  | "clock" => some clockSchema
  | "init" => some initSchema
  | "stage" => some stageSchema
  | "apply" => some applySchema
  | "batch" => some batchSchema
  | "enqueue" => some enqueueSchema
  | "cancel" | "completion" | "release-completion" => some (ticketSchema operation)
  | "pin" | "release" => some (pinSchema operation)
  | "read" => some (firstReadSchema operation)
  | "page" => some (.union [firstReadSchema operation, continuationSchema])
  | "read-object" => some (operationSchema operation [required "pin" (atom .id128),
      required "reference" .object])
  | "cut" => some ModelOps.cutSchema
  | "faults" => some ModelOps.faultSchema
  | "continue" => some (operationSchema operation [required "stop_id" (atom .positive)])
  | "crash" => some DevCrash.schema
  | "import" => some DevFixture.schema
  | "export" => some (operationSchema operation [optional "include_unselected" (atom .boolean),
      optional "paged" (atom .boolean)])
  | "diagnostic-page" => some (operationSchema operation [required "transfer_id" (atom .id128),
      required "section" (enumeration sectionNames), required "position" (atom .number)])
  | "diagnostic-release" => some (operationSchema operation [
      required "transfer_id" (atom .id128), required "ack" (atom .boolean)])
  | "observe" => some observeSchema
  | "open" | "recover" | "close" | "drain" => some (operationSchema operation [])
  | _ => none

private def validateTransport (frame : DevProtocol.Frame) : Except Trap Schema := do
  let header := frame.header
  let operation := textAt header "op"
  let some schema := inputSchema operation | throw .usage
  if ¬ DevCommand.transportShape schema header then throw .usage
  let commands := if operation = "batch" then arrayAt header "commands"
    else if operation ∈ ["apply", "enqueue"] then [field header "command"] else []
  for command in commands do
    let some schema := DevCommand.schema (textAt command "type") | throw .usage
    if ¬ DevCommand.transportShape schema command then throw .usage
  if operation = "stage" then
    let [attachment] := frame.attachments | throw .usage
    if attachment.id ≠ textAt header "id" then throw .usage
  if operation = "import" then
    let .ok _ := DevFixture.decode header frame.attachments | throw .usage
  if operation = "crash" then
    let files := arrayAt (field header "persistence") "files"
    let references := files.filterMap fun file => (member file "image").bind Value.asStr?
    if ¬ frame.attachments.all (fun attachment => attachment.id ∈ references) ∨
        ¬ references.all (fun id =>
          frame.attachments.any (fun attachment => attachment.id == id)) then
      throw .usage
  if operation = "faults" then
    if ¬ Denotes ModelOps.faultSchema header then throw .usage
    for fault in arrayAt header "script" do
      let result := field fault "result"
      if present result "zero" ∧ member result "zero" ≠ some (.bool true) then throw .usage
      if (present result "short" ∨ present result "zero") ∧
          textAt fault "call" ∉ ["read", "write", "entropy"] then throw .usage
  return schema

private def dispatchOperation (backend : Backend) (state : StateOf σ) (frame : DevProtocol.Frame) :
    Except Trap (ResponseOf σ) := do
  let header := frame.header
  let operation := textAt header "op"
  let schema ← validateTransport frame
  if state.pending.isSome ∧ operation ∉ ["observe", "export", "crash", "continue"] then
    if ¬ Denotes schema header then return invalid state operation
    if operation ∈ ["read", "page"] ∧
        ¬ collectionFilterValid (textAt header "collection") (field header "filter") then
      return invalid state operation
    return failure state operation (.busy "model_paused")
  if state.pending.isSome ∧ operation = "export" then
    return ← Fixtures.pausedExport state header
  if operation = "counter" then
    if ¬ (← checked counterSchema header) then throw .usage
    match counter (numberAt header "old") (numberAt header "amount") with
    | .error error => return failure state operation (.semantic error)
    | .ok value => return success state operation (.object [("value", .int value)])
  if operation = "configure" then return ← configure backend state header
  let some config := state.config | return invalid state operation
  if operation = "import" then return ← importFixture backend state config frame
  if operation = "observe" then return ← Fixtures.observe backend state config header
  if operation = "cut" then
    match backend with
    | .model => return ← ModelOps.installCut state config header
    | _ => return invalid state operation
  if operation = "continue" then
    match backend with
    | .model => return ← ModelOps.continueOperation state header finishRun
    | _ => return invalid state operation
  if operation = "crash" then
    match backend with
    | .model => return ← Fixtures.crash state frame
    | _ => return invalid state operation
  if operation = "faults" then
    match backend with
    | .model => return ← ModelOps.installFaults state config header
    | _ => return invalid state operation
  if operation = "clock" then return ← clock state config header
  if operation = "init" then return ← initStore backend state config header
  if operation = "open" ∨ operation = "recover" then
    if ¬ (← checked (operationSchema operation []) header) then return invalid state operation
    match backend with
    | .pure => return invalid state operation
    | .model | .native _ => return ← openStore state config header
  if operation = "close" then return ← closeStore state header
  if ¬ state.opened then return failure state operation .closed
  let some root := state.root | return failure state operation .unavailable
  if state.poisoned then
    if operation ∈ ["apply", "batch", "enqueue"] then
      return failure state operation (.busy "poisoned")
    if operation ∉ ["read", "page", "read-object", "release", "drain", "cancel",
        "completion", "release-completion"] then
      return failure state operation .unavailable
  let directSupported : Bool := match backend with
    | .pure => ["apply", "batch"].contains operation
    | .model | .native _ => operation == "batch"
  if directSupported && !state.queue.waiting.isEmpty then
    if ¬ (← checked schema header) then return invalid state operation
    return failure state operation (.busy "queue_pending")
  match operation with
  | "pin" | "release" | "read" | "page" | "read-object" =>
    readOperation state config root operation header
  | "enqueue" => enqueue state config root header
  | "drain" => drain state config root header state.model.isSome
  | "cancel" | "completion" | "release-completion" => ticketOperation state operation header
  | "stage" => stage state header frame.attachments
  | "export" => Fixtures.exportFixture state root header
  | "apply" =>
    match backend with
    | .pure => apply state config root header
    | _ => throw (.capability "apply_requires_pure")
  | "batch" =>
    match backend with
    | .pure => batch state config root header
    | .model | .native _ => modelBatch state config root header
  | _ => throw (.capability operation)

/-- E-A24b gate: while a transfer is live only its pages/release, the identical originating
request, stateless codecs, close (aborts it first) and crash/continue at the right stop (which
invalidate it) proceed; every other operation is busy(diagnostic_active) before effects. -/
def dispatch (backend : Backend) (state : StateOf σ) (frame : DevProtocol.Frame) :
    Except Trap (ResponseOf σ) := do
  let header := frame.header
  let operation := textAt header "op"
  if operation ∈ ["diagnostic-page", "diagnostic-release"] then
    let schema ← validateTransport frame
    if ¬ Denotes schema header then return invalid state operation
    let some transfer := state.transfer | return invalid state operation
    return ← if operation = "diagnostic-page" then Fixtures.diagnosticPage state transfer header
      else diagnosticRelease state transfer header
  let some transfer := state.transfer | dispatchOperation backend state frame
  -- A stopped export's transfer is an observation: the export asked again finds it active (E-A72).
  if operation = (if transfer.kind = "export" then "export" else "observe") ∧
      Fvapi.Json.print header == Fvapi.Json.print transfer.request then
    return success state operation transfer.start
  if operation = "counter" then return ← dispatchOperation backend state frame
  -- E-A25b: configure acknowledging this very observation transfer passes; configure decides.
  if operation = "configure" ∧ transfer.kind = "observation" ∧
      member (field header "capture_ack") "transfer_id" = some (.str transfer.id) then
    return ← dispatchOperation backend state frame
  if operation = "close" then
    return ← dispatchOperation backend
      (if state.pending.isNone then { state with transfer := none } else state) frame
  if operation ∈ ["crash", "continue"] then
    let stopMatches : Bool := match state.model.bind (·.stopped) with
      | some (stopId, _) => numberAt header "stop_id" == stopId
      | none => false
    return ← dispatchOperation backend
      (if stopMatches then { state with transfer := none } else state) frame
  let schema ← validateTransport frame
  if ¬ Denotes schema header then return invalid state operation
  return failure state operation (.busy "diagnostic_active")

/-- SW-N26s c1: a lazy transfer's page route: a valid `diagnostic-page` frame (`dispatch`'s own
checks, in its order) while the held transfer has a source. -/
private def pageRoute (state : StateOf σ) (frame : DevProtocol.Frame) :
    Option (DevTransfer.Transfer × DevTransfer.ObsSource) :=
  if textAt frame.header "op" = "diagnostic-page" then
    match validateTransport frame with
    | .ok schema =>
      if Denotes schema frame.header then
        match state.transfer with
        | some transfer => transfer.source.map fun source => (transfer, source)
        | none => none
      else none
    | .error _ => none
  else none

/-- SW-N26s c1 + c4: `dispatch` with a lazy transfer's page as a batched plan (rows read `batch`
at a time, the reply streamed from the frozen source by `ObservePage.write`); every other frame =
`dispatch`'s response (`FvapiProof.Store.N26Dispatch`: on a held transfer the plan denotes
`dispatch`'s reply, the same state, at every batch size). -/
def dispatchStreamed (backend : Backend) (batch : Nat) (state : StateOf σ)
    (frame : DevProtocol.Frame) : Except Trap (StateOf σ × ObservePage.FramePlan) :=
  match pageRoute state frame with
  | some (transfer, source) => diagnosticPagePlan batch state transfer source frame.header
  | none => (dispatch backend state frame).map planOf

/-- Ends the session process at once, `state` still referenced. Every frame is already flushed;
releasing a legal session state cell by cell (a model image keeps each stored byte as a list cell:
1,025 generations outlast a caller's fixed termination window) would make exit time grow with
retained state. The read after the exit call keeps `state` live across it: a caller holding a dead
`state` would otherwise release it before the call. -/
@[noinline] private def finish (code : UInt8) (state : StateOf σ) : IO UInt32 := do
  let _ : Unit ← IO.Process.exit code
  return state.transferNext.toUInt32

/-- One session step: `frame` dispatched at batch size `batch`, its reply written to `output`,
the next state returned; a trap returns the unchanged state before any write (the caller ends the
session holding it: `finish`). Transfer ids are run-local and never reused, whatever state an
operation restores. -/
def serve (backend : Backend) (batch : Nat) (output : IO.FS.Stream) (state : StateOf σ)
    (frame : DevProtocol.Frame) : IO (Except (Trap × StateOf σ) (StateOf σ)) := do
  match dispatchStreamed backend batch state frame with
  | .error trap => return .error (trap, state)
  | .ok (next, plan) =>
    let next := { next with transferNext := max state.transferNext next.transferNext }
    ObservePage.write output plan
    return .ok next

/-- One frame of a session, its reply written: the next state, or a trap beside the state still
held. -/
abbrev Step (σ : Type) :=
  IO.FS.Stream → StateOf σ → DevProtocol.Frame → IO (Except (Trap × StateOf σ) (StateOf σ))

omit [ModelIO.World σ] [ModelOps.Host σ] [Fixtures σ] in
/-- The session loop: frames until end of input, a framing error or a trap. `state`'s last use is
the `step` call (no arm after it reads the old state), so `serve` releases the old state before its
write; a `let mut` loop would keep it alive across `step` for the trap arms' loop tuple. EOF, a
decoded framing error and both dispatch traps call `finish` with the state still held when their
diagnostic IO succeeds; IO exceptions unwind to `session`'s rc70 handler, outside this fast
finish. -/
private partial def loop (step : Step σ) (input output : IO.FS.Stream) (state : StateOf σ) :
    IO UInt32 := do
  match ← DevProtocol.readFrame input with
  | .error _ => IO.eprintln "store: invalid_frame"; finish 2 state
  | .ok none => finish 0 state
  | .ok (some frame) =>
    match ← step output state frame with
    | .error (.usage, held) => IO.eprintln "store: invalid_transport"; finish 2 held
    | .error (.capability name, held) =>
      IO.eprintln s!"store: unavailable {name}"; finish 70 held
    | .ok next => loop step input output next

omit [ModelIO.World σ] [ModelOps.Host σ] [Fixtures σ] in
def session (step : Step σ) (first : StateOf σ) : IO UInt32 := do
  try loop step (← IO.getStdin) (← IO.getStdout) first
  catch _ =>
    try IO.eprintln "store: runtime_io" catch _ => pure ()
    return 70

/-- The model + pure backends. One batch per page window (pageItems ≥ every window). -/
def run (backend : Backend) : IO UInt32 :=
  session (serve backend DevTransfer.pageItems) ({} : State)

end Fvapi.Store.DevRuntime
