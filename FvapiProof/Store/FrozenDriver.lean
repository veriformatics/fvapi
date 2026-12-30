import FvapiProof.Store.SurfacePrivate
import Fvapi.Store.DevRuntime
import FvapiRef.Store.Apply
import FvapiRef.Store.DevRuntime
import FvapiRef.Store.Prepare

open private Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.applySchema
  Fvapi.Store.DevRuntime.invalid Fvapi.Store.DevRuntime.overBudget Fvapi.Store.DevRuntime.failure
  Fvapi.Store.DevRuntime.observe Fvapi.Store.DevRuntime.renderOutcome
  Fvapi.Store.DevRuntime.success Fvapi.Store.DevRuntime.replyFits Fvapi.Store.DevRuntime.clock
  Fvapi.Store.DevRuntime.stoppedOutcomes Fvapi.Store.DevRuntime.batchSchema
  Fvapi.Store.DevRuntime.evaluatedBatch Fvapi.Store.DevRuntime.settleDrain
  Fvapi.Store.DevRuntime.operationSchema Fvapi.Store.DevRuntime.validateTransport
  Fvapi.Store.DevRuntime.counterSchema Fvapi.Store.DevRuntime.configure
  Fvapi.Store.DevRuntime.importFixture Fvapi.Store.DevRuntime.initStore
  Fvapi.Store.DevRuntime.openStore Fvapi.Store.DevRuntime.enqueue
  Fvapi.Store.DevRuntime.readOperation Fvapi.Store.DevRuntime.ticketOperation
  Fvapi.Store.DevRuntime.stage Fvapi.Store.DevRuntime.diagnosticRelease
  Fvapi.Store.DevRuntime.pageRoute Fvapi.Store.DevRuntime.diagnosticPagePlan
  Fvapi.Store.DevRuntime.planOf from Fvapi.Store.DevRuntime
open private Fvapi.Store.DevRuntime.commandParser from FvapiRef.Store.DevRuntime

/-! Tier B C3, the frozen development driver: `DevRuntime`'s wrappers, statement for statement,
over the frozen prepared decisions (`decidePrepared`, `decideBatchPrepared`,
`decideBatchPreparedDemand`: the reviewed checker `constructionValid`, the list parser
`commandParser`, the record builder over the list head `historyHead?`), which read no index, overlay
or sidecar. What differs from the shipped text = the three decisions below, the names of the
wrappers that reach them (suffix `Frozen`), line breaks, and `applyFrozen` = `applyWith` at its one
checker with the list parser in place of the overlay's; everything else is the shipped helper
itself, the seal included (its own frozen form: `FvapiProof.Store.FrozenRun`). The summary `apply`
reports = E-A62, close's end = E-A73, a stopped export's = E-A72 (`docs/contracts/U4-tables.md`), in
both texts. Equality with the
shipped driver on every state a session reaches: `FvapiProof.Store.FrozenDriverExact`. -/
namespace FvapiProof.Store.FrozenDriver

open Fvapi.Store Fvapi.Store.DevRuntime Fvapi.Json

/-- The hash of the world this file speaks about. -/
local notation "hash" => ModelIO.World.hash ModelTables.Tables

abbrev State := DevRuntime.State
abbrev Response := DevRuntime.Response

/-! The shipped helpers both drivers share, by their own names (`open private` reaches a private
declaration by its full name alone). -/

abbrev checked := @Fvapi.Store.DevRuntime.checked
abbrev applySchema := @Fvapi.Store.DevRuntime.applySchema
abbrev invalid := @Fvapi.Store.DevRuntime.invalid
abbrev overBudget := @Fvapi.Store.DevRuntime.overBudget
abbrev failure := @Fvapi.Store.DevRuntime.failure
abbrev commandParser := @Fvapi.Store.DevRuntime.commandParser
abbrev observe := @Fvapi.Store.DevRuntime.observe
abbrev renderOutcome := @Fvapi.Store.DevRuntime.renderOutcome
abbrev success := @Fvapi.Store.DevRuntime.success
abbrev replyFits := @Fvapi.Store.DevRuntime.replyFits
abbrev clock := @Fvapi.Store.DevRuntime.clock
abbrev stoppedOutcomes := @Fvapi.Store.DevRuntime.stoppedOutcomes
abbrev batchSchema := @Fvapi.Store.DevRuntime.batchSchema
abbrev evaluatedBatch := @Fvapi.Store.DevRuntime.evaluatedBatch
abbrev settleDrain := @Fvapi.Store.DevRuntime.settleDrain
abbrev operationSchema := @Fvapi.Store.DevRuntime.operationSchema
abbrev validateTransport := @Fvapi.Store.DevRuntime.validateTransport
abbrev counterSchema := @Fvapi.Store.DevRuntime.counterSchema
abbrev configure := @Fvapi.Store.DevRuntime.configure
abbrev importFixture := @Fvapi.Store.DevRuntime.importFixture
abbrev initStore := @Fvapi.Store.DevRuntime.initStore
abbrev openStore := @Fvapi.Store.DevRuntime.openStore
abbrev enqueue := @Fvapi.Store.DevRuntime.enqueue
abbrev readOperation := @Fvapi.Store.DevRuntime.readOperation
abbrev ticketOperation := @Fvapi.Store.DevRuntime.ticketOperation
abbrev stage := @Fvapi.Store.DevRuntime.stage
abbrev diagnosticRelease := @Fvapi.Store.DevRuntime.diagnosticRelease
abbrev pageRoute := @Fvapi.Store.DevRuntime.pageRoute
abbrev diagnosticPagePlan := @Fvapi.Store.DevRuntime.diagnosticPagePlan
abbrev planOf := @Fvapi.Store.DevRuntime.planOf

macro "shared_names" : tactic => `(tactic| dsimp only [
  checked, applySchema, invalid, overBudget, failure, commandParser, observe, renderOutcome,
  success, replyFits, clock, stoppedOutcomes, batchSchema, evaluatedBatch, settleDrain,
  operationSchema, validateTransport, counterSchema, configure, importFixture, initStore,
  openStore, enqueue, readOperation, ticketOperation, stage,
  diagnosticRelease, pageRoute, diagnosticPagePlan, planOf])

/-! ### The frozen decisions, over the driver's own arguments -/

def applyDecision (state : State) (config : DevConfig.Config) (root : SealedRoot)
    (command : Command) : CheckedDecision × CandidateData :=
  decidePrepared config.policy hash root.state command ⟨config.clock, config.ids⟩ state.staged
    (prepareRecords historyHead? state.founder hash root.state)

def batchDecision (state : State) (config : DevConfig.Config) (root : SealedRoot)
    (commands : List Value) : Except Trap PreparedBatch :=
  decideBatchPrepared config.policy hash root.state config.clock config.ids state.staged commands
    (commandParser hash) (prepareRecords historyHead? state.founder hash)

def demandDecision (state : State) (config : DevConfig.Config) (root : SealedRoot)
    (commands : List Value) : EntropyDemand (Except Trap DemandBatch) :=
  decideBatchPreparedDemand config.policy hash root.state ⟨config.clock, config.ids⟩ state.staged
    commands (commandParser hash) (prepareRecords historyHead? state.founder hash)

/-! ### The frozen driver: `DevRuntime`'s wrappers over these decisions -/

def applyFrozen (state : State)
    (config : DevConfig.Config) (root : SealedRoot) (header : Value) : Except Trap Response := do
  if ¬ (← checked applySchema header) then return invalid state "apply"
  let input := field header "command"
  if overBudget hash config root state.staged header [input] then
    return failure state "apply" (.busy "batch_retained_bytes")
  let (outcome, data, remaining) ← match ← commandParser hash root.state state.staged input with
    | .error error => pure (.error error, state.staged, config.ids)
    | .ok command =>
      let (decision, data) := applyDecision state config root command
      pure (decision.outcome, data, decision.remaining)
  if DevBudget.chargedExceeds hash config.limits.batchRetainedBytes root.live.contains data.observe
      ⟨header, []⟩ [input] then
    return failure state "apply" (.busy "batch_retained_bytes")
  let rendered ← renderOutcome hash data (outcome.map Effect.settle)
  let proposed := match outcome with | .ok effect => effect.state | .error _ => root.state
  let effects := proposed.authority.drop root.state.authority.length
  let snapshot := { proposed with
    generation := (effects.head?.map Event.generation).getD root.state.generation }
  let response := success { state with config := some { config with ids := remaining } }
    "apply" (.object [("outcome", rendered), ("snapshot", DevRender.summary snapshot),
      ("effects", .arr (effects.map (eventValue data.address)))])
  if replyFits config state.queue.replyBytes response.header then return response
  return failure state "apply" (.busy "driver_reply")

def runBatchFrozen (state : State) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) (commands : List Value) : Except Trap (Option Response) := do
  let prepared ← batchDecision state config root commands
  if DevBudget.chargedExceeds hash config.limits.batchRetainedBytes root.live.contains
      prepared.data.observe ⟨header, []⟩ commands then return none
  let outcomes ← prepared.outcomes.mapM (renderOutcome hash prepared.data)
  let rootResult :=
    if prepared.state.counters.operation = root.state.counters.operation then .ok root
    else sealBatchRenewed state.founder hash config.limits root prepared.state prepared.data
      config.clock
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

def batchFrozen (state : State) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) : Except Trap Response := do
  if ¬ (← checked batchSchema header) then return invalid state "batch"
  let commands := arrayAt header "commands"
  if config.limits.batchCommands < commands.length then
    return failure state "batch" (.busy "batch_commands")
  if overBudget hash config root state.staged header commands then
    return failure state "batch" (.busy "batch_retained_bytes")
  let some response ← runBatchFrozen state config root header commands |
    return failure state "batch" (.busy "batch_retained_bytes")
  if ¬ replyFits config state.queue.replyBytes response.header then
    return failure state "batch" (.busy "driver_reply")
  return response

def batchEvaluationFrozen (state : State) (config : DevConfig.Config) (root : SealedRoot)
    (commands : List Value) (operation : String) (tickets : List String) :
    EntropyDemand (Except Trap Evaluated) :=
  (demandDecision state config root commands).map fun result => do
    let prepared ← result
    evaluatedBatch state config root prepared operation tickets

def modelBatchFrozen (state : State) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) : Except Trap Response := do
  if ¬ (← checked batchSchema header) then return invalid state "batch"
  let commands := arrayAt header "commands"
  if config.limits.batchCommands < commands.length then
    return failure state "batch" (.busy "batch_commands")
  if overBudget hash config root state.staged header commands then
    return failure state "batch" (.busy "batch_retained_bytes")
  let program := batchEvaluationFrozen state config root commands "batch" []
  match ← forecast state program header "batch" with
  | .noNormalHeader =>
    ModelOps.driveEvaluation state program .ids header "batch" (noNormalHeader := true)
  | .normal predicted =>
    if config.limits.replyBytes < state.queue.replyBytes + predicted ∨ 16777216 < predicted then
      return failure state "batch" (.busy "driver_reply")
    ModelOps.driveEvaluation state program .ids header "batch"

def modelDrainPrefixFrozen : Nat → State → DevConfig.Config → SealedRoot → Value →
    List PendingTicket → Except Trap Response
  | 0, _, _, _, _, _ => .error (.capability "accepted_reply_reservation")
  | fuel + 1, state, config, root, request, selected => do
    if selected.isEmpty then throw (.capability "accepted_reply_reservation")
    let tickets := selected.map PendingTicket.id
    let program := batchEvaluationFrozen state config root (selected.map PendingTicket.command)
      "drain" tickets
    let reservation := (selected.map PendingTicket.reply).sum
    match ← forecast state program request "drain" tickets with
    -- Accepted tickets keep their prefix + ceilings: no dropLast for a run without a header.
    | .noNormalHeader =>
      ModelOps.driveEvaluation state program .ids request "drain" tickets (noNormalHeader := true)
    | .normal predicted =>
      if config.limits.replyBytes < state.queue.replyBytes - reservation + predicted ∨
          16777216 < predicted then
        modelDrainPrefixFrozen fuel state config root request selected.dropLast
      else ModelOps.driveEvaluation state program .ids request "drain" tickets

def pureDrainPrefixFrozen : Nat → State → DevConfig.Config → SealedRoot →
    List PendingTicket → Except Trap Response
  | 0, _, _, _, _ => .error (.capability "accepted_reply_reservation")
  | fuel + 1, state, config, root, selected => do
    if selected.isEmpty then throw (.capability "accepted_reply_reservation")
    let commands := selected.map PendingTicket.command
    let input := Value.object [("op", .str "batch"), ("commands", .arr commands),
      ("blobs", .arr [])]
    let some response ← runBatchFrozen state config root input commands |
      throw (.capability "accepted_batch_reservation")
    let response ← settleDrain state selected response
    let reservation := (selected.map PendingTicket.reply).sum
    if replyFits config (state.queue.replyBytes - reservation) response.header then
      return response
    pureDrainPrefixFrozen fuel state config root selected.dropLast

def drainFrozen (state : State) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) (persistent : Bool := false) (request : Option Value := none) :
    Except Trap Response := do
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
    modelDrainPrefixFrozen (selected.length + 1) state config root (request.getD header) selected
  else pureDrainPrefixFrozen (selected.length + 1) state config root selected

def closeQueueFrozen : Nat → State → Except Trap (State × Option ObserveReply.Reply)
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
    let response ← drainFrozen state config root
      (.object [("op", .str "drain"), ("blobs", .arr [])]) state.model.isSome (some closing)
    if response.state.pending.isSome then return (response.state, some response.reply)
    closeQueueFrozen remaining response.state

def closeStoreFrozen (state : State) (header : Value) : Except Trap Response := do
  if ¬ (← checked (operationSchema "close" []) header) then return invalid state "close"
  if ¬ state.opened then return failure state "close" .closed
  let (settled, paused) ← closeQueueFrozen (state.queue.waiting.length + 1) state
  if let some reply := paused then return ⟨settled, reply⟩
  -- E-A73: pins, cursors + terminal diagnostics go with the instance, however its teardown ends.
  let settled := { settled with reads := {}, queue := {} }
  let target := success { settled with opened := false, queue := {}, pending := none } "close"
    (.object [])
  match settled.model with
  | none => return target
  | some machine => ModelOps.drive settled target (ModelWriter.closing machine) header

def finishRunFrozen (wrap : Value → Value) (pending : Deferred) (response : Response) :
    Except Trap Response := do
  if textAt pending.request "op" = "close" ∧ textAt pending.header "op" = "drain" then
    closeStoreFrozen response.state pending.request
  else if textAt pending.request "op" = "export" then
    Fixtures.finishExport wrap response pending.request
  else pure response

def dispatchOperationFrozen (backend : Backend) (state : State) (frame : DevProtocol.Frame) :
    Except Trap Response := do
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
    return ← ModelOps.pausedExport state header
  if operation = "counter" then
    if ¬ (← checked counterSchema header) then throw .usage
    match counter (numberAt header "old") (numberAt header "amount") with
    | .error error => return failure state operation (.semantic error)
    | .ok value => return success state operation (.object [("value", .int value)])
  if operation = "configure" then return ← configure backend state header
  let some config := state.config | return invalid state operation
  if operation = "import" then return ← importFixture backend state config frame
  if operation = "observe" then return ← observe backend state config header
  if operation = "cut" then
    match backend with
    | .model => return ← ModelOps.installCut state config header
    | _ => return invalid state operation
  if operation = "continue" then
    match backend with
    | .model => return ← ModelOps.continueOperation state header finishRunFrozen
    | _ => return invalid state operation
  if operation = "crash" then
    match backend with
    | .model => return ← ModelOps.crashOperation state frame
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
  if operation = "close" then return ← closeStoreFrozen state header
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
  | "drain" => drainFrozen state config root header state.model.isSome
  | "cancel" | "completion" | "release-completion" => ticketOperation state operation header
  | "stage" => stage state header frame.attachments
  | "export" => Fixtures.exportFixture state root header
  | "apply" =>
    match backend with
    | .pure => applyFrozen state config root header
    | _ => throw (.capability "apply_requires_pure")
  | "batch" =>
    match backend with
    | .pure => batchFrozen state config root header
    | .model | .native _ => modelBatchFrozen state config root header
  | _ => throw (.capability operation)

def dispatchFrozen (backend : Backend) (state : State) (frame : DevProtocol.Frame) :
    Except Trap Response := do
  let header := frame.header
  let operation := textAt header "op"
  if operation ∈ ["diagnostic-page", "diagnostic-release"] then
    let schema ← validateTransport frame
    if ¬ Denotes schema header then return invalid state operation
    let some transfer := state.transfer | return invalid state operation
    return ← if operation = "diagnostic-page" then Fixtures.diagnosticPage state transfer header
      else diagnosticRelease state transfer header
  let some transfer := state.transfer | dispatchOperationFrozen backend state frame
  if operation = (if transfer.kind = "export" then "export" else "observe") ∧
      Fvapi.Json.print header == Fvapi.Json.print transfer.request then
    return success state operation transfer.start
  if operation = "counter" then return ← dispatchOperationFrozen backend state frame
  -- E-A25b: configure acknowledging this very observation transfer passes; configure decides.
  if operation = "configure" ∧ transfer.kind = "observation" ∧
      member (field header "capture_ack") "transfer_id" = some (.str transfer.id) then
    return ← dispatchOperationFrozen backend state frame
  if operation = "close" then
    return ← dispatchOperationFrozen backend
      (if state.pending.isNone then { state with transfer := none } else state) frame
  if operation ∈ ["crash", "continue"] then
    let stopMatches : Bool := match state.model.bind (·.stopped) with
      | some (stopId, _) => numberAt header "stop_id" == stopId
      | none => false
    return ← dispatchOperationFrozen backend
      (if stopMatches then { state with transfer := none } else state) frame
  let schema ← validateTransport frame
  if ¬ Denotes schema header then return invalid state operation
  return failure state operation (.busy "diagnostic_active")

def dispatchStreamedFrozen (backend : Backend) (batch : Nat) (state : State)
    (frame : DevProtocol.Frame) : Except Trap (State × ObservePage.FramePlan) :=
  match pageRoute state frame with
  | some (transfer, source) => diagnosticPagePlan batch state transfer source frame.header
  | none => (dispatchFrozen backend state frame).map planOf

end FvapiProof.Store.FrozenDriver
