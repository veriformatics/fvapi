import Fvapi.Store.DevState
import Fvapi.Store.DevCrash
import Fvapi.Store.DevFixture
import Fvapi.Store.DevReply
import Fvapi.Store.ModelWriter
import Fvapi.Store.ModelObserve
import Fvapi.Store.ObserveBuild
import Fvapi.Store.DevCapture

namespace Fvapi.Store.DevRuntime.ModelOps

open Fvapi.Json
open Fvapi.Store.ObserveSize (objSize memberSize arrSize)

variable {σ : Type}

private def ok (state : StateOf σ) (operation : String) (result : Value) : ResponseOf σ :=
  ⟨state, .value (DevRender.ok operation result) []⟩
private def error (state : StateOf σ) (operation : String) (failure : RuntimeError) :
    ResponseOf σ :=
  ⟨state, .value (DevRender.error operation failure) []⟩
private def invalid (state : StateOf σ) (operation : String) : ResponseOf σ :=
  error state operation (.semantic .invalid)

private def spentConfig (saved : SavedState) (machine : ModelIO.MachineOf σ) :
    Option DevConfig.Config := saved.config.map fun config =>
  { config with
    temporaries := machine.temporaries
    ids := machine.ids
    cursors := machine.cursors
    instances := machine.instances }

/-- The stopped operation's metadata without its accepted list (SW-N25: a compact stop builds
counts + scalars alone; the full form adds the accepted tickets). -/
private def pendingCore (pending : Deferred) (machine : ModelIO.MachineOf σ) :
    List (String × Value) :=
  let completing := machine.stopped.any fun (_, point) => point.hook == "completion.released"
  let unkeyed := if completing then machine.unkeyedIndex else none
  let ticket := if completing && unkeyed.isNone then
    (machine.acknowledged.getLast?).map Acknowledgment.ticket else none
  let index := unkeyed.or (ticket.bind fun id =>
    (pending.tickets.zipIdx).findSome? fun (ticket, index) =>
      if ticket = id then some index else none)
  -- V16: a pause inside a command's own acquisition belongs to that command + its ticket.
  let serving := if completing then none else pending.evaluation.bind fun evaluation =>
    if evaluation.issued then evaluation.command else none
  let index := index.or serving
  let ticket := ticket.or (serving.bind fun index => pending.tickets[index]?)
  [("op", .str (textAt pending.request "op"))] ++
    optionalValue "ticket" Value.str ticket ++
    optionalValue "command_index" (fun n => .int n) index

private def pendingValue (pending : Deferred) (machine : ModelIO.MachineOf σ) : Value :=
  ObserveReply.pendingObject (pendingCore pending machine) pending.accepted

private def handoffPending (pending : Deferred) (machine : ModelIO.Machine) : PendingOperation :=
  let value := pendingValue pending machine
  ⟨textAt pending.request "op", (member value "ticket").bind Value.asStr?,
    ((member value "command_index").bind Value.asInt?).map Int.toNat,
    pending.accepted, Fvapi.Json.print pending.request⟩

def acquiredTarget (pending : Deferred) (machine : ModelIO.MachineOf σ) :
    Except RuntimeError Deferred := do
  if textAt pending.request "op" ∉ ["init", "open", "recover"] then return pending
  let pending := { pending with target := { pending.target with
    instanceId := machine.instanceId.getD pending.target.instanceId } }
  match machine.openedRoot with
  | none => return pending
  | some root =>
    let staged ← (root.data.mergeSources pending.target.staged).mapError RuntimeError.object
    let founder := root.state.founder
    return { pending with
      target := { pending.target with
        root := some root
        staged
        founder
        opened := true
        poisoned := false
        reads := {}
        queue := {} }
      header := DevRender.ok (textAt pending.request "op") (DevRender.summary root.state) }

/-- The state a real pause leaves for `continue`: the paused operation + its frozen machine
(what `pausedReply` reports and E-A41's forecast continues from). -/
def pausedState (state : StateOf σ) (pending : Deferred) (machine : ModelIO.MachineOf σ) :
    StateOf σ :=
  let saved := { (saveState state) with
    config := spentConfig pending.target machine
    root := if machine.installed then pending.target.root else state.root
    staged := if machine.installed then pending.target.staged else state.staged
    founder := if machine.installed then pending.target.founder else state.founder
    instanceId := if machine.installed then pending.target.instanceId else state.instanceId
    opened := if machine.installed then pending.target.opened else state.opened }
  { (restoreState saved (some machine)) with pending := some pending }

/-- What the stopped reply says beside its observation. -/
def stopOf (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat) (point : PausePoint) :
    ObserveReply.Stop :=
  ⟨textAt pending.request "op", stopId, point, pendingCore pending machine, pending.accepted⟩

/-- The inline stopped header around a complete observation. -/
def stopHeader (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat)
    (point : PausePoint) (observation : Value) : Value :=
  (stopOf pending machine stopId point).header machine.acknowledged observation

/-- SW-N26a: `printSize (pendingValue pending machine)` from counts (no accepted array built). -/
def pendingSize (pending : Deferred) (machine : ModelIO.Machine) : Nat :=
  match pendingCore pending machine with
  | op :: rest =>
    let accepted := pending.accepted.foldl (fun acc ticket => (acc.1 + strSize ticket, acc.2 + 1))
      (0, 0)
    objSize (memberSize op.1 (printSize op.2) +
      memberSize "accepted" (arrSize accepted.1 accepted.2) +
      (rest.map fun m => memberSize m.1 (printSize m.2)).sum) (rest.length + 2)
  | [] => 2

/-- SW-N26a: the complete inline stopped header's printed size (its outer blobs included) from
counts: `inner` = the observation's printed size, `blobs` = (Σ outer metadata sizes, count). -/
def stopSize (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat) (point : PausePoint)
    (inner : Nat) (blobs : Nat × Nat) : Nat :=
  let acknowledged := machine.acknowledged.newest.foldl (fun acc ack =>
    (acc.1 + strSize ack.ticket, acc.2 + 1)) (0, 0)
  let stopped := objSize (memberSize "stop_id" (intSize stopId) +
    memberSize "hook" (strSize point.hook) + memberSize "role" (strSize point.role) +
    memberSize "occurrence" (intSize point.occurrence) +
    memberSize "pending" (pendingSize pending machine)) 5
  objSize (memberSize "op" (strSize (textAt pending.request "op")) +
    memberSize "decision" (strSize "pending") + memberSize "stopped" stopped +
    memberSize "observation" inner +
    memberSize "acknowledged" (arrSize acknowledged.1 acknowledged.2) +
    memberSize "blobs" (arrSize blobs.1 blobs.2)) 6

/-- The frozen inline stopped frame (proof oracle): the frozen encoder's complete value, wrapped,
then fitted to one frame (16 MiB). -/
def inlineStopFrozen (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat)
    (point : PausePoint) : Except Trap (Option (Value × List DevProtocol.Attachment)) := do
  let inline ← match ModelObserve.encode (machine.map ModelTables.Tables.project) with
    | .error name => throw (.capability name)
    | .ok result => pure result
  let some (observation, attachments) := inline | return none
  let header := stopHeader pending machine stopId point observation
  let fits : Bool := match DevTransfer.pageCost header attachments with
    | some (bytes, data) => bytes ≤ DevTransfer.pageBytes && bytes + data ≤ DevTransfer.pageBytes
    | none => false
  return if fits then some (header, attachments) else none

/-- SW-N26a + s: the inline stopped reply, decided on counts and written from the frozen machine;
`none` = the inner observation or the complete frame does not fit ⇒ the paged alternative.
`FvapiProof.Store.N26Sites.inlineStop_eq`: it stands for `inlineStopFrozen`'s value under the
runtime identity invariant. -/
def inlineStop (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat)
    (point : PausePoint) : Option ObserveReply.Inline :=
  let measured := ObserveSize.tallyCut machine
  if fits : ObserveSize.fitsOf machine.byteLimit measured = true then
    let bytes := stopSize pending machine stopId point measured.1
      (measured.2.metadata, measured.2.distinct)
    if bytes ≤ DevTransfer.pageBytes ∧ bytes + measured.2.data ≤ DevTransfer.pageBytes then
      some ⟨machine, fits, some (stopOf pending machine stopId point)⟩
    else none
  else none

/-- The shipped inline arm of a stopped frame. -/
def inlineReply (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat)
    (point : PausePoint) : Except Trap (Option ObserveReply.Reply) :=
  .ok ((inlineStop pending machine stopId point).map .inline)

/-- E-A25b's compact stopped reply around a descriptor: counts for the unbounded lists. -/
def compactStop (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat)
    (point : PausePoint) (start : Value) : Value :=
  .object [("op", .str (textAt pending.request "op")), ("decision", .str "pending"),
    ("stopped", ObserveReply.stoppedValue stopId point (.object (pendingCore pending machine ++
      [("accepted_count", .int pending.accepted.length)]))),
    ("observation", start), ("acknowledged_count", .int machine.acknowledged.length)]

/-- The stopped frame: inline V15 when the run is inline and the complete reply fits one frame
(`inline` answers it); otherwise E-A25b's compact alternative (counts for the unbounded lists) +
a live observation transfer of this frozen machine, carrying the stop id ⇒ the reply + the
driver's transfer fields after the frame. -/
def pausedFrameWith (inline : Deferred → ModelIO.Machine → Nat → PausePoint →
      Except Trap (Option ObserveReply.Reply))
    (state : State) (pending : Deferred) (machine : ModelIO.Machine) :
    Except Trap (ObserveReply.Reply × Option DevTransfer.Transfer × Nat) := do
  let some (stopId, point) := machine.stopped | throw (.capability "model_pause_state")
  let paged := state.config.any (·.captureMode == some true)
  let frame ← if paged then pure none else inline pending machine stopId point
  let current := pausedState state pending machine
  if let some reply := frame then
    return (reply, current.transfer, current.transferNext)
  let compact := compactStop pending machine stopId point
  let (current, start) ← startObservation { current with transferNext := state.transferNext }
    pending.request (some machine) machine.acknowledged pending.accepted machine.byteLimit
    (some stopId) compact
  return (.value (compact start) [], current.transfer, current.transferNext)

/-- The shipped stopped frame: N26-H's held check (after the pause-state check) in its route order,
then SW-N26a's seam `pausedFrameWith inlineReply`. -/
def pausedFrame (state : State) (pending : Deferred) (machine : ModelIO.Machine) :
    Except Trap (ObserveReply.Reply × Option DevTransfer.Transfer × Nat) := do
  if machine.stopped.isSome &&
      heldRefuses state machine (state.config.any (·.captureMode == some true)) then
    throw (.capability "observation_limit")
  pausedFrameWith inlineReply state pending machine

/-- The real pause's reply: `pausedState` + the transfer its frame starts. -/
def pausedReply (state : State) (pending : Deferred) (machine : ModelIO.Machine) :
    Except Trap Response := do
  let (reply, transfer, transferNext) ← pausedFrame state pending machine
  return ⟨{ pausedState state pending machine with transfer, transferNext }, reply⟩

/-- A run ending in a persistence failure: its normal header (stopped outcomes over the
evaluated header = E-A41's H) + the drain's settled queue, from the root the failure leaves. -/
def failedHeader (pending : Deferred) (machine : ModelIO.MachineOf σ) (failure : RuntimeError)
    (root : Option SealedRoot) (queue : QueueState) : Except Trap (Value × QueueState) := do
  let operation := textAt pending.header "op"
  if operation ∉ ["batch", "drain"] then return (DevRender.error operation failure, queue)
  let some root := root | throw (.capability "model_failure_root")
  let status := if machine.currentAttempted then CommitStatus.indeterminate
    else CommitStatus.knownNotCommitted
  let replace := fun outcome => if present outcome "error" then outcome else
    Value.object [("error", DevRender.runtimeError (.stopped status))]
  let body := field pending.header "result"
  if operation = "batch" then
    return (DevRender.ok operation (.object [
      ("results", .arr ((arrayAt body "results").map replace)),
      ("snapshot", DevRender.summary root.state), ("effects", .arr [])]), queue)
  let settled := (arrayAt body "settled").map fun item => Value.object [
    ("ticket", field item "ticket"), ("result", replace (field item "result"))]
  let outcomes := settled.map fun item => field item "result"
  match settleTickets queue (queue.waiting.take pending.tickets.length) outcomes
      (DevReply.terminalCharge root.state) with
  | .error _ => throw (.capability "model_failure_reply_reservation")
  | .ok queue => return (DevRender.ok operation (.object [
      ("settled", .arr settled), ("snapshot", DevRender.summary root.state)]), queue)

/-- The failure reply: `failedHeader` over the root the failure leaves; the driver poisoned, an
operation other than batch/drain closed. A failed export is no failure of the store (E-A72). -/
def failedReply (state : StateOf σ) (pending : Deferred) (machine : ModelIO.MachineOf σ)
    (failure : RuntimeError) : Except Trap (ResponseOf σ) := do
  let root := if machine.installed then pending.target.root else state.root
  let (header, queue) ← failedHeader pending machine failure root state.queue
  if textAt pending.header "op" = "export" then return ⟨{ state with
    config := spentConfig pending.target machine
    model := some machine
    pending := none }, .value header []⟩
  return ⟨{ state with
    config := spentConfig pending.target machine
    model := some machine
    root
    staged := pending.target.staged
    pending := none
    poisoned := true
    queue
    opened := state.opened && ["batch", "drain"].contains (textAt pending.header "op") },
    .value header []⟩

def advanceEvaluation (pending : Deferred) (machine : ModelIO.MachineOf σ) :
    Except Trap (Deferred × ModelIO.MachineOf σ × Bool) := do
  let some evaluation := pending.evaluation | return (pending, machine, false)
  let program ← if evaluation.issued then
      match evaluation.program with
      | .done _ => throw (.capability "model_demand_state")
      | .next _ resume =>
        let some fact := machine.lastFact | throw (.capability "model_demand_result")
        pure (resume fact)
    else pure evaluation.program
  match program with
  | .next command _ =>
    let pending := { pending with
      evaluation := some { evaluation with program, issued := true, command } }
    return (pending, { machine with program := [.getRandom evaluation.purpose] }, true)
  | .done result =>
    let evaluated ← result
    let pending := { pending with
      target := evaluated.target
      header := evaluated.header
      evaluation := none }
    match evaluated.publication with
    | none => return (pending, machine, false)
    | some publication =>
      let some installed := evaluated.target.root | throw (.capability "model_demand_root")
      let machine := ModelWriter.publication machine publication.mode publication.before installed
        publication.tickets publication.unkeyed
      return (pending, machine, true)

/-- One segment of the real evaluator: its final response, or a pause: the machine stopped at its
cut (`pausedReply` reports it, `continue` resumes it), or before a call a kernel answers. -/
inductive SegmentOf (σ : Type) where
  | final (response : ResponseOf σ)
  | paused (pending : Deferred) (machine : ModelIO.MachineOf σ)

abbrev Segment := SegmentOf ModelTables.Tables

variable [ModelIO.World σ]

def runSegment : Nat → StateOf σ → Deferred → ModelIO.MachineOf σ → Except Trap (SegmentOf σ)
  | 0, _, _, _ => .error (.capability "model_cleanup_progress")
  | remaining + 1, state, pending, machine =>
    match ModelIO.run machine with
    | .error (.diagnostic name _) => .error (.capability name)
    | .error (.usage _) => .error .usage
    | .error (.operation failure machine) =>
      if machine.cleanupCompleted then (failedReply state pending machine failure).map .final
      -- E-A73: a drain inside close cleans up as a drain; close's own teardown comes after it.
      else runSegment remaining state pending (ModelIO.cleanup machine failure
        (["init", "open", "recover", "close"].contains (textAt pending.header "op")))
    | .ok machine =>
      if ModelIO.waits machine then .ok (.paused pending machine) else
      match acquiredTarget pending machine with
      | .error failure => runSegment remaining state pending (ModelIO.cleanup machine failure true)
      | .ok pending =>
        if machine.stopped.isSome then .ok (.paused pending machine) else
        match advanceEvaluation pending machine with
        | .error trap => .error trap
        | .ok (pending, machine, true) => runSegment remaining state pending machine
        | .ok (pending, machine, false) => .ok (.final ⟨{ restoreState
            { pending.target with config := spentConfig pending.target machine } (some machine) with
            transferNext := state.transferNext }, .value pending.header []⟩)

/-- Two eight-candidate allocators per command; page allocation + cleanup/finalization fit
inside the fixed extra steps. Primitive short/EINTR progress uses ModelIO's inner budget. -/
def segmentFuel (pending : Deferred) : Nat :=
  18 * max 1 (max (arrayAt pending.request "commands").length pending.tickets.length) + 10

/-- A segment of `pending`'s run. The forecast flag stays outside it: only `resume` reads it. -/
def segment (state : StateOf σ) (pending : Deferred) (machine : ModelIO.MachineOf σ) :
    Except Trap (SegmentOf σ) :=
  runSegment (segmentFuel pending) state { pending with noNormalHeader := false } machine

/-- E-A41/E-A50 forecast basis: the real evaluator continued at each pause exactly as `continue`
resumes it (`pausedState`, stop cleared, fresh segment fuel), building no paused reply ⇒ no
observation, transfer or stop identity escapes. `none` = more pauses than `pauses`. -/
def continuedRun : Nat → StateOf σ → Deferred → ModelIO.MachineOf σ → Except Trap (Option Value)
  | 0, _, _, _ => .ok none
  | pauses + 1, state, pending, machine =>
    match segment state pending machine with
    | .error trap => .error trap
    | .ok (.final response) => .ok (some response.header)
    | .ok (.paused pending machine) => continuedRun pauses (pausedState state pending machine)
        pending { machine with stopped := none }

def evaluationStart (state : StateOf σ) (program : EntropyDemand (Except Trap Evaluated))
    (purpose : ModelIO.EntropyPurpose) (request : Value) (operation : String)
    (tickets : List String) (noNormalHeader : Bool) :
    Except Trap (Deferred × ModelIO.MachineOf σ) := do
  let some config := state.config | throw (.capability "model_demand_configuration")
  let some machine := state.model | throw (.capability "model_demand_machine")
  let pending : Deferred := ⟨saveState state, DevRender.ok operation (.object []), request,
    tickets, state.queue.waiting, some { purpose, program }, noNormalHeader⟩
  return (pending, { (ModelWriter.evaluation machine) with
    ids := config.ids
    cursors := config.cursors
    temporaries := config.temporaries
    instances := config.instances })

/-- E-A41/E-A50 forecast run: `driveEvaluation`'s operation continued at every pause (a cut
fires once ⇒ at most two segments); the final normal header, if the run reaches one. -/
def continuedEvaluation (state : StateOf σ) (program : EntropyDemand (Except Trap Evaluated))
    (purpose : ModelIO.EntropyPurpose) (request : Value) (operation : String)
    (tickets : List String := []) : Except Trap (Option Value) := do
  let (pending, machine) ← evaluationStart state program purpose request operation tickets false
  continuedRun 2 state pending machine

/-- A normal header's exact reply-arena bytes (E-A14b H): its complete canonical frame header;
an unframeable header counts past the 16 MiB cap. -/
def _root_.Fvapi.Store.DevRuntime.headerBytes (header : Value) : Nat :=
  match DevProtocol.completeHeader header with
  | .ok header => (Fvapi.Json.print header).size
  | .error _ => 16777217

/-- E-A41/E-A50 prediction: a normal continued header of exact size, or a driver-diagnostic
continuation (V06/V09) that has no normal header. -/
inductive _root_.Fvapi.Store.DevRuntime.Forecast where
  | normal (bytes : Nat)
  | noNormalHeader

/-- The real evaluator continued through its pauses (`continuedEvaluation`), reduced to
its prediction: no state, result or trap of that run reaches the live run. noNormalHeader = a
driver-usage continuation or a run diagnostic the real run reaches by its own limits
(`ModelIO.runDiagnostics`); any other trap (internal defect, fuel) propagates, never a terminal
prediction (E-A50). -/
def _root_.Fvapi.Store.DevRuntime.forecast (state : StateOf σ)
    (program : EntropyDemand (Except Trap Evaluated)) (request : Value) (operation : String)
    (tickets : List String := []) : Except Trap Forecast :=
  match continuedEvaluation state program .ids request operation tickets with
  | .error .usage => .ok .noNormalHeader
  | .error (.capability name) =>
    if ModelIO.runDiagnostics.contains name then .ok .noNormalHeader
    else .error (.capability name)
  | .ok (some header) => .ok (.normal (headerBytes header))
  | .ok none => .error (.capability "model_forecast_stopped")

/-- What the driver asks of its world beside the policy's questions. -/
class Host (σ : Type) where
  /-- A run's first machine. -/
  fresh : DevConfig.Config → ModelIO.MachineOf σ
  /-- The store's destination exists, as far as this world can tell without a call. -/
  occupied : ModelIO.MachineOf σ → Bool
  /-- A paused run's answer. Simulated: V16's stopped frame; native: the state alone, for the loop
  that performs the awaited call. -/
  paused : StateOf σ → Deferred → ModelIO.MachineOf σ → Except Trap (ResponseOf σ)
  /-- The reply that a batch or drain prefix ends with, sized before its first live demand (E-A41,
  E-A50; native: E-A41b's ceiling). -/
  predict : StateOf σ → EntropyDemand (Except Trap Evaluated) → Value → String → List String →
    Except Trap Forecast
  /-- The leading `tickets` one drain tries, picked before anything of them is evaluated: all, where
  `predict` runs them anyway. -/
  fitting : StateOf σ → DevConfig.Config → List PendingTicket → List PendingTicket :=
    fun _ _ tickets => tickets

instance : Host ModelTables.Tables where
  fresh config := ModelIO.fresh config.observationEvents config.observationBytes
    config.observationWindows config.temporaries
  occupied machine := (machine.persistence.binding 0 "store").isSome
  paused := pausedReply
  predict state program request operation tickets :=
    forecast state program request operation tickets

variable [Host σ]

/-- The live evaluator: one segment, answered as its final response or its real pause. -/
def resume (state : StateOf σ) (pending : Deferred) (machine : ModelIO.MachineOf σ) :
    Except Trap (ResponseOf σ) :=
  match segment state pending machine with
  | .error trap => .error trap
  | .ok (.paused paused machine) =>
    Host.paused state { paused with noNormalHeader := pending.noNormalHeader } machine
  | .ok (.final response) =>
    -- E-A50: a normal header on the proved no-normal-header path = forecast-soundness defect.
    if pending.noNormalHeader then .error (.capability "model_forecast_unsound") else .ok response

def drive (state : StateOf σ) (target : ResponseOf σ) (machine : ModelIO.MachineOf σ)
    (request : Value) (tickets : List String := []) : Except Trap (ResponseOf σ) :=
  let pending : Deferred := ⟨saveState target.state, target.header, request, tickets,
    state.queue.waiting, none, false⟩
  let machine := match target.state.config with
    | none => machine
    | some config => { machine with
        ids := config.ids
        cursors := config.cursors
        instances := config.instances }
  let machine := if textAt request "op" ∈ ["init", "open", "recover"] then
      { machine with program := .getInstance :: machine.program } else machine
  resume state pending machine

def driveEvaluation (state : StateOf σ) (program : EntropyDemand (Except Trap Evaluated))
    (purpose : ModelIO.EntropyPurpose) (request : Value) (operation : String)
    (tickets : List String := []) (noNormalHeader : Bool := false) :
    Except Trap (ResponseOf σ) := do
  let (pending, machine) ←
    evaluationStart state program purpose request operation tickets noNormalHeader
  resume state pending machine

private def noBlobs : Field := required "blobs" (.array 0 0 .object)
private def stopSchema (operation : String) : Schema := .record [
  required "op" (literal operation), required "stop_id" (atom .positive), noBlobs]

def calls : List String := ["open_root", "open_directory", "mkdir", "create_file", "read_file",
  "stat", "read", "write", "sync_file", "close", "publish_rename", "publish_link", "unlink_temp",
  "replace_current", "sync_directory", "lock", "entropy"]

def phases : List String := ["init.root_created", "init.locked", "init.dependencies_durable",
  "init.current_published", "init.root_durable", "open.validated", "open.adopted", "batch.staged",
  "dependencies.durable", "generation.published", "generation.durable", "current.written",
  "current.synced", "current.closed", "current.replaced", "root.synced", "snapshot.installed",
  "completion.released", "close.quiescent"]

def roles : List String := ["store", "root_parent", "root", "lock", "records", "blobs", "tmp",
  "record_shard", "blob_shard", "object_temp", "object_final", "generation_temp",
  "generation_final", "current_temp", "current", "reused_orphan"]

def faultSchema : Schema := .record [required "op" (literal "faults"),
  required "script" (.array 0 65536 (.record [required "call" (enumeration calls),
    optional "role" (enumeration roles), required "occurrence" (atom .positive),
    required "result" (.union [
      .record [required "errno" (atom .positive)],
      .record [required "eintr" (atom .positive)],
      .record [required "short" (atom .number)],
      .record [required "zero" (atom .boolean)]])])), noBlobs]

def installFaults (state : StateOf σ) (config : DevConfig.Config) (header : Value) :
    Except Trap (ResponseOf σ) := do
  if ¬ DevCommand.transportShape faultSchema header ∨ ¬ Denotes faultSchema header then throw .usage
  let script ← (arrayAt header "script").mapM fun value => do
    let result := field value "result"
    let failure ← if present result "errno" then pure (ModelFaults.Result.errno
        (numberAt result "errno"))
      else if present result "eintr" then pure (.eintr (numberAt result "eintr"))
      else if present result "short" then pure (.short (numberAt result "short"))
      else if member result "zero" = some (.bool true) then pure ModelFaults.Result.zero
      else throw Trap.usage
    pure (ModelFaults.Fault.mk (textAt value "call")
      ((member value "role").bind Value.asStr?) (numberAt value "occurrence") failure)
  if ¬ ModelFaults.valid script then throw .usage
  let machine := state.model.getD (Host.fresh config)
  let model := { machine with faults := { script } }
  return ok { state with model := some model } "faults"
    (.object [("installed", .int script.length)])

def cutSchema : Schema := .record [required "op" (literal "cut"),
  required "hook" (enumeration (phases ++ calls.flatMap fun call =>
    ["before." ++ call, "after." ++ call])), required "occurrence" (atom .positive),
  optional "role" (enumeration roles), noBlobs]

def installCut (state : StateOf σ) (config : DevConfig.Config) (header : Value) :
    Except Trap (ResponseOf σ) := do
  if ¬ DevCommand.transportShape cutSchema header then throw .usage
  if ¬ Denotes cutSchema header then return invalid state "cut"
  let machine := state.model.getD (Host.fresh config)
  let cut : ModelIO.Cut := ⟨textAt header "hook", numberAt header "occurrence",
    (member header "role").bind Value.asStr?⟩
  return ok { state with model := some { machine with cut := some cut } } "cut"
    (.object [("installed", .bool true)])

def continueOperation (state : StateOf σ) (header : Value)
    (finish : Deferred → ResponseOf σ → Except Trap (ResponseOf σ) :=
      fun _ response => .ok response) : Except Trap (ResponseOf σ) := do
  if ¬ DevCommand.transportShape (stopSchema "continue") header then throw .usage
  if ¬ Denotes (stopSchema "continue") header then return invalid state "continue"
  let some pending := state.pending | return invalid state "continue"
  let some machine := state.model | return invalid state "continue"
  let some (stopId, _) := machine.stopped | return invalid state "continue"
  -- = `continuePause`'s verdict (its resume point is unused): no frozen projection per continue.
  if numberAt header "stop_id" ≠ stopId then return invalid state "continue"
  let metadata := pendingValue pending machine
  let response ← resume state pending { machine with stopped := none }
  let response ← finish pending response
  -- A cut fires once and none can be installed while paused, so the resumed run never stops again:
  -- its reply is a built value, never an inline observation.
  let nested := match response.header with
    | .obj members => Value.object (members.filter fun item => item.1 ∉ ["op", "blobs"])
    | _ => .null
  return ⟨response.state, .value (DevRender.ok "continue" (.object [("stop_id", .int stopId),
    ("pending", metadata), ("response", nested)])) response.attachments⟩

def crashOperation (state : State) (frame : DevProtocol.Frame) : Except Trap Response := do
  if ¬ DevCommand.transportShape DevCrash.schema frame.header then throw .usage
  if ¬ Denotes DevCrash.schema frame.header then throw .usage
  let some pending := state.pending | return invalid state "crash"
  let some machine := state.model | return invalid state "crash"
  let some (stopId, point) := machine.stopped | return invalid state "crash"
  if numberAt frame.header "stop_id" ≠ stopId then return invalid state "crash"
  -- The crash decodes + installs on the list machine (frozen consumers), then re-keys.
  let listed := machine.map ModelTables.Tables.project
  let frozen := listed.persistence
  let image ← match DevCrash.decode frozen frame.header frame.attachments with
    | .error _ => throw .usage
    | .ok image => pure image
  let saved : PausedMachine := ⟨stopId, point, handoffPending pending machine, frozen⟩
  let .ok image := crashPause saved stopId image | throw .usage
  let metadata := pendingValue pending machine
  let model := (DevCrash.install listed image).map ModelTables.Tables.ofPersistence
  let crashed : State := { config := state.config, model := some model }
  return ok crashed "crash" (.object [("stop_id", .int stopId), ("state", .str "crashed"),
    ("pending", metadata),
    ("acknowledged", .arr (model.acknowledged.map fun ack => .str ack.ticket))])

/-- E-A24b: the inline `{fixture,snapshot}` reply only when it fits one frame and paging was
not requested; otherwise export_start freezes the transfer (fresh run-local id, no entropy). -/
def exportResponse (state : StateOf σ) (header : Value) (nodes : List FixtureNode)
    (acknowledgments : Hist Acknowledgment) (snapshot : Value) (stopId : Option Nat) :
    Except Trap (ResponseOf σ) := do
  let paged := member header "paged" = some (Value.bool true)
  -- One attachment per regular node: past 1,024 the inline reply cannot fit, so the paged path
  -- skips encoding the whole image (≈262k nodes for a 131k-audit store).
  if !paged && nodes.countP (·.kind == .regular) ≤ 1024 then
    let (fixture, attachments) := DevFixture.encode nodes acknowledgments
    let inline := DevRender.ok "export" (.object [("fixture", fixture), ("snapshot", snapshot)])
    let fits : Bool := match DevTransfer.pageCost inline attachments with
      | some (bytes, data) => bytes ≤ DevTransfer.pageBytes && bytes + data ≤ DevTransfer.pageBytes
      | none => false
    if fits then return ⟨state, .value inline attachments⟩
  if 2 ^ 128 ≤ state.transferNext then throw (.capability "diagnostic_id_overflow")
  let draft : DevTransfer.Transfer := {
    id := DevTransfer.hex32 state.transferNext
    kind := "export"
    chunkBytes := DevTransfer.chunkBytes
    sections := DevTransfer.exportSections nodes acknowledgments
    request := header
    start := .null }
  let unselected := member header "include_unselected" = some (Value.bool true)
  let start := Value.object ([("transfer", DevTransfer.transferValue draft),
    ("snapshot", snapshot), ("include_unselected", .bool unselected)] ++
    (stopId.map fun stop => [("stop_id", Value.int stop)]).getD [])
  let transfer := { draft with start := start }
  return ⟨{ state with transfer := some transfer, transferNext := state.transferNext + 1 },
    .value (DevRender.ok "export" start) []⟩

def pausedExport (state : State) (header : Value) : Except Trap Response := do
  let some pending := state.pending | throw (.capability "model_export_pending")
  let some machine := state.model | throw (.capability "model_export_machine")
  let candidate := pending.target.root
  let selected := match candidate with
    | some target =>
      if ModelTables.Tables.source machine.persistence.root machine.persistence "CURRENT" =
          SourceRead.bytes target.current then candidate else state.root
    | none => state.root
  let some selected := selected | return error state "export" .unavailable
  let includeUnselected := member header "include_unselected" = some (Value.bool true)
  let expected := DevFixture.rootNodes selected selected.data false
  let nodes := imageFixture machine.persistence.root machine.persistence.project.live
  let nodes := if includeUnselected then nodes else DevFixture.selectedNodes nodes expected
  let snapshot := (state.root.getD selected).state
  exportResponse state header nodes machine.acknowledged (DevRender.summary snapshot)
    (machine.stopped.map (·.1))

end Fvapi.Store.DevRuntime.ModelOps
