import Fvapi.Store.DevRuntime
import Fvapi.Store.Held
import Fvapi.Store.NativeFixture
import Fvapi.Sys.Files
import Std.Data.HashMap

/-! The test driver on a real directory (contract `docs/contracts/U4B-native.md` R1, R13): the
driver's own text over the world `Held`. Here = the calls a run stops before, performed one by one,
each answer handed back as `continue` resumes a stopped run; the directory as a fixture; the cut
that ends the process where the model's would stop. -/
namespace Fvapi.Store.DevRuntime.Native

open Fvapi.Json Fvapi.Sys

abbrev State := StateOf Held
abbrev Response := ResponseOf Held

/-- A store's place, where its process is to die, whether its runs keep their events. -/
structure Setting where
  root : Files.RootPath
  cut : Option ModelIO.Cut := none
  observed : Bool := true

/-- `HOOK:OCCURRENCE[:ROLE]` (V06). -/
private def cutOf (text : String) : Option ModelIO.Cut := do
  let (hook, occurrence, role) ← match text.splitOn ":" with
    | [hook, occurrence] => some (hook, occurrence, none)
    | [hook, occurrence, role] => some (hook, occurrence, some role)
    | _ => none
  let occurrence ← DevProtocol.decimal occurrence
  let request := Value.object ([("op", .str "cut"), ("hook", .str hook),
    ("occurrence", .int occurrence), ("blobs", .arr [])] ++
    (role.map fun role => [("role", Value.str role)]).getD [])
  if Denotes ModelOps.cutSchema request then some ⟨hook, occurrence, role⟩ else none

/-- With the cut that `FVAPI_STORE_CUT` tells; `none` = it tells none that a run can reach.
`FVAPI_STORE_QUIET=1` = no events, no counts, so no cut: the runs of a service, for what they cost +
for stores whose opening alone is past a run's 65,536 events. -/
def Setting.read (root : Files.RootPath) : IO (Option Setting) := do
  let quiet := (← IO.getEnv "FVAPI_STORE_QUIET") == some "1"
  let some text ← IO.getEnv "FVAPI_STORE_CUT" | return some { root, observed := !quiet }
  return if quiet then none else (cutOf text).map fun cut => { root, cut := some cut }

def first (setting : Setting) (config : DevConfig.Config) : ModelIO.MachineOf Held :=
  { persistence := { root := setting.root, observed := setting.observed, taped := true }
    nextInode := 1
    cut := setting.cut
    eventLimit := config.observationEvents
    byteLimit := config.observationBytes
    windowLimit := config.observationWindows
    temporaries := config.temporaries }

@[reducible] def host (setting : Setting) : ModelOps.Host Held where
  fresh := first setting
  -- Another holder's root, or one left behind, shows at the exclusive `mkdir` alone (E-A76).
  occupied machine := (Held.holder machine "$root").isSome
  paused state pending machine :=
    .ok ⟨ModelOps.pausedState state pending machine, .value .null []⟩
  predict state _ request operation tickets := .ok <| .normal <|
    if operation = "drain" then
      DevReply.drainCeiling ((state.queue.waiting.take tickets.length).map PendingTicket.command)
    else DevReply.batchCeiling (arrayAt request "commands")
  fitting state config tickets := tickets.take <| DevReply.drainLength config.limits.replyBytes
    state.queue.replyBytes (tickets.map fun ticket => (ticket.command, ticket.reply))

/-- What the loop has seen of the directory for one frame. -/
structure Known where
  present : Bool := false
  listed : List FixtureNode := []

private def Known.image (known : Known) (_ : ModelIO.MachineOf Held) (own : List FixtureNode) :
    List FixtureNode :=
  let bytes : Std.HashMap String Bytes :=
    Std.HashMap.ofList (own.map fun node => (node.path, node.bytes))
  known.listed.map fun node =>
    if node.kind = .regular then { node with bytes := bytes.getD node.path .empty } else node

@[reducible] def fixtures [ModelIO.World Held] [ModelOps.Host Held] (known : Known) :
    Fixtures Held where
  present _ := known.present
  install image machine := { machine with persistence := { machine.persistence with
    wanted := some (imageFixture image.root image.live) } }
  exportFixture := exportFixture known.image
  -- No run of this world is stopped between two frames.
  pausedExport _ _ := .error (.capability "native_paused")
  finishExport := finishExport known.image
  observe _ := observeEvents
  diagnosticPage := diagnosticPage
  crash _ _ := .error (.capability "native_crash")

/-- A run stopped before a call: the call issued (its attempt counted, its source taken) + the libc
call behind it. -/
structure Waiting where
  pending : Deferred
  machine : ModelIO.MachineOf Held
  call : ModelIO.Call
  callId : Nat
  count : Nat
  role : String
  request : Files.Call

variable [ModelIO.World Held]

/-- What a stopped run waits for + the state beside its machine, which has one owner (its event log
grows in place); `none` = no run is stopped. -/
def waiting (state : State) : Except Trap (Option (State × Waiting)) := do
  let some pending := state.pending | return none
  let some machine := state.model | throw (.capability "native_machine")
  let state := { state with model := none }
  let .execute call callId count role :: rest := machine.program |
    throw (.capability "native_program")
  let machine ← match ModelIO.issue { machine with program := rest } call role with
    | .ok (machine, _) => pure machine
    | .error (.usage _) => throw .usage
    | .error (.diagnostic name _) => throw (.capability name)
    | .error (.operation _ _) => throw (.capability "native_issue")
  let some request := Held.request machine call | throw (.capability "native_path")
  return some (state, { pending, machine, call, callId, count, role, request })

variable [ModelOps.Host Held] [Fixtures Held]

/-- The run after its call's answer: stopped before the next one, or ended. -/
def answered (state : State) (run : Waiting) (reply : Files.Reply) : Except Trap Response := do
  let some result := Held.take run.machine run.call reply | throw (.capability "native_answer")
  let machine := ModelIO.settle run.machine run.call run.callId run.count run.role result
  let response ← ModelOps.resume state run.pending machine
  if response.state.pending.isSome then return response
  finishRun id run.pending response

/-- Performs one libc call; `none` = the boundary is broken. -/
abbrev Perform := Files.Call → IO (Option Files.Reply)

omit [ModelIO.World Held] in
/-- The kernel behind one table of descriptors. -/
def system : IO Perform := do
  let table ← IO.mkRef (∅ : Files.Table)
  return fun call => do
    let (reply, held) ← Files.perform (← table.swap ∅) call
    table.set held
    return reply

/-- `state`'s stopped run taken to its end, each call performed + its answer handed back; `last` =
its reply so far, `none` = no run was stopped. -/
partial def completed (perform : Perform) (state : State)
    (last : Option ObserveReply.Reply := none) :
    IO (Except Trap (State × Option ObserveReply.Reply)) := do
  -- A reached cut (V06): no answer, nothing more done.
  if state.model.any (·.stopped.isSome) then Fixture.kill
  match waiting state with
  | .error trap => return .error trap
  | .ok none => return .ok (state, last)
  | .ok (some (state, run)) =>
    let some reply ← perform run.request | return .error (.capability "native_call")
    match answered state run reply with
    | .error trap => return .error trap
    | .ok ⟨state, reply⟩ => completed perform state (some reply)

private def guarded {α : Type} (name : String) (action : IO α) : IO (Except Trap α) := do
  try return .ok (← action) catch _ => return .error (.capability name)

omit [ModelIO.World Held] [ModelOps.Host Held] [Fixtures Held] in
/-- Read before the frame's checks ⇒ only where they can let it through. -/
private def look (root : Files.RootPath) (state : State) (header : Value) :
    IO (Except Trap Known) := do
  let operation := textAt header "op"
  if operation = "import" then
    guarded "fixture_setup" do return { present := ← NativeFixture.present root }
  else if operation = "export" ∧ state.root.isSome ∧ state.transfer.isNone then
    match ← guarded "diagnostic_transfer_failed" (NativeFixture.list root) with
    | .error trap => return .error trap
    | .ok (listed, untold) =>
      if let some (_, name) := untold.find? fun (path, _) => exportCovers state header path then
        return .error (.capability name)
      return .ok { listed }
  else return .ok {}

omit [ModelIO.World Held] [ModelOps.Host Held] [Fixtures Held] in
/-- After a frame's run: an accepted import's image is made before its reply says so; what an export
read belongs to its reply or its transfer (E-A79). -/
private def settled (root : Files.RootPath) (state : State) : IO (Except Trap State) := do
  let some machine := state.model | return .ok state
  if machine.persistence.wanted.isNone ∧ machine.exported.isEmpty then return .ok state
  if let some nodes := machine.persistence.wanted then
    match ← guarded "fixture_setup" (NativeFixture.make root nodes) with
    | .error trap => return .error trap
    | .ok false => return .error (.capability "fixture_unrepresentable")
    | .ok true => pure ()
  return .ok { state with model := some { machine with
    exported := []
    persistence := { machine.persistence with wanted := none } } }

/-- Dispatched, its run's calls performed, its reply written. -/
private def answer (root : Files.RootPath) (perform : Perform) : Step Held :=
  fun output state frame => do
    let next := state.transferNext
    match dispatchStreamed (.native root) DevTransfer.pageItems state frame with
    | .error trap => return .error (trap, state)
    | .ok (state, plan) =>
      match ← completed perform state with
      | .error trap => return .error (trap, {})
      | .ok (state, reply) =>
        match ← settled root state with
        | .error trap => return .error (trap, {})
        | .ok state =>
          ObservePage.write output ((reply.map .reply).getD plan)
          return .ok { state with transferNext := max next state.transferNext }

omit [Fixtures Held] in
/-- One frame, what it asks of the directory read first. -/
def serve (root : Files.RootPath) (perform : Perform) : Step Held := fun output state frame => do
  match ← look root state frame.header with
  | .error trap => return .error (trap, state)
  | .ok known =>
    letI := fixtures known
    answer root perform output state frame

omit [ModelIO.World Held] [ModelOps.Host Held] [Fixtures Held] in
def run (setting : Setting) : IO UInt32 := do
  letI := host setting
  session (serve setting.root (← system)) {}

end Fvapi.Store.DevRuntime.Native
