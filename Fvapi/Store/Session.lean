import Fvapi.Store.DevRuntime

/-! What an owner of a store does with it, as steps of the test driver (contract
`docs/contracts/U4B-native.md` R6–R8, N3): each step hands `dispatch` its frames as values ⇒ an
engine history is a driver session. No call is performed + no lock is taken here. -/
namespace Fvapi.Store.Session

open Fvapi.Json DevRuntime

/-- An object that a submission brings. -/
inductive Source where
  | blob (bytes : Bytes)
  | record (kind : Kind) (bytes : Bytes)

def Source.size : Source → Nat
  | .blob bytes | .record _ bytes => bytes.size

/-- A waiting ticket + the objects it brought, as stored: they are staged for as long as it waits,
whoever else brought them too (E-A77). -/
structure Carried where
  ticket : String
  objects : List (ObjectKey × Bytes)

structure SessionOf (σ : Type) where
  state : StateOf σ
  /-- In the queue's order. -/
  carried : List Carried := []
  /-- Tickets given out. -/
  tickets : Nat := 0

/-- A root over the objects of its live closure alone (R6): superseded nodes + generations go with
the roots that need them, every logical binding stays. -/
def _root_.Fvapi.Store.SealedRoot.resident (root : SealedRoot) : SealedRoot :=
  { root with
    data := root.data.over root.live.backing
    frozenSelected := []
    fresh := [] }

/-- When its generation was written. -/
def _root_.Fvapi.Store.SealedRoot.created (root : SealedRoot) : Nat :=
  match root.data.observe (objectKey (.record root.reference)) with
  | .bytes bytes => match decodeRecord .generation bytes with
    | .ok payload => numberAt payload "created_ms"
    | .error _ => 0
  | _ => 0

variable {σ : Type}

/-- Between two steps nothing is held but the resident root, the waiting tickets' objects + the
machine at rest. -/
def SessionOf.rest (session : SessionOf σ) : SessionOf σ :=
  match session.state.root with
  | none => session
  | some root =>
    let root := root.resident
    { session with state := { session.state with
        root := some root
        staged := session.carried.foldl (fun staged ticket => ticket.objects.foldl
          (fun staged (key, bytes) => staged.liveInsert key bytes) staged) root.data
        model := session.state.model.map fun machine =>
          { machine with acquisition := none, openedRoot := none }
        acknowledged := {} } }

private def stagedId : String := String.ofList (List.replicate 31 '0') ++ "1"

private def framed (operation : String) (fields : List (String × Value))
    (attachments : List DevProtocol.Attachment := []) : DevProtocol.Frame :=
  ⟨.object ([("op", .str operation), ("blobs", .arr (attachments.map fun _ => .object []))] ++
    fields), attachments⟩

private def Source.frame : Source → DevProtocol.Frame
  | .blob bytes => framed "stage" [("class", .str "blob"), ("id", .str stagedId)]
      [⟨stagedId, bytes⟩]
  | .record kind bytes => framed "stage" [("class", .str "record"), ("id", .str stagedId),
      ("kind", .str (kindName kind))] [⟨stagedId, bytes⟩]

variable [ModelIO.World σ] [ModelOps.Host σ] [Fixtures σ]

/-- One frame: the next state + the reply's header, or the error it tells, with nothing changed. -/
private def step (backend : Backend) (state : StateOf σ) (frame : DevProtocol.Frame) :
    Except Trap (Except Value (StateOf σ × Value)) := do
  let response ← dispatch backend state frame
  -- An observation alone answers in another form, no step asks for one.
  let .value header _ := response.reply | throw (.capability "session_reply")
  match member header "error" with
  | some error => return .error error
  | none => return .ok (response.state, header)

/-- `sources` staged one after the other, each kept as it is stored. -/
private def stage (backend : Backend) : StateOf σ → List (ObjectKey × Bytes) → List Source →
    Except Trap (Except Value (StateOf σ × List (ObjectKey × Bytes)))
  | state, objects, [] => .ok (.ok (state, objects))
  | state, objects, source :: rest => do
    match ← step backend state source.frame with
    | .error error => return .error error
    | .ok (state, header) =>
      let some reference := objectRefOf (field (field header "result") "reference") |
        throw (.capability "session_stage")
      let .bytes bytes := state.staged.observe (objectKey reference) |
        throw (.capability "session_stage")
      stage backend state ((objectKey reference, bytes) :: objects) rest

/-- A later root drops objects of these kinds: directories are written again, a generation follows
the other. What it holds of the others it keeps, records are only added. -/
private def passing : ObjectRef → Bool
  | .blob _ => false
  | .record reference =>
    [Kind.historyNode, .indexChunk, .indexCheckpoint, .generation].contains reference.kind

private def named (objects : List (ObjectKey × Bytes)) (command : Value) : List ObjectRef :=
  references command ++ objects.flatMap fun (key, bytes) =>
    ((liveNewOf key bytes).map LiveNew.edges).getD []

/-- The audit that a hit or a check is about to write, where the receipt that came with it names it
+ nobody brought it: one source more. -/
private def owed (hash : Hash) (objects : List (ObjectKey × Bytes)) (command : Value) :
    List Source :=
  match DevCommand.answerAudit command with
  | none => []
  | some bytes =>
    let reference : ObjectRef := .record ⟨.requestRecord, hash bytes, bytes.size⟩
    if (named objects command).contains reference &&
        !objects.any (·.1 == objectKey reference) then [.record .requestRecord bytes] else []

/-- Every object that the command or one of its own sources names is one of these sources, one the
root keeps, exactly as it is named, or the audit a row update itself is about to write ⇒ no ticket
leans on another's, its run finds what its analysis saw. -/
def whole (hash : Hash) (root : SealedRoot) (objects : List (ObjectKey × Bytes))
    (command : Value) : Bool :=
  let own : Std.HashSet ObjectKey := objects.foldl (fun keys item => keys.insert item.1) {}
  (named objects command).all fun reference =>
    let key := objectKey reference
    own.contains key || !passing reference && (root.live.find? key).any (·.ref == reference) ||
      match ActiveWork.auditView hash {} [command] key with
      | .bytes bytes => reference == .record ⟨.requestRecord, hash bytes, bytes.size⟩
      | _ => false

/-- One submission, atomic: its sources staged, its command accepted behind the waiting tickets, or
an error + nothing changed. -/
def SessionOf.submit (backend : Backend) (session : SessionOf σ) (sources : List Source)
    (command : Value) : Except Trap (Except Value (SessionOf σ)) := do
  let refused (error : RuntimeError) : Except Trap (Except Value (SessionOf σ)) :=
    return .error (DevRender.runtimeError error)
  if session.state.poisoned then return ← refused (.busy "poisoned")
  -- The driver ends on a command that has no form at all, an owner's store does not.
  if !(DevCommand.schema (textAt command "type")).any (DevCommand.transportShape · command) then
    return ← refused (.semantic .invalid)
  match ← stage backend session.state [] sources with
  | .error error => return .error error
  | .ok (state, objects) =>
  match ← stage backend state objects (owed (ModelIO.World.hash σ) objects command) with
  | .error error => return .error error
  | .ok (state, objects) =>
    let some root := state.root | refused .unavailable
    if !whole (ModelIO.World.hash σ) root objects command then
      return ← refused (.semantic .callerReference)
    let ticket := fixedHex (session.tickets + 1)
    let request := framed "enqueue" [("ticket", .str ticket), ("command", command)]
    match ← step backend state request with
    | .error error => return .error error
    | .ok (state, _) => return .ok {
        state
        carried := session.carried ++ [⟨ticket, objects⟩]
        tickets := session.tickets + 1 }

/-- The wall clock + the monotonic one, as the driver takes them. -/
def SessionOf.clock (backend : Backend) (session : SessionOf σ) (wall monotonic : Nat) :
    Except Trap (SessionOf σ) := do
  match ← step backend session.state (framed "clock" [("clock_ms", .int wall),
      ("monotonic_ms", .int monotonic)]) with
  | .error _ => throw (.capability "session_clock")
  | .ok (state, _) => return { session with state }

/-- `init` or `open`. It may stop before a call, as the two below. -/
def SessionOf.begin (backend : Backend) (session : SessionOf σ) (operation : String)
    (fields : List (String × Value)) : Except Trap (ResponseOf σ) :=
  dispatch backend session.state (framed operation fields)

/-- A run of the longest admitted prefix of the waiting tickets. -/
def SessionOf.run (backend : Backend) (session : SessionOf σ) : Except Trap (ResponseOf σ) :=
  dispatch backend session.state (framed "drain" [])

def SessionOf.close (backend : Backend) (session : SessionOf σ) : Except Trap (ResponseOf σ) :=
  dispatch backend session.state (framed "close" [])

omit [ModelIO.World σ] [ModelOps.Host σ] [Fixtures σ] in
/-- After a run: its answers in the tickets' order, each released with its charge; the settled
tickets' sources go with them. -/
def SessionOf.publish (session : SessionOf σ) :
    Except Trap (SessionOf σ × List (String × Value)) := do
  let settled := session.state.queue.completed.reverse
  if (session.carried.take settled.length).map Carried.ticket ≠ settled.map CompletedTicket.id then
    throw (.capability "session_order")
  let queue ← settled.foldlM (fun queue ticket =>
    match releaseCompletion queue ticket.id with
    | .ok queue => .ok queue
    | .error _ => .error (.capability "session_release")) session.state.queue
  return ({ session with
      state := { session.state with queue }
      carried := session.carried.drop settled.length }.rest,
    settled.map fun ticket => (ticket.id, ticket.result))

end Fvapi.Store.Session
