import Fvapi.Store.Session
import Fvapi.Store.Native
import Init.Data.Queue
import Std.Sync.Mutex
import Std.Time

/-! A store with many callers (contract `docs/contracts/U4B-native.md` R7, R8): one owner task holds
the session, its machine + its descriptors; callers share an inbox + a read cell with it, nothing
else. Every step the owner takes = `Session`'s, every read = `Read`'s. -/
namespace Fvapi.Store

open Fvapi.Json Fvapi.Sys DevRuntime

namespace Engine

structure Settings where
  root : Files.RootPath
  /-- Its tails say when a commit checkpoints; a store of any tail opens (E-A70). -/
  limits : Limits
  filesystem : NamespaceMode := .renameNoReplace
  inboxEntries : Nat
  inboxBytes : Nat

/-- What the engine asks of the machine it runs on. -/
structure Outside where
  perform : Native.Perform
  /-- Milliseconds since 1970. -/
  wall : IO Nat
  monotonic : IO Nat
  /-- Sixteen random bytes. -/
  random : IO (Option Files.Reply)

def Outside.system : IO Outside :=
  return {
    perform := ← Native.system
    wall := return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat
    monotonic := IO.monoMsNow
    random := return (← Files.perform ∅ (.random 16)).1 }

inductive Answer where
  /-- Not taken on: no effect. -/
  | refused (error : Value)
  | cancelled
  /-- What became of the command (V04b), `generation` = the root its run left. -/
  | settled (outcome : Value) (generation : Nat)
  deriving Nonempty

/-- What only a run of its own can tell a command beforehand: its clock, the root it starts on. -/
structure Moment where
  now : Nat
  root : SealedRoot

private inductive Work where
  | command (sources : List Session.Source) (command : Value)
  | alone (build : Moment → Except Value (List Session.Source × Value))

private inductive Stage where
  | waiting | accepted | cancelled | refused

/-- One submission on its way through the inbox. -/
structure Ticket where
  private mk ::
  private work : Work
  private charge : Nat
  private stage : IO.Ref Stage
  private promise : IO.Promise Answer

private def Ticket.move (ticket : Ticket) (target : Stage) : BaseIO Bool :=
  ticket.stage.modifyGet fun
    | .waiting => (true, target)
    | stage => (false, stage)

/-- `none` = the process that would have answered is going down. -/
def Ticket.answer (ticket : Ticket) : Task (Option Answer) := ticket.promise.result?

/-- True: the command never runs. False: it was taken on or refused before, its answer tells. -/
def Ticket.cancel (ticket : Ticket) : BaseIO Bool := do
  let won ← ticket.move .cancelled
  if won then ticket.promise.resolve .cancelled
  return won

private def Ticket.refuse (ticket : Ticket) (error : Value) : BaseIO Unit := do
  if ← ticket.move .refused then ticket.promise.resolve (.refused error)

private structure Inbox where
  entries : Std.Queue Ticket := .empty
  /-- The entries that still wait: these + the one in the owner's hands. -/
  count : Nat := 0
  /-- Their charges. -/
  bytes : Nat := 0
  /-- The charge of the one in the owner's hands. -/
  hand : Option Nat := none
  closing : Bool := false

/-- What the readers share with the owner. -/
private structure Cell where
  root : SealedRoot
  reads : ReadState := {}
  /-- Pins given out. -/
  pins : Nat := 0
  /-- Readers between their first + their last hold of the lock. -/
  active : Nat := 0
  poisoned : Bool := false
  closing : Bool := false

end Engine

structure Engine where
  private mk ::
  private settings : Engine.Settings
  private outside : Engine.Outside
  private instanceId : String
  /-- The latest time it told. -/
  private latest : IO.Ref Nat
  private inbox : Std.Mutex Engine.Inbox
  /-- Something came into the inbox, or it is closing. -/
  private arrived : Std.Condvar
  private cell : Std.Mutex Engine.Cell
  /-- The last active reader left. -/
  private left : Std.Condvar
  /-- The close's error, if it had one. -/
  private closed : IO.Promise (Option Value)

namespace Engine

/-- The store's clock: the wall clock, but never behind an earlier answer or the root it opened,
whose rows would refuse a command from before them. `received_ms` is taken from it. -/
def now (engine : Engine) : IO Nat := do
  let wall ← engine.outside.wall
  engine.latest.modifyGet fun latest => let now := max latest wall; (now, now)

/-- What an entry holds before its analysis: its sources, its command as decoded + itself. -/
def chargeOf (sources : List Session.Source) (command : Value) : Nat :=
  sources.foldl (fun total source => total + source.size + 128)
    (DevBudget.heldValue command + 512)

/-! The owner. -/

/-- The driver's world without its observer: no tape, no reply frame to fit (R11). -/
@[reducible] def host (settings : Settings) : ModelOps.Host Held where
  fresh _ := { persistence := { root := settings.root }, nextInode := 1
               eventLimit := 0, byteLimit := 0, windowLimit := 0 }
  occupied machine := (Held.holder machine "$root").isSome
  paused state pending machine :=
    .ok ⟨ModelOps.pausedState state pending machine, .value .null []⟩
  predict _ _ _ _ _ := .ok (.normal 0)

/-- Neither a refusal nor a failure of the disk: this process no longer knows what it holds. -/
private def broken {α : Type} (name : String) : IO α := do
  IO.eprintln s!"store: broken {name}"
  IO.Process.exit 70

private def sound {α : Type} : Except Trap α → IO α
  | .ok value => return value
  | .error (.capability name) => broken name
  | .error .usage => broken "usage"

section Owner

variable [ModelOps.Host Held] [Fixtures Held]

/-- A step + every call it stops before: the next state + the reply's error. -/
private def performed (outside : Outside) (response : Except Trap Native.Response) :
    IO (Native.State × Option Value) := do
  let response ← sound response
  let (state, reply) ← sound (← Native.completed outside.perform response.state)
  return (state, member (reply.getD response.reply).denote.1 "error")

private def timed (engine : Engine) (backend : Backend) (session : Session.SessionOf Held)
    (now : Nat) : IO (Session.SessionOf Held) := do
  sound (session.clock backend now (← engine.outside.monotonic))

/-- The entry in the owner's hands gives its place up, once. Before its answer is out: whoever has
that answer must not find itself in `health`. -/
private def leave (engine : Engine) : IO Unit :=
  engine.inbox.atomically <| modify fun inbox => match inbox.hand with
    | none => inbox
    | some charge =>
      { inbox with count := inbox.count - 1, bytes := inbox.bytes - charge, hand := none }

/-- One run of what waits, at the session's time. The new root shows before the first answer that
rests on it, a failure before the first answer that tells it. `alone` = the entry in the owner's
hands runs: it keeps its place until its run is over. -/
private def settle (engine : Engine) (backend : Backend) (session : Session.SessionOf Held)
    (waiting : Std.Queue Ticket) (alone : Bool := false) :
    IO (Session.SessionOf Held × Std.Queue Ticket) := do
  let (state, _) ← performed engine.outside (session.run backend)
  let (session, answers) ← sound { session with state }.publish
  if answers.isEmpty then broken "progress"
  let some root := session.state.root | broken "root"
  engine.cell.atomically <| modify fun cell =>
    { cell with root, poisoned := session.state.poisoned }
  if alone then engine.leave
  let mut waiting := waiting
  for (_, outcome) in answers do
    let some (ticket, rest) := waiting.dequeue? | broken "waiting"
    ticket.promise.resolve (.settled outcome root.state.generation)
    waiting := rest
  return (session, waiting)

private def run (engine : Engine) (backend : Backend) (session : Session.SessionOf Held)
    (waiting : Std.Queue Ticket) : IO (Session.SessionOf Held × Std.Queue Ticket) := do
  engine.settle backend (← engine.timed backend session (← engine.now)) waiting

private def refuse (error : RuntimeError) (ticket : Ticket) : BaseIO Unit :=
  ticket.refuse (DevRender.runtimeError error)

/-- The one point that takes an entry on: whoever cancelled it or closed the store before came
first. -/
private def accept (engine : Engine) (ticket : Ticket) : IO Bool := do
  let taken ← engine.inbox.atomically do
    if (← get).closing then return none
    return some (← ticket.move .accepted)
  if taken.isNone then
    engine.leave
    refuse .closed ticket
  return taken.getD false

/-- One submission: its analysis on a provisional session, which stands once it is taken on. -/
private def take (engine : Engine) (backend : Backend) (session : Session.SessionOf Held)
    (waiting : Std.Queue Ticket) (ticket : Ticket) (sources : List Session.Source)
    (command : Value) : IO (Session.SessionOf Held × Std.Queue Ticket) := do
  if let .cancelled ← ticket.stage.get then return (session, waiting)
  match ← sound (session.submit backend sources command) with
  | .error error =>
    engine.leave
    ticket.refuse error
    return (session, waiting)
  | .ok next =>
    if ← engine.accept ticket then return (next, waiting.enqueue ticket)
    return (session, waiting)

/-- E-A81: what came before is settled, then one time + one root for the command's making, its
analysis + its run. -/
private def takeAlone (engine : Engine) (backend : Backend) (session : Session.SessionOf Held)
    (waiting : Std.Queue Ticket) (ticket : Ticket)
    (build : Moment → Except Value (List Session.Source × Value)) :
    IO (Session.SessionOf Held × Std.Queue Ticket) := do
  let mut session := session
  let mut waiting := waiting
  while !session.carried.isEmpty do
    (session, waiting) ← engine.run backend session waiting
  if let .cancelled ← ticket.stage.get then return (session, waiting)
  if session.state.poisoned then
    engine.leave
    refuse (.busy "poisoned") ticket
    return (session, waiting)
  let now ← engine.now
  session ← engine.timed backend session now
  let some root := session.state.root | broken "root"
  match build ⟨now, root⟩ with
  | .error error =>
    engine.leave
    ticket.refuse error
  | .ok (sources, command) =>
    if ticket.charge < chargeOf sources command then
      engine.leave
      refuse (.busy "inbox") ticket
    else
      (session, waiting) ← engine.take backend session waiting ticket sources command
      if !session.carried.isEmpty then
        (session, waiting) ← engine.settle backend session waiting (alone := true)
  return (session, waiting)

private partial def own (engine : Engine) (backend : Backend) (session : Session.SessionOf Held)
    (waiting : Std.Queue Ticket) : IO Unit := do
  -- A ticket that waits goes before new work ⇒ nothing is analyzed ahead of a ready run.
  if !session.carried.isEmpty then
    let (session, waiting) ← engine.run backend session waiting
    own engine backend session waiting
  else
    -- One finite turn: what is there now, no further than the first entry that runs alone; later
    -- arrivals wait for the next.
    let turn ← engine.inbox.atomicallyOnce engine.arrived
      (do let inbox ← get; return inbox.closing || inbox.count != 0)
      (do let inbox ← get; return if inbox.closing then none else some inbox.count)
    match turn with
    | some count =>
      let mut session := session
      let mut waiting := waiting
      for _ in [0:min count engine.settings.limits.batchCommands] do
        let next ← engine.inbox.atomically <| modifyGet fun inbox =>
          match if inbox.closing then none else inbox.entries.dequeue? with
          | some (ticket, entries) =>
            (some ticket, { inbox with entries, hand := some ticket.charge })
          | none => (none, inbox)
        let some ticket := next | break
        (session, waiting) ← match ticket.work with
          | .command sources command =>
            engine.take backend session waiting ticket sources command
          | .alone build => engine.takeAlone backend session waiting ticket build
        engine.leave
        if let .alone _ := ticket.work then break
      own engine backend session waiting
    | none =>
      let rest ← engine.inbox.atomically <| modifyGet fun inbox =>
        (inbox.entries, { closing := true : Inbox })
      for ticket in rest.toArray do refuse .closed ticket
      engine.cell.atomicallyOnce engine.left (return (← get).active = 0)
        (modify fun cell => { cell with reads := {} })
      let (_, error) ← performed engine.outside (session.close backend)
      engine.closed.resolve error

end Owner

/-! Its life. -/

def config (settings : Settings) (limits : Limits) (wall : Nat) : DevConfig.Config :=
  { clock := wall
    monotonic := 0
    ids := []
    cursors := []
    temporaries := []
    instances := []
    allow := true
    limits
    filesystem := settings.filesystem
    observationEvents := 0
    observationBytes := 0
    observationWindows := 0 }

private def begin [ModelOps.Host Held] [Fixtures Held] (settings : Settings) (outside : Outside)
    (operation : String) (fields : List (String × Value)) (limits : Limits) :
    IO (Except Value Engine) := do
  let backend := Backend.native settings.root
  let wall ← outside.wall
  let session : Session.SessionOf Held :=
    { state := { config := some (config settings limits wall) } }
  let (state, error) ← performed outside (session.begin backend operation fields)
  if let some error := error then return .error error
  let session := { session with state := { state with
    config := some (config settings settings.limits wall) } }.rest
  let some root := session.state.root | broken "root"
  let engine : Engine := {
    settings, outside
    instanceId := state.instanceId
    latest := ← IO.mkRef (max wall root.created)
    inbox := ← Std.Mutex.new ({} : Inbox)
    arrived := ← Std.Condvar.new
    cell := ← Std.Mutex.new ({ root } : Cell)
    left := ← Std.Condvar.new
    closed := ← IO.Promise.new }
  let _ ← IO.asTask (prio := .dedicated) do
    try own engine backend session .empty
    catch error => broken (toString error)
  return .ok engine

private def start (settings : Settings) (outside : Outside) (operation : String)
    (fields : List (String × Value)) (limits : Limits) : IO (Except Value Engine) :=
  letI := host settings
  letI := Native.fixtures {}
  -- One drain settles at most 1,024 tickets (E-A60) ⇒ a larger batch would be split there.
  if settings.limits.Valid ∧ settings.limits.batchCommands ≤ 1024 then
    begin settings outside operation fields limits
  else return .error (DevRender.runtimeError (.semantic .invalid))

/-- A new store. -/
def init (settings : Settings) (store founder : String) (outside : Outside) :
    IO (Except Value Engine) :=
  start settings outside "init" [("store_id", .str store), ("founder", .str founder)]
    settings.limits

def open' (settings : Settings) (outside : Outside) : IO (Except Value Engine) :=
  start settings outside "open" []
    { settings.limits with tailOperations := maxNumber, tailBytes := maxNumber }

/-- No new work from here on: what was taken on is settled, the readers inside finish, then the
descriptors go. The error of the last calls, if there was one. A process whose `main` returns before
waits for the owner for ever. -/
def close (engine : Engine) : IO (Option Value) := do
  -- One step for all: nobody is refused here + let in there, no reader enters behind the owner.
  engine.inbox.atomically do
    modify fun inbox => { inbox with closing := true }
    engine.cell.atomically <| modify fun cell => { cell with closing := true }
  engine.arrived.notifyAll
  return (← IO.wait engine.closed.result?).getD none

/-! Submissions. -/

private def enqueue (engine : Engine) (work : Work) (charge : Nat) :
    IO (Except RuntimeError Ticket) := do
  let ticket : Ticket := {
    work, charge
    stage := ← IO.mkRef .waiting
    promise := ← IO.Promise.new }
  let poisoned ← engine.cell.atomically do return (← get).poisoned
  let refused ← engine.inbox.atomically do
    let inbox ← get
    if inbox.closing then return some RuntimeError.closed
    if poisoned then return some (.busy "poisoned")
    if engine.settings.inboxEntries ≤ inbox.count ||
        engine.settings.inboxBytes < inbox.bytes + charge then return some (.busy "inbox")
    set { inbox with
      entries := inbox.entries.enqueue ticket
      count := inbox.count + 1
      bytes := inbox.bytes + charge }
    return none
  if let some error := refused then return .error error
  engine.arrived.notifyOne
  return .ok ticket

/-- Taken into the inbox, or refused at once: closed, poisoned, no room. The answer comes through
the ticket. -/
def submit (engine : Engine) (sources : List Session.Source) (command : Value) :
    IO (Except RuntimeError Ticket) :=
  engine.enqueue (.command sources command) (chargeOf sources command)

/-- A command with a run of its own, for one that names what only its run decides (C06: the time of
an admission, the generation its evidence comes in). The owner has `build` make it once everything
before it is settled ⇒ `build` is short. Its error = the answer. `charge` = at least the `chargeOf`
of what it makes. -/
def submitAlone (engine : Engine) (charge : Nat)
    (build : Moment → Except Value (List Session.Source × Value)) :
    IO (Except RuntimeError Ticket) :=
  engine.enqueue (.alone build) charge

/-! Reads. -/

/-- Evaluated here: a pure `f ()` left to the compiler could move behind the lock that follows. -/
@[noinline] private def compute {α : Type} (f : Unit → α) : BaseIO α := return f ()

/-- `expire`, which compares every collection with every cursor, only where one has expired. -/
private def _root_.Fvapi.Store.ReadState.at (reads : ReadState) (now : Nat) : ReadState :=
  if reads.cursors.all (now < ·.expires) then reads else reads.expire now

/-- A reader's first hold of the lock: `f` over the live cursors, one active reader more. -/
private def enter {α : Type} (engine : Engine) (underPoison : Bool)
    (f : Cell → Nat → Except RuntimeError (Cell × α)) : IO (Except RuntimeError α) := do
  let now ← engine.outside.monotonic
  engine.cell.atomically do
    let cell ← get
    if cell.closing then return .error .closed
    if cell.poisoned && !underPoison then return .error .unavailable
    let cell := { cell with reads := cell.reads.at now }
    match f cell now with
    | .error error => set cell; return .error error
    | .ok (cell, value) => set { cell with active := cell.active + 1 }; return .ok value

private def Cell.leave (cell : Cell) (pin : Option String) : Cell :=
  { cell with
    active := cell.active - 1
    reads := match pin with | some id => cell.reads.drop id | none => cell.reads }

/-- What a reader does between its first hold + its last, which gives its pin back. -/
private def inside {α : Type} (engine : Engine) (pin : Option String) (act : IO α) : IO α := do
  try act finally
    engine.cell.atomically <| modify (·.leave pin)
    engine.left.notifyAll

private def view (engine : Engine) : IO (Except RuntimeError ReadPin) :=
  engine.enter false fun cell _ => do
    let id := fixedHex (cell.pins + 1)
    let reads ← bindPin engine.settings.limits cell.reads engine.instanceId id cell.root
    let pin ← readPin reads id
    return ({ cell with reads, pins := cell.pins + 1 }, pin)

/-- `f` over the newest root, whatever commits meanwhile; `f` waits for nobody. -/
def withView {α : Type} (engine : Engine) (f : ReadPin → α) : IO (Except RuntimeError α) := do
  match ← engine.view with
  | .error error => return .error error
  | .ok pin => engine.inside (some pin.id) do return .ok (← compute fun _ => f pin)

structure Query where
  caller : String
  collection : String
  filter : Value
  limit : Nat
  budget : Nat

private def candidate (engine : Engine) : IO (Option String) := do
  let reply ← try engine.outside.random catch _ => pure none
  match reply with
  | some (.bytes bytes) => return if bytes.size = 16 then some (Fvapi.Hash.hex bytes) else none
  | _ => return none

/-- What a chosen page makes of the cell: a first page's collection takes its number, a page with
more behind it its cursor, beside the one it continues: the first of the candidates `drawn` that no
live cursor has. `none`: all that is missing is one more. -/
private def Cell.place (cell : Cell) (limits : Limits) (continued : Option String)
    (bound : BoundCollection) (position : Nat) (selected : Page) (retained now : Nat)
    (drawn : List String) : Except RuntimeError (Option (Cell × Value)) := do
  if cell.closing then throw .closed
  let reads := cell.reads
  let (reads, bound) ← if continued.isSome then pure (reads, bound) else
    match counter reads.lastCollection 1 with
    | .error _ => throw (.semantic (.overflow "collection_id"))
    | .ok number => pure ({ reads with lastCollection := number }, { bound with
        context := { bound.context with collectionId := fixedHex number } })
  let some next := selected.next |
    return some ({ cell with reads }, cursorPageValue bound position selected.items none)
  -- One step at one time: the cursor it continues may have expired since, its handle drawn again.
  if let some held := continued then
    let .valid found := cursor reads.cursors now held bound.context | throw (.semantic .invalid)
    if found ≠ position then throw (.semantic .invalid)
  reads.room limits bound next now retained
  let some handle := drawn.find? fun handle => !reads.cursors.any (·.handle == handle) |
    return none
  let reads ← reads.install limits bound next now retained handle
  return some ({ cell with reads }, cursorPageValue bound position selected.items (some handle))

/-- A chosen page's last holds of the lock: nothing is drawn for a page that finds no room, nothing
under the lock. The hold that answers decides over all that was drawn; what it does not use, another
reader having taken the room for example, is thrown away. -/
private def place (engine : Engine) (continued : Option String) (bound : BoundCollection)
    (position : Nat) (selected : Page) (retained : Nat) : IO (Except RuntimeError Value) := do
  let mut drawn := []
  for _ in [0:9] do
    let now ← engine.outside.monotonic
    let placed ← engine.cell.atomically do
      modify fun cell => { cell with reads := cell.reads.at now }
      match (← get).place engine.settings.limits continued bound position selected retained now
        drawn with
      | .error error => return some (.error error)
      | .ok none => return none
      | .ok (some (cell, value)) => set cell; return some (.ok value)
    if let some placed := placed then return placed
    if drawn.length < 8 then
      let some handle ← engine.candidate | return .error (.semantic .entropyUnavailable)
      drawn := drawn ++ [handle]
  return .error (.semantic .collisionExhausted)

/-- The first page of a collection over the newest root. `position` = where a collection without
cursors is read from (`changes` has its own filter for that); `owner` = the stored members of a
match collection. -/
def page (engine : Engine) (query : Query) (position : Nat := 0) (owner : Option BlobRef := none) :
    IO (Except RuntimeError Value) := do
  let limits := engine.settings.limits
  let purpose := purposeOfCollection query.collection
  let misplaced := position ≠ 0 && (purpose.isSome || query.collection == "changes") ||
    owner.isSome && !["other_matches", "key_matches"].contains query.collection
  let some purpose := purpose |
    let read ← engine.withView fun pin =>
      if misplaced then .error (.semantic .invalid) else
      (firstPageTrace limits {} pin pin.root.data query.caller query.collection query.filter owner
        position query.limit query.budget 0 []).map (·.2.1) |>.mapError PageFailure.error
    return read.bind id
  match ← engine.view with
  | .error error => return .error error
  | .ok pin => engine.inside (some pin.id) do
    let chosen : Except RuntimeError (BoundCollection × Page × Nat) ← compute fun _ => do
      if misplaced then throw (.semantic .invalid)
      let items ← readCollection pin.root pin.root.data query.caller query.collection query.filter
        owner
      let bound := pin.bound query.caller purpose query.filter items 1
      let selected ← bound.page 0 query.limit query.budget
      return (bound, selected, if selected.next.isSome then bound.retained else 0)
    match chosen with
    | .error error => return .error error
    | .ok (bound, selected, retained) => engine.place none bound 0 selected retained

/-- The page `cursor` stands for, over the root its first page was read from. -/
def continuePage (engine : Engine) (cursor : String) (query : Query) :
    IO (Except RuntimeError Value) := do
  let found ← engine.enter true fun cell now => do
    let found ← cell.reads.resume engine.instanceId cursor query.caller query.collection
      query.filter none now
    return (cell, found)
  match found with
  | .error error => return .error error
  | .ok (bound, position) => engine.inside none do
    let chosen ← compute fun _ => do
      let selected ← bound.page position query.limit query.budget
      return (selected, if selected.next.isSome then bound.retained else 0)
    match chosen with
    | .error error => return .error error
    | .ok (selected, retained) =>
      -- With nothing behind it the page stood at the first hold.
      if selected.next.isNone then
        return .ok (cursorPageValue bound position selected.items none)
      engine.place (some cursor) bound position selected retained

structure Health where
  generation : Nat
  poisoned : Bool
  closing : Bool
  /-- Submissions neither taken on nor refused yet. -/
  waiting : Nat
  readers : Nat
  cursors : Nat
  /-- What the root reaches. -/
  objects : Nat
  bytes : Nat
  /-- The objects kept in memory for it: `objects`, or superseded ones stay. -/
  held : Nat
  deriving Repr

def health (engine : Engine) : IO Health := do
  let waiting ← engine.inbox.atomically do return (← get).count
  engine.cell.atomically do
    let cell ← get
    return { generation := cell.root.state.generation, poisoned := cell.poisoned
             closing := cell.closing, waiting, readers := cell.active
             cursors := cell.reads.cursors.length
             objects := cell.root.live.objects, bytes := cell.root.live.bytes
             held := cell.root.data.objectCount }

end Engine
end Fvapi.Store
