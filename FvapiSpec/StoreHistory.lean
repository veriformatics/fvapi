import Fvapi.Store.Engine
import FvapiRef.Store.NativeCalls
import FvapiSpec.Store.Formats
import FvapiSpec.StoreConduct
import FvapiSpec.StoreRecovery

/-! What a store on a disk lives through (contract `docs/contracts/U4B-native.md` § 4, O3–O6, O8).
One process after the other has it in hand + does with it what the owner in
`Fvapi/Store/Engine.lean` does, by the same functions; the kernel answers each call as the reviewed
`StoreNative.after` lets it; at any moment, inside a call too, the process may end or the power
fail. Beside the machine the world keeps what was promised so far (`record`) + what every run came
to (`adoptions`, `past`). `FvapiSelf/StoreNative.lean` = what is claimed about every such history.

Left out: a second process beside the first (`flock` keeps it out: K03, assumed); the tasks that
bring submissions + reads, the inbox + the read cell between them and the owner (no function of
theirs reaches the kernel; tested: contract § 5); what a command decides (O7, O9: claims of their
own). -/
namespace FvapiSpec.StoreHistory

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime
open FvapiSpec.Store (Acknowledgments)
open FvapiSpec.StoreNative FvapiSpec.StoreModel
open FvapiRef.Store.NativeCalls (callOf replyOf)

/-- What the owner does that may call the kernel; `wall` = the clock its process starts with. -/
inductive Operation where
  | creates (wall : Nat) (store founder : String)
  | opens (wall : Nat)
  | drains
  | closes

/-- The clock that a process starts with, in milliseconds; from then on it goes by its ticks. -/
def Operation.clock : Operation → Nat
  | .creates wall _ _ | .opens wall => wall
  | .drains | .closes => 0

/-- One operation from its first call to its last. -/
structure Run where
  operation : Operation
  state : Native.State
  /-- The calls it has made with their answers, the last one first. -/
  heard : List (Call × Reply) := []

/-- What a process finds as it starts. -/
structure Met where
  image : Store.Image
  record : Acknowledgments
  /-- No process before it had started after a barrier had failed. -/
  trusted : Bool

/-- A process that has the store in hand, or is about to. -/
structure Process where
  settings : Engine.Settings
  met : Met
  session : Session.SessionOf Held
  /-- The run that waits for a call's answer; `none` = at rest. -/
  run : Option Run := none

/-- A store taken in hand: by an init or an open, over which file system, with which state. -/
structure Adoption where
  operation : Operation
  met : Met
  image : Store.Image
  state : Store.State

/-- A run that is over. -/
structure Ended where
  operation : Operation
  heard : List (Call × Reply)
  /-- An error told by an init, an open or a close; a drain that leaves the store poisoned. -/
  failed : Bool
  /-- A drain's, by their tickets. -/
  answers : List (String × Value) := []

structure World where
  /-- The file system as the history began. -/
  first : Store.Image
  kernel : Kernel
  process : Option Process := none
  /-- What callers + readers were told, what a power loss may add to it. -/
  record : Acknowledgments := ⟨false, [], none, none⟩
  /-- No process has started after a barrier had failed: on such a medium a success says nothing
  (S08, K08). -/
  trusted : Bool := true
  adoptions : List Adoption := []
  /-- The runs that are over, the last one first. -/
  past : List Ended := []

/-! The owner's steps, for any digest (`Held.world`; the shipped one is SHA-256). -/

section Owner

variable (hash : Fvapi.Store.Hash)

/-- A process as it starts, with its settings + nothing else (`Engine.init`, `Engine.open'`). -/
def World.born (w : World) (settings : Engine.Settings) (operation : Operation) : Option Process :=
  let process (limits : Limits) (wall : Nat) : Process :=
    { settings
      met := ⟨w.kernel.disk.live, w.record, w.trusted⟩
      session := { state := { config := some (Engine.config settings limits wall) } } }
  match operation with
  | .creates wall _ _ => some (process settings.limits wall)
  | .opens wall => some (process
      { settings.limits with tailOperations := maxNumber, tailBytes := maxNumber } wall)
  | .drains | .closes => none

/-- The operation handed to the driver, up to its first call. -/
def Process.does (p : Process) (operation : Operation) : Except Trap Native.Response :=
  letI := Held.world hash
  letI := Engine.host p.settings
  letI := Engine.fixtures
  let backend := Backend.native p.settings.root
  match operation with
  | .creates _ store founder => p.session.begin backend "init"
      [("store_id", .str store), ("founder", .str founder)]
  | .opens _ => p.session.begin backend "open" []
  | .drains => p.session.run backend
  | .closes => p.session.close backend

/-- The libc call that a stopped run waits for. -/
def Run.waits (run : Run) : Except Trap (Option (Native.State × Native.Waiting)) :=
  letI := Held.world hash
  Native.waiting run.state

/-- The run with that call's answer, up to its next call. -/
def Process.hears (p : Process) (state : Native.State) (waiting : Native.Waiting)
    (reply : Fvapi.Sys.Files.Reply) : Except Trap Native.Response :=
  letI := Held.world hash
  letI := Engine.host p.settings
  letI := Engine.fixtures
  Native.answered state waiting reply

def Process.submits (p : Process) (sources : List Session.Source) (command : Value) :
    Except Trap (Except Value (Session.SessionOf Held)) :=
  letI := Held.world hash
  letI := Engine.host p.settings
  letI := Engine.fixtures
  p.session.submit (Backend.native p.settings.root) sources command

def Process.ticks (p : Process) (wall monotonic : Nat) :
    Except Trap (Session.SessionOf Held) :=
  letI := Held.world hash
  letI := Engine.host p.settings
  letI := Engine.fixtures
  p.session.clock (Backend.native p.settings.root) wall monotonic

end Owner

/-! What becomes of the world. -/

/-- The process is gone, the kernel + the disk stay. -/
def World.dead (w : World) : World := { w with kernel := ended w.kernel, process := none }

/-- The root that a run is to install, its evaluation over. -/
def Run.target (run : Run) : Option SealedRoot := run.state.pending.bind fun run => run.target.root

/-- The state that an init or a drain is to leave; an init's is the empty store it was asked for. -/
def Run.leaves (run : Run) : Option Store.State := match run.operation with
  | .creates _ store founder => some { store, generation := 0, counters := {}, founder }
  | .drains => run.target.map fun root => toState root.state
  | .opens _ | .closes => none

/-- No power loss takes a name of the store's directory back, its CURRENT holds these bytes. -/
def anchored (p : Store.Persistence) (current : Fvapi.Store.Bytes) : Bool :=
  (p.directories.all fun window => window.directory != p.root || window.pending.isEmpty) &&
    decide (content p.live p.root ["CURRENT"] = .bytes (toBytes current))

/-- The files below the directory `store` hold this root, byte for byte: its CURRENT + every object
that its generation leads to. -/
def OnDisk (image : Store.Image) (store : Nat) (root : SealedRoot) : Prop :=
  content image store ["CURRENT"] = .bytes (toBytes root.current) ∧
  ∀ reference, Store.Reachable (Store.Formats.Convert.world root.data.world)
      [Store.Formats.Convert.object (.record root.reference)] reference →
    ∃ bytes,
      root.data.observe (Store.Formats.Convert.keyBack (Store.objectKey reference)) = .bytes bytes ∧
      content image store (keyComponents (Store.objectKey reference)) = .bytes (toBytes bytes)

/-- What a call that is done, heard or not, adds to the record. From the one on that gives a file
the name CURRENT, a power loss may leave what that file selects (`begun`). Once a barrier holds the
name, it will (`durable`), in a store that has answered before: until an init has answered, the name
of the store's own directory may still go. -/
def Run.notes (run : Run) (call : Call) (disk : Store.Persistence) (record : Acknowledgments) :
    Acknowledgments :=
  match run.leaves, run.target with
  | some next, some root =>
    if selects call || run.heard.any fun call => selects call.1 then
      let record := begun record next
      if record.initialized && anchored disk root.current then durable record else record
    else record
  | _, _ => record

def World.called (w : World) (run : Run) (call : Call) (kernel : Kernel) : World :=
  { w with kernel, record := run.notes call kernel.disk w.record }

/-- A batch's run is over. Its root is what readers see from now on, so it counts as durable. Its
answers go out: one that tells no error acknowledges the batch, as does every end without a failure
of the store. -/
def told (session : Session.SessionOf Held) (answers : List (String × Value))
    (record : Acknowledgments) : Acknowledgments :=
  let record := { record with
    lastDurableBarrier := session.state.root.map fun root => toState root.state }
  if session.state.poisoned && answers.all fun answer => (member answer.2 "error").isSome then
    record
  else acknowledged record

/-- What a run's response makes of the world: the run waits for its next call, or it is over + the
engine goes on (`Engine.begin`; `settle`; the end of `own`). -/
def World.goes (w : World) (p : Process) (run : Run) (response : Native.Response) : World :=
  let state := response.state
  let failed := response.reply.error?.isSome
  let past (failed : Bool) (answers : List (String × Value) := []) : List Ended :=
    ⟨run.operation, run.heard, failed, answers⟩ :: w.past
  if state.pending.isSome then { w with process := some { p with run := some { run with state } } }
  else match run.operation with
  | .creates wall _ _ | .opens wall =>
    if failed then { w with process := none, past := past true } else
    match state.root with
    | none => w.dead
    | some root =>
      let state := { state with
        config := some (Engine.config p.settings p.settings.limits wall) }
      { w with
        process := some { p with session := { p.session with state }.rest, run := none }
        record := adoptedAt w.record (toState root.state)
        adoptions := ⟨run.operation, p.met, w.kernel.disk.live, toState root.state⟩ :: w.adoptions
        past := past false }
  | .drains =>
    match { p.session with state }.publish with
    | .error _ => w.dead
    | .ok (session, answers) => { w with
        process := some { p with session, run := none }
        record := told session answers w.record
        past := past session.state.poisoned answers }
  | .closes => { w with process := none, past := past failed }

/-- An operation's first response. -/
def World.begins (w : World) (p : Process) (operation : Operation) (response : Native.Response) :
    World := w.goes p ⟨operation, response.state, []⟩ response

/-- That of a process's first operation. -/
def World.starts (w : World) (p : Process) (operation : Operation) (response : Native.Response) :
    World := { w with trusted := w.trusted && w.kernel.honest }.begins p operation response

/-- One step of a history. A trap ends the process (`Engine.broken`): `dies`, `diesInside`. -/
inductive Step (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) : World → World → Prop
  /-- A process takes the store in hand, under settings of its own (`Engine.start`), at a time that
  the store can write down (up to the year 287396). -/
  | starts {w : World} {settings : Engine.Settings} {operation : Operation} {p : Process}
      {response : Native.Response} : w.process = none → settings.root = root →
      settings.limits.Valid → settings.limits.batchCommands ≤ 1024 → operation.clock ≤ maxNumber →
      w.born settings operation = some p → p.does hash operation = .ok response →
      Step hash root w (w.starts p operation response)
  /-- A submission is taken on; a refused one changes nothing. -/
  | submits {w : World} {p : Process} {sources : List Session.Source} {command : Value}
      {session : Session.SessionOf Held} : w.process = some p → p.run = none →
      p.submits hash sources command = .ok (.ok session) →
      Step hash root w { w with process := some { p with session } }
  | ticks {w : World} {p : Process} {wall monotonic : Nat} {session : Session.SessionOf Held} :
      w.process = some p → p.run = none → p.ticks hash wall monotonic = .ok session →
      Step hash root w { w with process := some { p with session } }
  /-- What waits is run. -/
  | drains {w : World} {p : Process} {response : Native.Response} : w.process = some p →
      p.run = none → p.does hash .drains = .ok response →
      Step hash root w (w.begins p .drains response)
  /-- The owner closes once nothing waits. -/
  | closes {w : World} {p : Process} {response : Native.Response} : w.process = some p →
      p.run = none → p.session.carried = [] → p.does hash .closes = .ok response →
      Step hash root w (w.begins p .closes response)
  /-- The kernel answers the call that a run waits for, the run goes on. -/
  | hears {w : World} {p : Process} {run : Run} {stopped : Native.State}
      {waiting : Native.Waiting} {reply : Fvapi.Sys.Files.Reply} {kernel : Kernel}
      {response : Native.Response} : w.process = some p → p.run = some run →
      run.waits hash = .ok (some (stopped, waiting)) →
      kernel ∈ after w.kernel (callOf waiting.request) (replyOf reply) →
      p.hears hash stopped waiting reply = .ok response →
      Step hash root w ((w.called run (callOf waiting.request) kernel).goes p
        { run with heard := (callOf waiting.request, replyOf reply) :: run.heard } response)
  /-- The process ends between two calls. -/
  | dies {w : World} : Step hash root w w.dead
  /-- It ends inside a call: that is done, wholly or in part, its answer never heard. -/
  | diesInside {w : World} {p : Process} {run : Run} {stopped : Native.State}
      {waiting : Native.Waiting} {reply : Fvapi.Sys.Files.Reply} {kernel : Kernel} :
      w.process = some p → p.run = some run → run.waits hash = .ok (some (stopped, waiting)) →
      kernel ∈ after w.kernel (callOf waiting.request) (replyOf reply) →
      Step hash root w (w.called run (callOf waiting.request) kernel).dead
  | powerLoss {w : World} {kernel : Kernel} : PowerLoss w.kernel kernel →
      Step hash root w { w with kernel, process := none }

/-! Where histories start: any file system, whatever stands under the store's name. -/

/-- A file system as far as a store is concerned: a trusted parent directory + what lies below it ⇒
no name in it leads back. `next` = past every number. -/
structure Tree (parent next : Nat) (image : Store.Image) : Prop where
  distinct : Distinct image
  folder : ∃ node, image.inode parent = some node ∧ node.kind = .directory
  below : ∀ binding ∈ image.bindings, binding.inode ≠ parent
  within : ∀ binding ∈ image.bindings, ∃ node, image.inode binding.parent = some node ∧
    node.kind = .directory
  inodes : ∀ node ∈ image.inodes, node.id < next
  names : ∀ binding ∈ image.bindings, binding.inode < next

/-- A machine that has started over `image`. The store's directory = what its name leads to; where
it leads nowhere, a number that nothing has. -/
def booted (name : String) (parent next : Nat) (image : Store.Image) : World :=
  { first := image
    kernel := started parent ((image.binding parent name).getD next) (next + 1) image }

/-- Every world that the store below `root` may come to. -/
inductive Reachable (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) : World → Prop
  | first {parent next : Nat} {image : Store.Image} : Tree parent next image →
      Reachable hash root (booted root.name parent next image)
  | step {w next : World} : Reachable hash root w → Step hash root w next →
      Reachable hash root next

/-! Runs on a machine whose storage works. -/

/-- Such a machine has an answer to the call that the run waits for, and whatever it answers
(`Healthy`), the run goes on, comes to an end, and then the world is `good`. -/
inductive Ends (hash : Fvapi.Store.Hash) (good : World → Prop) : World → Prop
  | over {w : World} : good w → Ends hash good w
  | call {w : World} {p : Process} {run : Run} {stopped : Native.State}
      {waiting : Native.Waiting} : w.process = some p → p.run = some run →
      run.waits hash = .ok (some (stopped, waiting)) →
      (∃ reply, ∃ kernel ∈ after w.kernel (callOf waiting.request) (replyOf reply),
        Healthy w.kernel (callOf waiting.request) (replyOf reply)) →
      (∀ reply, ∀ kernel ∈ after w.kernel (callOf waiting.request) (replyOf reply),
        Healthy w.kernel (callOf waiting.request) (replyOf reply) →
          ∃ response, p.hears hash stopped waiting reply = .ok response) →
      (∀ reply, ∀ kernel ∈ after w.kernel (callOf waiting.request) (replyOf reply),
        Healthy w.kernel (callOf waiting.request) (replyOf reply) →
          ∀ response, p.hears hash stopped waiting reply = .ok response →
            Ends hash good ((w.called run (callOf waiting.request) kernel).goes p
              { run with heard := (callOf waiting.request, replyOf reply) :: run.heard }
                response)) → Ends hash good w

/-- A process has the store in hand, no run waits, its state is a `good` one. -/
def Rests (good : FvapiSpec.Store.State → Prop) (w : World) : Prop :=
  ∃ p sealed, w.process = some p ∧ p.run = none ∧ p.session.state.root = some sealed ∧
    good (toState sealed.state)

/-- A process that starts with this operation gets there. -/
def Takes (hash : Fvapi.Store.Hash) (w : World) (settings : Engine.Settings)
    (operation : Operation) (good : FvapiSpec.Store.State → Prop) : Prop :=
  ∃ p response, w.born settings operation = some p ∧ p.does hash operation = .ok response ∧
    Ends hash (Rests good) (w.starts p operation response)

/-- The limits that a store opens with: those of the settings, but a tail of any length (E-A70). -/
def readable (limits : Fvapi.Store.Limits) : FvapiSpec.Store.Limits :=
  { toLimits limits with
    tailOperations := FvapiSpec.Store.maxNumber, tailBytes := FvapiSpec.Store.maxNumber }

end FvapiSpec.StoreHistory
