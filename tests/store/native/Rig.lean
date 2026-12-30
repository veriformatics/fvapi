import Fvapi.Store.Dev
import Fvapi.Store.Engine
import tests.store.native.Commands

/-! What the harnesses share that run the engine in a test's hand: the machine, a clock + candidates
that the test decides, how to submit, expect, read + end. -/
namespace tests.store.native.Engine

open Fvapi.Json Fvapi.Sys Fvapi.Store

def check (what : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError what)

def must {ε α : Type} (what : String) : Except ε α → IO α
  | .ok value => return value
  | .error _ => throw (IO.userError what)

def shown (value : Value) : String := String.fromUTF8! (Fvapi.Json.print value)

/-! The machine. -/

inductive Event where
  /-- The owner took the time: a run begins. -/
  | clock (wall : Nat)
  | drawn (candidate : String)
  | call
  /-- CURRENT names the new root. -/
  | selected

/-- What the kernel does with call `index` of run `run`: `none` = its work. -/
abbrev Kernel := (run index : Nat) → Files.Call → IO (Option Files.Reply)

structure Rig where
  root : Files.RootPath
  outside : Engine.Outside
  /-- The latest first. -/
  events : IO.Ref (List Event)
  kernel : IO.Ref Kernel
  /-- Run, calls of it so far. -/
  at_ : IO.Ref (Nat × Nat)
  /-- Called as a run begins. -/
  begins : IO.Ref (IO Unit)
  /-- The wall clock at the `n`-th question for it. -/
  wall : IO.Ref (Nat → Nat)
  monotonic : IO.Ref Nat
  /-- Called at each question for the monotonic time. -/
  asks : IO.Ref (IO Unit)
  /-- The candidate of a cursor. -/
  handles : IO.Ref (IO (Option Files.Reply))

/-- `n` in `count` bytes, the last one the lowest. -/
def wide (n count : Nat) : ByteArray :=
  ⟨((List.range count).reverse.map fun place => UInt8.ofNat (n / 256 ^ place)).toArray⟩

/-- The candidate of the `n`-th cursor. -/
def handle (n : Nat) : ByteArray := wide (0xcc * 256 ^ 15 + n) 16

def Rig.new (root : Files.RootPath) (first : Nat := 1) : IO Rig := do
  let system ← Engine.Outside.system
  let events ← IO.mkRef ([] : List Event)
  let kernel ← IO.mkRef (fun _ _ _ => return none : Kernel)
  let at_ ← IO.mkRef (0, 0)
  let begins ← IO.mkRef (return : IO Unit)
  let wall ← IO.mkRef fun n => 1700000000000 + first % 256 + n
  let monotonic ← IO.mkRef 0
  let asks ← IO.mkRef (return : IO Unit)
  let drawn ← IO.mkRef first
  let cursors ← IO.mkRef 0
  let handles ← IO.mkRef (do
    let n ← cursors.modifyGet fun n => (n, n + 1)
    return some (.bytes (handle n)) : IO (Option Files.Reply))
  let note (event : Event) : IO Unit := events.modify (event :: ·)
  let outside : Engine.Outside := {
    perform := fun call => do
      let (run, index) ← at_.get
      match call with
      | .random count =>
        if let some reply ← (← kernel.get) run index call then return some reply
        let bytes := wide (← drawn.modifyGet fun n => (n, n + 1)) count
        note (.drawn (Fvapi.Hash.hex bytes))
        return some (.bytes bytes)
      | _ =>
        note .call
        at_.set (run, index + 1)
        if let some reply ← (← kernel.get) run index call then return some reply
        let reply ← system.perform call
        if let .replace .. := call then if let some .done := reply then note .selected
        return reply
    wall := do
      let (run, _) ← at_.get
      at_.set (run + 1, 0)
      (← begins.get)
      let now := (← wall.get) run
      note (.clock now)
      return now
    monotonic := do
      (← asks.get)
      monotonic.get
    random := do (← handles.get) }
  return { root, outside, events, kernel, at_, begins, wall, monotonic, asks, handles }

/-- Whoever calls `action` from now on stands still first: somebody does, they may go on. -/
def stopped {α : Type} (action : IO.Ref (IO α)) : IO (Task (Option Unit) × IO Unit) := do
  let usual ← action.get
  let reached ← IO.Promise.new (α := Unit)
  let go ← IO.Promise.new (α := Unit)
  action.set do
    reached.resolve ()
    let _ ← IO.wait go.result?
    usual
  return (reached.result?, go.resolve ())

/-- The owner stands still in the kernel, at the next call `holds` picks, until the action runs. -/
def Rig.hold (rig : Rig) (holds : Files.Call → Bool) : IO (Task (Option Unit) × IO Unit) := do
  let reached ← IO.Promise.new (α := Unit)
  let go ← IO.Promise.new (α := Unit)
  let armed ← IO.mkRef true
  rig.kernel.set fun _ _ call => do
    if holds call then
      if ← armed.swap false then
        reached.resolve ()
        let _ ← IO.wait go.result?
    return none
  return (reached.result?, go.resolve ())

def writes : Files.Call → Bool
  | .write .. => true
  | _ => false

structure Run where
  wall : Nat
  /-- Before the first call on a file. -/
  drawn : List String := []
  begun : Bool := false
  selected : Bool := false

def runsOf (events : List Event) : List Run :=
  (events.reverse.foldl (init := []) fun runs event => match event, runs with
    | .clock wall, runs => { wall } :: runs
    | .drawn candidate, run :: rest =>
      (if run.begun then run else { run with drawn := run.drawn ++ [candidate] }) :: rest
    | .call, run :: rest => { run with begun := true } :: rest
    | .selected, run :: rest => { run with selected := true } :: rest
    | _, [] => []).reverse

/-! The engine. -/

def limits : Limits := {
  queueCommands := 256, queueRetainedBytes := 268435456, queueReplyBytes := 268435456
  batchCommands := 64, batchRetainedBytes := 67108864
  cursorHandles := 64, cursorBytes := 268435456, pinnedBytes := maxNumber
  replyBytes := 268435456, tailOperations := 1024, tailBytes := 16777216, cursorLifetime := 60000 }

def settings (rig : Rig) (limits : Limits := limits) : Engine.Settings :=
  { root := rig.root, limits, inboxEntries := 4096, inboxBytes := 268435456 }

def told (what : String) : Except Value Engine → IO Engine
  | .ok engine => return engine
  | .error error => throw (IO.userError s!"{what}: {shown error}")

def begun (rig : Rig) (limits : Limits := limits) : IO Engine := do
  told "init" (← Engine.init (settings rig limits) storeId founder rig.outside)

def opened (rig : Rig) (limits : Limits := limits) : IO Engine := do
  told "open" (← Engine.open' (settings rig limits) rig.outside)

def ended (engine : Engine) : IO Unit := do
  if let some error ← engine.close then throw (IO.userError s!"close: {shown error}")

def send (engine : Engine) (submission : Submission) : IO Engine.Ticket := do
  match ← engine.submit submission.sources submission.command with
  | .ok ticket => return ticket
  | .error error => throw (IO.userError s!"not submitted: {shown (DevRender.runtimeError error)}")

/-- `made` of the time + the generation of a run of its own. -/
def sendAlone (engine : Engine) (made : (now generation : Nat) → Submission) :
    IO Engine.Ticket := do
  let sample := made 1700000000000 1
  match ← engine.submitAlone (Engine.chargeOf sample.sources sample.command + 1000) fun moment =>
      let submission := made moment.now (moment.root.state.generation + 1)
      .ok (submission.sources, submission.command) with
  | .ok ticket => return ticket
  | .error error => throw (IO.userError s!"not submitted: {shown (DevRender.runtimeError error)}")

/-- An entry that runs alone, if it is one; the owner stands still in its making until the action
runs. -/
def sendSlowly (engine : Engine) (submission : Except Value Submission) :
    IO (Engine.Ticket × IO Unit) := do
  let free ← IO.Promise.new (α := Nat)
  let made := submission.map fun submission => (submission.sources, submission.command)
  let charge := match made with
    | .ok (sources, command) => Engine.chargeOf sources command
    | .error _ => 512
  match ← engine.submitAlone charge fun _ =>
      if free.result?.get.getD 0 = 0 then made else .error .null with
  | .ok ticket => return (ticket, free.resolve 0)
  | .error error => throw (IO.userError s!"not submitted: {shown (DevRender.runtimeError error)}")

def answerOf (ticket : Engine.Ticket) : IO Engine.Answer := do
  let some answer ← IO.wait ticket.answer | throw (IO.userError "an answer was lost")
  return answer

def ask (engine : Engine) (submission : Submission) : IO Engine.Answer := do
  answerOf (← send engine submission)

/-- The tag of what came: of an outcome, of its error, of a refusal. -/
def tagOf : Engine.Answer → String
  | .refused error => "refused " ++ textAt error "tag"
  | .cancelled => "cancelled"
  | .settled outcome _ => match member outcome "error" with
    | some error => "error " ++ textAt error "tag"
    | none => textAt (field outcome "result") "tag"

def expect (what wanted : String) (answer : Engine.Answer) : IO Unit := do
  let detail := match answer with
    | .refused error => textAt error "resource"
    | .settled outcome _ => textAt (field outcome "error") "status"
    | .cancelled => ""
  let came := if detail = "" then tagOf answer else s!"{tagOf answer} {detail}"
  check s!"{what}: {came}, not {wanted}" (came == wanted)

def generationOf (what : String) : Engine.Answer → IO Nat
  | .settled _ generation => return generation
  | answer => throw (IO.userError s!"{what}: {tagOf answer}")

def view {α : Type} (engine : Engine) (f : ReadPin → α) : IO α := do
  match ← engine.withView f with
  | .ok value => return value
  | .error error => throw (IO.userError s!"no view: {shown (DevRender.runtimeError error)}")

/-- A reader inside its view until the action runs: what it read. -/
def slowly (engine : Engine) (f : ReadPin → Nat) : IO (Task (Except IO.Error Nat) × IO Unit) := do
  let free ← IO.Promise.new (α := Nat)
  let slow ← IO.asTask (prio := .dedicated) do
    view engine fun pin => f pin + free.result?.get.getD 0
  while (← engine.health).readers == 0 do IO.sleep 1
  return (slow, free.resolve 0)

def refusal {α : Type} (what : String) (wanted : RuntimeError) :
    Except RuntimeError α → IO Unit
  | .ok _ => throw (IO.userError s!"{what}: not refused")
  | .error error => check s!"{what}: {shown (DevRender.runtimeError error)}" (error == wanted)

/-- A line of `/proc/self/status` in bytes: `VmRSS` | `VmHWM`. -/
def memory (name : String) : IO Nat := do
  let status ← IO.FS.readFile "/proc/self/status"
  let some line := (status.splitOn "\n").find? (·.startsWith s!"{name}:") |
    throw (IO.userError s!"no {name}")
  let digits := String.ofList (line.toList.filter Char.isDigit)
  return digits.toNat?.getD 0 * 1024

/-- A tail without an end: a due checkpoint of the rows' index writes nearly every part again (row
ids are random), so its charge grows with the store and passes a 64 MiB batch limit near 5,000
requests; from there on every request would be refused. -/
def endless : Limits := { limits with tailOperations := maxNumber, tailBytes := maxNumber }

/-- On a machine nothing listens to. -/
def plain (root : Files.RootPath) (limits : Limits := endless) : IO Engine := do
  told "init" (← Engine.init { root, limits, inboxEntries := 4096, inboxBytes := 268435456 }
    storeId founder (← Engine.Outside.system))

/-- Its newest root has a checkpoint of the rows' index. -/
def checkpointed (root : SealedRoot) : Bool :=
  (root.layout.views.get .rows).checkpoint.isSome

/-! Cases, each on a store of its own. -/

/-- A directory for `act`, in `FVAPI_NATIVE_DIR`, else `/dev/shm` or `/tmp`; gone behind it. -/
def below (name : String) (act : String → IO UInt32) : IO UInt32 := do
  let memory := if ← System.FilePath.isDir "/dev/shm" then "/dev/shm" else "/tmp"
  let base := (← IO.getEnv "FVAPI_NATIVE_DIR").getD memory
  let directory := s!"{base}/{name}-{Fvapi.Hash.hex (← IO.getRandomBytes 8)}"
  IO.FS.createDirAll directory
  try act directory
  finally IO.FS.removeDirAll directory

/-- The cases whose names contain one of `names`, or all: rc 1 = one failed, 3 = one hung. -/
def runCases (directory what : String) (cases : List (String × (Files.RootPath → IO Unit)))
    (names : List String) : IO UInt32 := do
  let chosen := cases.filter fun (name, _) =>
    names.isEmpty || names.any fun part => (name.splitOn part).length ≠ 1
  let mut failed := 0
  for (name, case) in chosen do
    let start ← IO.monoMsNow
    let task ← IO.asTask (prio := .dedicated) (case ⟨directory, name⟩)
    while !(← IO.hasFinished task) do
      if 400000 < (← IO.monoMsNow) - start then
        IO.println s!"HUNG {name}"
        IO.FS.removeDirAll directory
        IO.Process.exit 3
      IO.sleep 5
    match task.get with
    | .ok () => IO.println s!"PASS {name} {(← IO.monoMsNow) - start} ms"
    | .error error =>
      failed := failed + 1
      IO.println s!"FAIL {name}: {error}"
    (← IO.getStdout).flush
  IO.println s!"{what} cases={chosen.length} failed={failed}"
  return if failed = 0 && !chosen.isEmpty then 0 else 1

/-- An engine that a failed case left open keeps a thread: `main` would wait for it. -/
def exits (run : IO UInt32) : IO Unit := do
  let rc ← try run catch error =>
    IO.println s!"FAIL {error}"
    pure 1
  (← IO.getStdout).flush
  IO.Process.exit rc.toUInt8

end tests.store.native.Engine
