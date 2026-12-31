import Fvapi.Serve.House
import Fvapi.Store.Profile

/-! The life of `fvapi serve` (contract `docs/contracts/U7-server.md` C9). Its first thread
supervises: it waits for no other one, whatever those do. -/
namespace Fvapi.Serve

open Fvapi.Json Fvapi.Store Fvapi.Sys

/-! ## What it is asked to be -/

structure Options where
  state : String
  /-- 0 = a free one. -/
  port : UInt16 := 0
  /-- Where the events go; standard error without one. -/
  events : Option String := none
  ready : Option String := none
  /-- How many seconds a check's certificate may take; 0 = none is made. -/
  certificate : Nat := 60

/-- `127.0.0.1:PORT`. -/
def portOf (text : String) : Option UInt16 := do
  let ["127.0.0.1", port] := text.splitOn ":" | none
  let number ← port.toNat?
  if number < 65536 ∧ toString number = port then some number.toUInt16 else none

/-- Each flag once at most, in any order. -/
def Options.read (args : List String) : Option Options := do
  let rec pairs : List String → Option (List (String × String))
    | [] => some []
    | flag :: value :: rest => do
      let rest ← pairs rest
      if flag ∈ ["--state", "--listen", "--events", "--ready-file", "--certificate-seconds"] ∧
          rest.lookup flag = none ∧
          value ≠ "" ∧ ¬value.startsWith "--" then some ((flag, value) :: rest)
      else none
    | _ => none
  let given ← pairs args
  let port ← match given.lookup "--listen" with
    | none => some 0
    | some text => portOf text
  let certificate ← match given.lookup "--certificate-seconds" with
    | none => some 60
    | some text => do
      let seconds ← text.toNat?
      if seconds ≤ 120 ∧ toString seconds = text then some seconds else none
  return { state := ← given.lookup "--state", port, events := given.lookup "--events"
           ready := given.lookup "--ready-file", certificate }

/-! ## How it ends -/

/-- Why it does not go on. -/
structure Fault where
  what : String
  more : List (String × Value) := []

inductive End where
  /-- As it was asked to; so many connections were cut. -/
  | stopped (cut : Nat)
  /-- The pulse has had no round for too long. -/
  | stalled
  | failed (fault : Fault)

/-- What a disk that hangs may hold for ever is done by a thread that nobody waits for. -/
private def aside (act : IO Unit) : IO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) act

private def clear (path : Option String) : IO Unit := do
  if let some path := path then
    match ← (IO.FS.removeFile path).toBaseIO with
    | .ok _ | .error (.noFileOrDirectory ..) => return
    | .error error => throw error

/-- Here the process ends: what was told + the ready file have a second. -/
private def leave (events : Events) (options : Options) (outcome : End) : IO UInt32 := do
  let cleared ← aside (clear options.ready)
  let code : UInt8 ← match outcome with
    | .stopped cut => events.tell "stopped" [("cut", .int cut)]; pure 0
    | .stalled => events.tell "stalled"; pure 70
    | .failed fault => events.tell "failed" (("what", .str fault.what) :: fault.more); pure 70
  let last := (← IO.monoMsNow) + 1000
  events.flush 1000
  repeat
    if (← IO.hasFinished cleared) ∨ last ≤ (← IO.monoMsNow) then break
    IO.sleep 2
  Net.exit code
  return code.toUInt32

/-! ## Its start -/

private abbrev Start := ExceptT Fault IO

/-- An error of the system on the way is that step's. -/
private def step {α : Type} (what : String) (act : IO α) : Start α := do
  match ← act.toBaseIO with
  | .ok value => return value
  | .error error => throw ⟨what, [("detail", .str (toString error))]⟩

private def numbered {α : Type} (what : String) (act : IO (Except Nat α)) : Start α := do
  match ← step what act with
  | .ok value => return value
  | .error number => throw ⟨what, [("errno", .int number)]⟩

/-- The store that the key file speaks of, open. -/
private def opened (state : String) (founder : Founder) (outside : Engine.Outside) :
    Start Engine := do
  let some root := Files.RootPath.ofString? s!"{state}/{founder.store}" | throw ⟨"store", []⟩
  let engine ← match ← step "store" (Engine.open' (Engine.Settings.service root) outside) with
    | .ok engine => pure engine
    | .error error => throw ⟨"store", [("error", error)]⟩
  match ← engine.withRoot fun root _ => (root.state.founder, root.state.store) with
  | .ok names =>
    if names = (founder.caller, founder.store) then return engine
    else throw ⟨"store", [("detail", .str "the key file is of another store")]⟩
  | .error error => throw ⟨"store", [("error", DevRender.runtimeError error)]⟩

/-- As a whole or not at all: who looks for it reads no half of it. -/
private def announce (path : Option String) (port : Nat) : IO Unit := do
  if let some path := path then
    let text := print (.object [("url", .str s!"http://127.0.0.1:{port}")])
    IO.FS.writeBinFile (path ++ ".new") (text.push 10)
    IO.FS.rename (path ++ ".new") path

/-! ## Its pulse -/

/-- Between two rounds; without a full one for so long the process ends. In ms. -/
def interval : Nat := 10000
def silence : Nat := 120000

/-- What the pulse tells the first thread. -/
structure Watch where
  /-- When its last full round ended. -/
  round : IO.Ref Nat
  /-- The store takes nothing on any more. -/
  poisoned : IO.Ref Bool

/-- A round: the key file is read, a command without an effect comes back from the owner. -/
partial def beat (house : House) (watch : Watch) : IO Unit := do
  if ← house.stop.wait interval then return
  discard house.file
  let settled ← house.engine.pulse house.names.1
  if (← house.engine.health).poisoned then watch.poisoned.set true
  else if settled then
    watch.round.set (← IO.monoMsNow)
    Net.notify "WATCHDOG=1"
  beat house watch

/-! ## The first thread -/

/-- Connections at a time. -/
def connections : Nat := 64

/-- Behind a stop, in ms: so long may the requests go on that have begun; so long may all of it
take. -/
def parting : Nat := 20000
def grace : Nat := 30000

/-- For so long (ms) the system may give no connection for want of descriptors or memory. -/
def drought : Nat := 60000

/-- True once `done` is, not after `last`. -/
private partial def within (last : Nat) (done : BaseIO Bool) : IO Bool := do
  if ← done then return true
  if last ≤ (← IO.monoMsNow) then return false
  IO.sleep 10
  within last done

/-- The requests that have begun are finished, then the store is closed: it settles what it has
taken on. A client that does not send or read on holds no stop: its connection is cut. `tasks` = the
threads that serve: nobody waits for the pulse, which may hang. -/
private def finish (house : House) (tasks : List (Task (Except IO.Error Unit)))
    (ready : Option String) : IO End := do
  house.events.tell "stopping"
  house.bench.stop
  Net.notify "STOPPING=1"
  discard <| aside (clear ready)
  let start ← IO.monoMsNow
  discard <| within (start + parting) (tasks.allM IO.hasFinished)
  let left ← tasks.filterM fun one => return !(← IO.hasFinished one)
  let poisoned := (← house.engine.health).poisoned
  let closing ← IO.asTask (prio := .dedicated) house.engine.close
  unless ← within (start + grace) (IO.hasFinished closing) do return .failed ⟨"close", []⟩
  match closing.get with
  | .error error => return .failed ⟨"close", [("detail", .str (toString error))]⟩
  | .ok (some error) => return .failed ⟨"close", [("error", error)]⟩
  | .ok none => return if poisoned then .failed ⟨"poisoned", []⟩ else .stopped left.length

private partial def supervise (house : House) (door : Door) (watch : Watch)
    (pulse : Task (Except IO.Error Unit)) (tasks : List (Task (Except IO.Error Unit)))
    (ready : Option String) : IO End := do
  if ← house.stop.wait 1000 then return ← finish house tasks ready
  if ← watch.poisoned.get then return .failed ⟨"poisoned", []⟩
  let now ← IO.monoMsNow
  if (← watch.round.get) + silence ≤ now then return .stalled
  if (← door.trouble.get).any (· + drought ≤ now) then return .failed ⟨"accept", []⟩
  if ← (pulse :: tasks).anyM fun one => IO.hasFinished one then
    -- They end behind a stop alone.
    unless ← house.stop.raised do return .failed ⟨"thread", []⟩
  supervise house door watch pulse tasks ready

private def live (options : Options) (events : Events) (outside : Engine.Outside) :
    Start End := do
  let began ← IO.monoMsNow
  events.tell "start" [("version", .str version)]
  step "ready file" (clear options.ready)
  discard <| numbered "ready file" (Net.forget options.ready)
  let some founder := (← step "key file" (KeyFile.read options.state)).bind Founder.read
    | throw ⟨"key file", []⟩
  -- Before there is anything to copy: a `fork` stops every thread while it copies (U10 D5).
  let bench ← step "workers" (Bench.start events options.state)
  let engine ← opened options.state founder outside
  step "workers" (Bench.sweep options.state)
  let stop ← numbered "signals" Net.signals
  let (listener, port) ← numbered "port" (Net.listen options.port)
  events.tell "listening" [("port", .int port)]
  let house : House := {
    engine, stop, events, bench, state := options.state
    names := (founder.caller, founder.store), budget := options.certificate * 1000
    rooms := ← Std.Mutex.new {}, usable := ← IO.mkRef true }
  let door : Door := {
    listener, stop, turn := ← Std.Mutex.new (), trouble := ← IO.mkRef none
    report := fun error => events.tell "trouble" [("errno", .int error)] }
  let watch : Watch := { round := ← IO.mkRef (← IO.monoMsNow), poisoned := ← IO.mkRef false }
  let pulse ← aside (beat house watch)
  let mut tasks := []
  for _ in [0:connections] do tasks := (← aside (worker door {} house.host)) :: tasks
  step "ready file" (announce options.ready port)
  events.tell "ready" [("ms", .int ((← IO.monoMsNow) - began))]
  Net.notify "READY=1"
  supervise house door watch pulse tasks options.ready

/-- Until its end, which ends the process. -/
def serve (options : Options) : IO UInt32 := do
  let outside ← Engine.Outside.system
  let sink ← (options.events.mapM fun path =>
    IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk path .append).toBaseIO
  let taken ← match sink with
    | .ok (some sink) => pure sink
    | _ => IO.getStderr
  let events ← Events.start taken outside.wall
  let outcome ← match sink with
    | .error error => pure (.failed ⟨"events file", [("detail", .str (toString error))]⟩)
    | .ok _ => match ← (live options events outside).run.toBaseIO with
      | .ok (.ok outcome) => pure outcome
      | .ok (.error fault) => pure (.failed fault)
      | .error error => pure (.failed ⟨"exception", [("detail", .str (toString error))]⟩)
  leave events options outcome

end Fvapi.Serve
