import Fvapi.Serve.Bench
import Fvapi.Serve.Checking
import Fvapi.Serve.Giving
import Fvapi.Serve.KeyFile
import Fvapi.Serve.Link
import Fvapi.Serve.Pieces
import Fvapi.Store.Pulse
import Fvapi.Version

/-! The service: what a request asks of the store, the key file, the places (contract
`docs/contracts/U7-server.md` C4–C8). What becomes of a request = `Fvapi.Serve.Core`. -/
namespace Fvapi.Serve

open Fvapi.Http Fvapi.Json Fvapi.Sys
open Fvapi.Store hiding Head Bytes
open Fvapi.Wire hiding Bytes

/-! ## Places (C7) -/

/-- How many are taken beyond what each connection has. -/
structure Rooms where
  bodies : Nat := 0
  readers : Nat := 0
  transfers : Nat := 0
  checks : Nat := 0

/-- How many there are; checks: one for each worker that is left. -/
def Rooms.most (workers : Nat) : Rooms := ⟨4, 16, 8, workers⟩

/-- All that `need` names, or none; of what it does not name there may be too many. -/
def Rooms.take (most rooms : Rooms) (need : Need) : Option Rooms := do
  let one (needed : Bool) (most taken : Nat) : Option Nat :=
    if !needed then some taken else if taken < most then some (taken + 1) else none
  return ⟨← one need.body most.bodies rooms.bodies, ← one need.reads most.readers rooms.readers,
    ← one need.transfer most.transfers rooms.transfers, ← one need.checks most.checks rooms.checks⟩

def Rooms.back (rooms : Rooms) (need : Need) : Rooms :=
  ⟨rooms.bodies - need.body.toNat, rooms.readers - need.reads.toNat,
    rooms.transfers - need.transfer.toNat, rooms.checks - need.checks.toNat⟩

/-! ## The house -/

structure House where
  engine : Engine
  /-- The directory of the key file. -/
  state : String
  /-- Its caller + its store. -/
  names : String × String
  stop : Net.Stop
  events : Events
  bench : Bench
  /-- How many ms a certificate may take. -/
  budget : Nat
  rooms : Std.Mutex Rooms
  /-- Whether the key file was one of this house when it was last read. -/
  usable : IO.Ref Bool

/-- Whom the file names, where it is one of this house. -/
def House.founder (house : House) (text : Option ByteArray) : Option Founder :=
  (text.bind Founder.read).filter fun founder => (founder.caller, founder.store) = house.names

/-- The key file as it is now; one that nobody can use any more is told once. -/
def House.file (house : House) : IO (Option ByteArray) := do
  let text ← KeyFile.read house.state
  let usable := (house.founder text).isSome
  if (← house.usable.swap usable) != usable then
    house.events.tell "keys" [("usable", .bool usable)]
  return text

/-- What a request holds from its verdict on. -/
structure Held extends Case where
  /-- When its head was there, in ns. -/
  start : Nat
  /-- Of its body, as its head has it. -/
  length : Nat
  /-- The places that it has taken. -/
  need : Option Need := none
  /-- As the key file of its one reading names him. -/
  founder : Option Founder := none
  route : Option Route := none
  /-- What the store said where it failed: tags + numbers, nothing of a request. -/
  cause : Option Value := none
  /-- Of a check: how its verdict is known, how long its parts took. -/
  notes : List (String × Value) := []

private def made (status : Nat) : Except RuntimeError Value → Outcome
  | .ok value => .told status value
  | .error error => .failed (DevRender.runtimeError error) false

def healthValue (catalog : Nat) : Value := .object [
  ("status", .str "ok"), ("version", .str version), ("toolchain", .str toolchain),
  ("profile", .str profile), ("catalog_revision", .int catalog)]

/-- The store as a check needs it, the workers. -/
private def House.checking (house : House) (still : IO Bool)
    (note : List (String × Value) → IO Unit) : Checking.Means IO where
  look f := house.engine.withRoot fun root _ => f root
  record charge build := do
    match ← house.engine.submitAlone charge fun moment => build moment.root with
    | .error error => return .error error
    | .ok ticket => return .ok (← IO.wait ticket.answer)
  work job input := house.bench.run job input (return !(← still))
  still := still
  tell name members := house.events.tell name members
  note := note

private def House.shelf (house : House) : Giving.Shelf IO where
  look f := house.engine.withRoot fun root _ => f root
  file
    | .piece, sha256, size => Pieces.read house.state Pieces.name sha256 size
    | .certificate, sha256, size => Pieces.read house.state Pieces.certificates sha256 size

/-- `still`: the request's time is not over. `note` = for the record of the request. -/
def House.perform (house : House) (still : IO Bool)
    (note : List (String × Value) → IO Unit) : Operation → IO Outcome
  | .health => return made 200 (← house.engine.withRoot fun root _ =>
      healthValue root.state.counters.catalog)
  | .catalog caller cursor limit =>
    return made 200 (← Fvapi.Lookup.catalog house.engine caller cursor limit)
  | .entry id revision => do
    match ← Fvapi.Lookup.entry house.engine id revision with
    | .ok (some value) => return .told 200 value
    | .ok none => return .nothing
    | .error error => return .failed (DevRender.runtimeError error) false
  | .lookup ask => do
    match ← Fvapi.Lookup.lookup house.engine ask still 3 with
    | .ok reply => return .told reply.status reply.body
    | .error failure => return .failed failure.error failure.unsure
  | .matches caller cursor limit =>
    return made 200 (← Fvapi.Lookup.further house.engine caller cursor limit)
  | .check ask =>
    let still := return (← still) && !(← house.stop.raised)
    Checking.check sha256 (house.checking still note) house.budget ask 3
  | .bundle caller archive piece => Giving.give sha256 house.shelf caller archive piece

/-- From its first cursor on a request has so many ms. -/
def patience : Nat := 60000

/-- A check has 10 s for the program, its certificate's time, 30 s for the rest (U10 E5). -/
def House.patience (house : House) (route : Option Route) : Nat :=
  if route = some .check then 40000 + house.budget else Serve.patience

def House.judge (house : House) (head : Head) (length : Nat) : IO (Held × Option Reply) := do
  let start ← IO.monoNanosNow
  let read ← IO.mkRef (none : Option ByteArray)
  let taken ← IO.mkRef (none : Option Need)
  let world : World IO := {
    file := do
      let text ← house.file
      read.set text
      return text
    room need := do
      let most := Rooms.most (← house.bench.places)
      let fits ← house.rooms.atomically <| modifyGet fun rooms =>
        match most.take rooms need with
        | some rooms => (true, rooms)
        | none => (false, rooms)
      if fits then taken.set (some need)
      return fits
    clock := house.engine.now
    perform := house.perform (return true) fun _ => return }
  let (case, refusal) ← (plain sha256 house.names world house.stop.raised).judge head length
  -- Behind the grant alone does an event name the caller + the route.
  let granted := case.told.all (·.code != "unauthorized")
  let text ← read.get
  let founder := if granted then house.founder text else none
  let route := if granted then (find head).map (·.1) else none
  return ({ case with start, length, need := ← taken.get, founder, route }, refusal)

def House.run (house : House) (held : Held) (body : ByteArray) : IO (Held × Reply) := do
  let last := (← IO.monoMsNow) + house.patience (held.request.map (·.route))
  let cause ← IO.mkRef (none : Option Value)
  let notes ← IO.mkRef ([] : List (String × Value))
  let world : World IO := {
    file := return none
    room _ := return false
    clock := house.engine.now
    perform operation := do
      let outcome ← house.perform (return (← IO.monoMsNow) < last) notes.set operation
      if let .failed error _ := outcome then cause.set (some error)
      return outcome }
  let (case, reply) ← try
      (plain sha256 house.names world house.stop.raised).run held.toCase body
    catch error => do
      let what := Value.object [("tag", .str "exception"), ("detail", .str (toString error))]
      cause.set (some what)
      let route := (held.request.map (·.route)).getD .health
      let told := send route (conclude route false (.failed what true))
      pure ({ held.toCase with told := some told }, told.reply)
  let bundle := held.request.filter (·.route = .bundle)
  if case.told.any (!·.sound) then if let some request := bundle then
    let what := if request.captures.length = 2 then "piece" else "archive"
    cause.set (some (Giving.damaged what "digest"))
  -- The worker is free: who asks one thing behind the other never meets his own last check.
  let need ← held.need.mapM fun need => do
    if need.checks then house.rooms.atomically <| modify (·.back ⟨false, false, false, true⟩)
    return { need with checks := false }
  return ({ held with toCase := case, need, cause := ← cause.get, notes := ← notes.get }, reply)

private def optional {α : Type} (name : String) (value : Option α) (as : α → Value) :
    List (String × Value) :=
  value.toList.map fun value => (name, as value)

/-- The places go back, the record of the request goes out. -/
def House.settle (house : House) (held : Held) (sent : Bool) : IO Unit := do
  if let some need := held.need then house.rooms.atomically <| modify (·.back need)
  let route := optional "route" held.route (.str ·.name)
  let status := optional "status" held.told (.int ·.reply.status)
  let wrong := held.cause.filter fun cause => textOf? cause "tag" = some "damaged"
  if let some (.obj members) := wrong then
    house.events.tell "damaged" (members.filter (·.1 != "tag"))
  else if held.told.any (!·.sound) then
    house.events.tell "reply" (route ++ optional "cause" held.cause id)
  house.events.tell "request" (route ++ status ++ optional "code" held.told (.str ·.code) ++
    optional "caller_id" held.founder (.str ·.caller) ++
    optional "credential_id" held.founder (.str ·.id) ++
    (if held.told.any (·.code == "internal") then optional "cause" held.cause id else []) ++
    held.notes ++
    [("us", .int (((← IO.monoNanosNow) - held.start) / 1000)), ("body_bytes", .int held.length),
      ("reply_bytes", .int ((held.told.map (·.reply.body.size)).getD 0)), ("sent", .bool sent)])

def House.host (house : House) : Host Held where
  judge := house.judge
  run := house.run
  settle := house.settle
  strange reply := return {
    told := some ⟨reply, if reply.status = 413 then "too_large" else "malformed", true⟩
    start := ← IO.monoNanosNow
    length := 0 }
  stopping := house.stop.raised

end Fvapi.Serve
