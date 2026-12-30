import Fvapi.Serve.Events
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

def Rooms.most : Rooms := ⟨4, 16, 8⟩

/-- All that `need` names, or none. -/
def Rooms.take (rooms : Rooms) (need : Need) : Option Rooms :=
  let taken : Rooms := ⟨rooms.bodies + need.body.toNat, rooms.readers + need.reads.toNat,
    rooms.transfers + need.transfer.toNat⟩
  if taken.bodies ≤ Rooms.most.bodies ∧ taken.readers ≤ Rooms.most.readers ∧
      taken.transfers ≤ Rooms.most.transfers then some taken
  else none

def Rooms.back (rooms : Rooms) (need : Need) : Rooms :=
  ⟨rooms.bodies - need.body.toNat, rooms.readers - need.reads.toNat,
    rooms.transfers - need.transfer.toNat⟩

/-! ## The house -/

structure House where
  engine : Engine
  /-- The directory of the key file. -/
  state : String
  /-- Its caller + its store. -/
  names : String × String
  stop : Net.Stop
  events : Events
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

private def made (status : Nat) : Except RuntimeError Value → Outcome
  | .ok value => .told status value
  | .error error => .failed (DevRender.runtimeError error) false

def healthValue (catalog : Nat) : Value := .object [
  ("status", .str "ok"), ("version", .str version), ("toolchain", .str toolchain),
  ("profile", .str profile), ("catalog_revision", .int catalog)]

/-- An offered object that is not what it should be, for the record of events: never its name. -/
private def damaged (piece : Bool) (why : String) : Value := .object [("tag", .str "damaged"),
  ("what", .str (if piece then "piece" else "archive")), ("why", .str why)]

/-- `still`: the request's time is not over. -/
def House.perform (house : House) (still : IO Bool) : Operation → IO Outcome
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
  | .bundle archive none => do
    match ← house.engine.withRoot fun root _ => Fvapi.Lookup.SealedRoot.archive? root archive with
    | .ok (some bytes) => return .object bytes
    | .ok none => return .nothing
    | .error error => return .failed (DevRender.runtimeError error) false
  -- The root is let go before the file is touched.
  | .bundle archive (some piece) => do
    match ← house.engine.withRoot fun root _ =>
        Fvapi.Lookup.SealedRoot.piece sha256 root archive piece with
    | .ok (.found size) => match ← Pieces.read house.state piece size with
      | .ok bytes => return .object bytes
      | .error why => return .failed (damaged true why) false
    | .ok .damaged => return .failed (damaged false "form") false
    | .ok .missing => return .nothing
    | .error error => return .failed (DevRender.runtimeError error) false

/-- From its first cursor on a request has so many ms. -/
def patience : Nat := 60000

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
      let fits ← house.rooms.atomically <| modifyGet fun rooms =>
        match rooms.take need with
        | some rooms => (true, rooms)
        | none => (false, rooms)
      if fits then taken.set (some need)
      return fits
    clock := house.engine.now
    perform := house.perform (return true) }
  let (case, refusal) ← (plain sha256 house.names world house.stop.raised).judge head length
  -- Behind the grant alone does an event name the caller + the route.
  let granted := case.told.all (·.code != "unauthorized")
  let text ← read.get
  let founder := if granted then house.founder text else none
  let route := if granted then (find head).map (·.1) else none
  return ({ case with start, length, need := ← taken.get, founder, route }, refusal)

def House.run (house : House) (held : Held) (body : ByteArray) : IO (Held × Reply) := do
  let last := (← IO.monoMsNow) + patience
  let cause ← IO.mkRef (none : Option Value)
  let world : World IO := {
    file := return none
    room _ := return false
    clock := house.engine.now
    perform operation := do
      let outcome ← house.perform (return (← IO.monoMsNow) < last) operation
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
    cause.set (some (damaged (request.captures.length = 2) "digest"))
  return ({ held with toCase := case, cause := ← cause.get }, reply)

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
