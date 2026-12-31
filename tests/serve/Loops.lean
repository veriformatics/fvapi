import Fvapi.Serve.House

/-! The adapter's loops over a system that the test scripts, the record of events over a sink that
it holds (contract `docs/contracts/U7-server.md` B9, B10, C7, C8, D1, F), what is read of a worker
(`docs/contracts/U10-check.md` D5). `fvapi-serve-loops`. -/
open Fvapi.Http Fvapi.Serve Fvapi.Sys Fvapi.Json

/-! ## A scripted system -/

inductive Answer'
  | polled (result : Except Nat Net.Ready)
  | received (result : Except Nat ByteArray)
  | sent (result : Except Nat Nat)

/-- An answer + how long (ms) the call for it took. -/
abbrev Step' := Answer' × Nat

structure Machine where
  clock : IO.Ref Nat
  script : IO.Ref (List Step')
  /-- The calls, newest first. -/
  calls : IO.Ref (List String)

def socket : Except Nat Net.Ready := .ok ⟨true, false⟩
def nothing : Except Nat Net.Ready := .ok ⟨false, false⟩
def stop : Except Nat Net.Ready := .ok ⟨true, true⟩

def Machine.next (machine : Machine) (call : String) : IO Answer' := do
  machine.calls.modify (call :: ·)
  match ← machine.script.get with
  | [] => throw (IO.userError s!"no answer is left for {call}")
  | (answer, took) :: rest =>
    machine.script.set rest
    machine.clock.modify (· + took)
    return answer

def Machine.system (machine : Machine) : Net.System where
  now := machine.clock.get
  poll writes stoppable milliseconds := do
    match ← machine.next s!"poll {if writes then "out" else "in"} {stoppable} {milliseconds}" with
    | .polled result => return result
    | _ => throw (IO.userError "the script has no poll here")
  receive most := do
    match ← machine.next s!"receive {most}" with
    | .received result => return result
    | _ => throw (IO.userError "the script has no receive here")
  send bytes offset := do
    match ← machine.next s!"send {bytes.size} {offset}" with
    | .sent result => return result
    | _ => throw (IO.userError "the script has no send here")
  shut := machine.calls.modify ("shut" :: ·)

def Machine.new (script : List Step') : IO Machine :=
  return ⟨← IO.mkRef 0, ← IO.mkRef script, ← IO.mkRef []⟩

initialize failed : IO.Ref Nat ← IO.mkRef 0

def check (name : String) (holds : Bool) (more : String := "") : IO Unit := do
  unless holds do
    failed.modify (· + 1)
    IO.println s!"FAIL {name} {more}"

/-- What came of it, the calls in order, the time it took. -/
def over {α : Type} (script : List Step') (act : Net.System → IO α) :
    IO (α × List String × Nat) := do
  let machine ← Machine.new script
  let value ← act machine.system
  unless (← machine.script.get).isEmpty do throw (IO.userError "the script is not used up")
  return (value, (← machine.calls.get).reverse, ← machine.clock.get)

def got : Net.Got → String
  | .bytes piece => s!"bytes {piece.size}"
  | .ended => "ended" | .late => "late" | .stopped => "stopped"
  | .broken error => s!"broken {error}"

def sentAs : Net.Sent → String
  | .all => "all" | .late => "late" | .broken error => s!"broken {error}"

def bytes (count : Nat) : ByteArray := ⟨Array.replicate count 120⟩

/-! ## Waits -/

def receives : IO Unit := do
  let (result, calls, _) ← over [(.polled (.error 4), 10), (.polled socket, 20),
      (.received (.error 11), 0), (.polled socket, 30), (.received (.error 4), 0),
      (.polled socket, 0), (.received (.ok (bytes 5)), 0)] (Net.receive · 100 1000)
  check "signals + false alarms" (got result = "bytes 5" ∧ calls = ["poll in false 1000",
    "poll in false 990", "receive 100", "poll in false 970", "receive 100", "poll in false 940",
    "receive 100"]) s!"{got result} {calls}"
  let (result, _, took) ← over [(.polled nothing, 400), (.polled nothing, 600)]
    (Net.receive · 100 1000)
  check "nobody sends" (got result = "late" ∧ took = 1000)
  let (result, calls, _) ← over [] (Net.receive · 100 0)
  check "no time left" (got result = "late" ∧ calls = [])
  let (result, _, _) ← over [(.polled stop, 0)] (Net.receive · 100 1000 true)
  check "a stop goes first" (got result = "stopped")
  let (result, _, _) ← over [(.polled socket, 0), (.received (.ok .empty), 0)]
    (Net.receive · 100 1000)
  check "the end" (got result = "ended")
  let (result, _, _) ← over [(.polled socket, 0), (.received (.error 104), 0)]
    (Net.receive · 100 1000)
  check "a broken connection" (got result = "broken 104")
  let (_, calls, _) ← over [(.polled socket, 0), (.received (.ok (bytes 60)), 0),
    (.polled socket, 0), (.received (.ok (bytes 40)), 0)] (Net.drain · 100 1000)
  check "no more is thrown away than said" (calls.getLast? = some "receive 40") s!"{calls}"

def sends : IO Unit := do
  let (result, calls, _) ← over [(.sent (.ok 10), 0), (.sent (.error 4), 0), (.sent (.ok 15), 0),
    (.sent (.error 11), 0), (.polled (.error 4), 5), (.polled socket, 5), (.sent (.ok 5), 0)]
    (Net.send · (bytes 30) 600 3000)
  check "piece by piece" (sentAs result = "all" ∧ calls = ["send 30 0", "send 30 10", "send 30 10",
    "send 30 25", "poll out false 600", "poll out false 595", "send 30 25"]) s!"{calls}"
  let (result, _, _) ← over [(.sent (.ok 0), 0)] (Net.send · (bytes 30) 600 3000)
  check "a send of nothing" (sentAs result = "broken 5")
  let (result, _, took) ← over [(.sent (.error 11), 0), (.polled nothing, 600)]
    (Net.send · (bytes 30) 600 3000)
  check "nobody reads" (sentAs result = "late" ∧ took = 600)
  let slow := (List.replicate 6 [((.sent (.ok 1) : Answer'), 0), (.sent (.error 11), 0),
    (.polled socket, 500)]).flatten
  let (result, _, took) ← over slow (Net.send · (bytes 30) 600 3000)
  check "one who reads slowly" (sentAs result = "late" ∧ took = 3000) s!"{sentAs result} {took}"
  let ready :=
    (List.replicate 6 [((.sent (.error 11) : Answer'), 0), (.polled socket, 100)]).flatten
  let (result, _, took) ← over ready (Net.send · (bytes 30) 600 3000)
  check "ready + takes none" (sentAs result = "late" ∧ took = 600) s!"{sentAs result} {took}"
  let (result, _, _) ← over [(.sent (.error 32), 0)] (Net.send · (bytes 30) 600 3000)
  check "nobody is there" (sentAs result = "broken 32")

/-! ## Connections -/

/-- A service that writes down what it is told of. -/
def recorded (log : IO.Ref (List String)) (stopping : Bool := false) (breaks : Bool := false) :
    Host String where
  judge head length := do
    let path := String.ofList (head.target.map fun b => Char.ofNat b.toNat)
    log.modify (s!"judge {path} {length}" :: ·)
    return (path, if path = "/no" then some { status := 401, body := "no".toUTF8 } else none)
  run held body := do
    log.modify (s!"run {held} {body.size}" :: ·)
    if breaks then throw (IO.userError "broken")
    return (held, { status := 200, body := "yes".toUTF8 })
  settle held sent := log.modify (s!"settle {held} {sent}" :: ·)
  strange reply := return s!"{reply.status}"
  stopping := return stopping

def request (method path : String) (more : String := "") : String :=
  s!"{method} {path} HTTP/1.1\r\nhost: a\r\n{more}\r\n"

/-- The bytes come at once; each text goes out at once as far as `sent` says, all of it without. -/
def conversation (script : List Step') (host : IO.Ref (List String) → Host String) :
    IO (List String × List String) := do
  let log ← IO.mkRef []
  let machine ← Machine.new script
  try converse (host log) {} machine.system
  catch error => log.modify (s!"thrown {error}" :: ·)
  unless (← machine.script.get).isEmpty do throw (IO.userError "the script is not used up")
  return ((← log.get).reverse, (← machine.calls.get).reverse)

def come (text : String) : List Step' :=
  [(.polled socket, 0), (.received (.ok text.toUTF8), 0)]

/-- The end of a connection that the service ends: nothing more comes. -/
def gone : List Step' := [(.polled socket, 0), (.received (.ok .empty), 0)]

def out (count : Nat) : Step' := (.sent (.ok count), 0)

def yes (close : Bool) : Nat := (replyText [] { status := 200, body := "yes".toUTF8 } close).size
def no : Nat := (replyText [] { status := 401, body := "no".toUTF8 } true).size
def bad : Nat := (replyText [] malformed true).size

def conversations : IO Unit := do
  let (log, calls) ← conversation (come (request "GET" "/a") ++ [out (yes false)] ++ gone)
    (recorded ·)
  check "one request" (log = ["judge /a 0", "run /a 0", "settle /a true"]) s!"{log}"
  check "its waits" (calls = ["poll in true 150000", "receive 65536", s!"send {yes false} 0",
    "poll in true 150000", "receive 65536"]) s!"{calls}"
  let (log, _) ← conversation (come (request "GET" "/a") ++ [(.sent (.ok 7), 0),
    (.sent (.error 104), 0)]) (recorded ·)
  check "a reply that breaks off" (log = ["judge /a 0", "run /a 0", "settle /a false"]) s!"{log}"
  let (log, calls) ← conversation (come (request "POST" "/no" "content-length: 5\r\n") ++
    [out no] ++ gone) (recorded ·)
  check "a refusal" (log = ["judge /no 5", "settle /no true"]) s!"{log}"
  check "an orderly end" (calls.drop 3 = ["shut", "poll in false 1000",
    "receive 1048576"]) s!"{calls}"
  let (log, calls) ← conversation (come (request "POST" "/a" "content-length: 5\r\n") ++
    come "ab" ++ gone) (recorded ·)
  check "a body that never comes" (log = ["judge /a 5", "settle /a false"]) s!"{log}"
  check "its waits" (calls.drop 2 = ["poll in false 60000", "receive 5", "poll in false 60000",
    "receive 3"]) s!"{calls}"
  let (log, _) ← conversation (come (request "POST" "/a"
      "content-length: 5\r\nexpect: 100-continue\r\n") ++ [(.sent (.error 32), 0)]) (recorded ·)
  check "nobody waits for a word" (log = ["judge /a 5", "settle /a false"]) s!"{log}"
  let (_, calls) ← conversation (come (request "POST" "/a"
      "content-length: 5\r\nexpect: 100-continue\r\n") ++ [(.sent (.error 11), 0),
      (.polled socket, 7000), out goOn.length, ((.polled nothing : Answer'), 53000)]) (recorded ·)
  check "a body's time runs from its verdict" (calls.getLast? = some "poll in false 53000")
    s!"{calls}"
  let (log, _) ← conversation (come (request "GET" "/a")) (recorded · (breaks := true))
  check "a service that throws" (log = ["judge /a 0", "run /a 0", "settle /a false",
    "thrown broken"]) s!"{log}"
  let (log, _) ← conversation (come "GET / HTTP/1.0\r\n\r\n" ++ [out bad] ++ gone) (recorded ·)
  check "no message" (log = ["settle 400 true"]) s!"{log}"
  let (log, _) ← conversation (come (request "GET" "/a" ++ "x\r\n\r\n") ++
    [out (yes false + bad)] ++ gone) (recorded ·)
  check "none behind a request" (log = ["judge /a 0", "run /a 0", "settle /a true",
    "settle 400 true"]) s!"{log}"
  let (log, calls) ← conversation (come (request "GET" "/a" ++ request "GET" "/b") ++
    [out (yes true)] ++ gone) (recorded · (stopping := true))
  check "a stop between two" (log = ["judge /a 0", "run /a 0", "settle /a true"]) s!"{log} {calls}"
  let (log, _) ← conversation [(.polled stop, 0)] (recorded ·)
  check "a stop while nothing is there" (log = [])
  let (_, calls) ← conversation (come "GET /" ++ [((.polled nothing : Answer'), 10000)])
    (recorded ·)
  check "half a head" (calls = ["poll in true 150000", "receive 65536", "poll in false 10000"])
    s!"{calls}"
  let (_, calls) ← conversation (come (request "GET" "/a" ++ "GET ") ++ [out (yes false),
    ((.polled nothing : Answer'), 10000)]) (recorded ·)
  check "half a head behind a request" (calls.getLast? = some "poll in false 10000") s!"{calls}"

/-! ## Places, events, the key file -/

def places : IO Unit := do
  let nothing : Need := ⟨false, false, false, false⟩
  let long := { nothing with body := true }
  let reader := { nothing with reads := true }
  let both := { long with reads := true }
  let transfer := { nothing with transfer := true }
  let asked := { nothing with checks := true }
  let most := Rooms.most 2
  let take (need : Need) (count : Nat) (rooms : Rooms) : Option Rooms :=
    (List.replicate count need).foldlM most.take rooms
  check "four long bodies" ((take long 4 {}).isSome ∧ (take long 5 {}).isNone)
  check "sixteen readers" ((take reader 16 {}).isSome ∧ (take reader 17 {}).isNone)
  check "eight transfers" ((take transfer 8 {}).isSome ∧ (take transfer 9 {}).isNone)
  check "two checks" ((take asked 2 {}).isSome ∧ (take asked 3 {}).isNone)
  let fewer := Rooms.most 1
  check "one worker is left" ((take asked 1 {}).any (fewer.take · asked |>.isNone) ∧
    (fewer.take {} asked).isSome ∧ (take asked 2 {}).any (fewer.take · reader |>.isSome) ∧
    ((Rooms.most 0).take {} asked).isNone)
  check "all or none" (((take long 4 {}).bind (most.take · both)).isNone)
  check "the others go on" (((take long 4 {}).bind (most.take · reader)).isSome ∧
    ((take transfer 8 {}).bind (most.take · reader)).isSome)
  let full := ((take both 4 {}).bind (most.take · transfer)).bind (most.take · asked)
  let back := full.map fun rooms =>
    ((rooms.back both).bodies, (rooms.back both).readers, (rooms.back transfer).transfers,
      (rooms.back asked).checks)
  check "given back" (back = some (3, 3, 0, 0))

/-- A sink that takes lines while its gate is open + fails for those that name `bad`. -/
def sinkOf (gate : IO.Ref Bool) (lines : IO.Ref (List String)) : IO.FS.Stream where
  flush := pure ()
  read _ := return .empty
  write text := do
    while !(← gate.get) do IO.sleep 1
    let text := String.fromUTF8! text
    if (text.splitOn "bad").length > 1 then throw (IO.userError "no")
    lines.modify (text :: ·)
  getLine := return ""
  putStr _ := pure ()
  isTty := return false

def numberIn (name line : String) (otherwise : Nat) : Nat :=
  match decode line.toUTF8 with
  | .ok value => ((value.get? name).bind Value.asInt?).elim otherwise Int.toNat
  | .error _ => 1000000

def lostIn (line : String) : Nat := numberIn "lost" line 0

def eventsKept : IO Unit := do
  let gate ← IO.mkRef false
  let lines ← IO.mkRef []
  let events ← Events.start (sinkOf gate lines) (return 7)
  let start ← IO.monoMsNow
  for i in [0:5000] do events.tell "one" [("i", .int i)]
  events.flush 50
  check "nobody waits for a sink" ((← IO.monoMsNow) - start < 5000)
  gate.set true
  events.flush 10000
  events.tell "last"
  events.flush 10000
  let kept := (← lines.get).reverse
  let lost := (kept.map lostIn).sum
  check "every line is there or counted" (kept.length + lost = 5001 ∧ 0 < lost ∧
    Events.room ≤ kept.length) s!"{kept.length} + {lost}"
  let places := kept.map fun line => (numberIn "i" line 5000, lostIn line)
  check "each count stands right behind its gap" ((places.zip (places.drop 1)).all
    fun ((before, _), (own, lost)) => own = before + 1 + lost)
  check "canonical lines" (kept.head? = some "{\"at_ms\":7,\"event\":\"one\",\"i\":0}\n")
  lines.set []
  events.tell "bad"
  events.tell "bad"
  events.tell "good"
  events.flush 10000
  check "what the sink did not take" ((← lines.get).map lostIn = [2])

def keyFiles : IO Unit := IO.FS.withTempDir fun folder => do
  let state := folder.toString
  let path := folder / KeyFile.name
  check "no file" ((← KeyFile.read state).isNone)
  IO.FS.writeBinFile path (bytes 512)
  check "512 bytes" ((← KeyFile.read state).any (·.size = 512))
  IO.FS.writeBinFile path (bytes 513)
  check "513 bytes" ((← KeyFile.read state).isNone)
  IO.FS.removeFile path
  IO.FS.createDir path
  check "a directory" ((← KeyFile.read state).isNone)

/-- A worker's word decides how much is read of it: no room is taken for what counts for nothing. -/
def workersWords : IO Unit := IO.FS.withTempDir fun folder => do
  let path := folder / "word"
  let told (bytes : Nat) (line : ByteArray) : IO (Option (Nat × Nat)) := do
    IO.FS.writeBinFile path ((Fvapi.Check.Ended.line ⟨none, bytes, 1⟩) ++ line)
    let heard ← Bench.told (← IO.FS.Handle.mk path .read)
    return heard.map fun (ended, line) => (ended.bytes, line.size)
  let most := Fvapi.Check.longest
  check "a worker's line" ((← told 3 (bytes 5)) = some (3, 3))
  check "the longest" ((← told most (bytes most)) = some (most, most))
  check "a line that ends early" ((← told 5 (bytes 3)).isNone)
  check "one more than counts" ((← told (most + 1) (bytes (most + 1))).isNone)
  check "more than a machine has" ((← told (2 ^ 50) .empty).isNone)

def main : IO UInt32 := do
  receives
  sends
  conversations
  places
  eventsKept
  keyFiles
  workersWords
  let failed ← failed.get
  IO.println s!"serve loops failed={failed}"
  (← IO.getStdout).flush
  -- A return would wait for the thread that writes events.
  Net.exit (if failed = 0 then 0 else 1)
  return 0
