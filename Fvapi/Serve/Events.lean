import Fvapi.Json
import Std.Sync.Mutex

/-! What the service tells whoever runs it, a JSON object a line (contract
`docs/contracts/U7-server.md` C8). One thread has the sink ⇒ nobody who tells waits for it. -/
namespace Fvapi.Serve

open Fvapi.Json

namespace Events

/-- So many lines wait for a sink. -/
def room : Nat := 1024

private structure Line where
  /-- How many before it found no room. -/
  lost : Nat
  members : List (String × Value)

private structure Box where
  /-- Newest first. -/
  lines : List Line := []
  count : Nat := 0
  /-- What has found no room since the last line that did. -/
  lost : Nat := 0
  /-- All that found room, ever. -/
  told : Nat := 0

end Events

structure Events where
  private mk ::
  private box : Std.Mutex Events.Box
  private came : Std.Condvar
  /-- With so many the writer is done. -/
  private done : IO.Ref Nat
  /-- Milliseconds since 1970. -/
  private wall : IO Nat

namespace Events

def tell (events : Events) (name : String) (members : List (String × Value) := []) :
    IO Unit := do
  let now ← events.wall
  events.box.atomically <| modify fun box =>
    if room ≤ box.count then { box with lost := box.lost + 1 } else
    { lines := ⟨box.lost, ("at_ms", .int now) :: ("event", .str name) :: members⟩ :: box.lines
      count := box.count + 1, lost := 0, told := box.told + 1 }
  events.came.notifyOne

/-- `unwritten`: how many lines the sink has not taken since the last one that it took. -/
private partial def write (events : Events) (sink : IO.FS.Stream) (unwritten : Nat) :
    IO Unit := do
  let lines ← events.box.atomicallyOnce events.came (return (← get).count ≠ 0) <|
    modifyGet fun box => (box.lines.reverse, { box with lines := [], count := 0 })
  let mut unwritten := unwritten
  for line in lines do
    let lost := line.lost + unwritten
    let members := if lost = 0 then line.members else ("lost", .int lost) :: line.members
    let out : IO Unit := do
      sink.write ((print (.object members)).push 10)
      sink.flush
    unwritten := if (← out.toBaseIO) matches .ok _ then 0 else lost + 1
    events.done.modify (· + 1)
  write events sink unwritten

def start (sink : IO.FS.Stream) (wall : IO Nat) : IO Events := do
  let events : Events :=
    { box := ← Std.Mutex.new {}, came := ← Std.Condvar.new, done := ← IO.mkRef 0, wall }
  discard <| IO.asTask (prio := .dedicated) (events.write sink 0)
  return events

/-- Until all is out that was told by now, `milliseconds` at most. -/
def flush (events : Events) (milliseconds : Nat) : IO Unit := do
  let told ← events.box.atomically do return (← get).told
  let last := (← IO.monoMsNow) + milliseconds
  repeat
    if told ≤ (← events.done.get) ∨ last ≤ (← IO.monoMsNow) then break
    IO.sleep 2

end Events
end Fvapi.Serve
