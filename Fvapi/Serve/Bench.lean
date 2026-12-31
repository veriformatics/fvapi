import Fvapi.Check.Answer
import Fvapi.Serve.Events
import Std.Sync.Mutex

/-! The workers of a running service (`docs/contracts/U10-check.md` D5): started before the store is
open, for a `fork` stops every thread as long as this process is large; one that ends is not
started again. They run what a check needs; what comes back is judged here. -/
namespace Fvapi.Serve

open Fvapi.Check (Done Ended Ground Job Tried)
open Fvapi.Json

private abbrev Pipes : IO.Process.StdioConfig :=
  { stdin := .piped, stdout := .piped, stderr := .piped }

structure Bench where
  private mk ::
  /-- Those that wait for an order. -/
  private free : Std.Mutex (List (IO.Process.Child Pipes))
  /-- How many go on, as far as is known. -/
  private left : IO.Ref Nat
  private events : Events

namespace Bench

/-- How many there are at the start. -/
def workers : Nat := 2

/-- Checks at a time. -/
def places (bench : Bench) : BaseIO Nat := bench.left.get

/-- Its one word (D2), then whatever comes, unread: a full pipe would stop it. -/
private def listen (events : Events) (child : IO.Process.Child Pipes) : IO Unit := do
  if let some ground := Ground.read (← child.stderr.getLine).toUTF8 then
    events.tell "certificates" [("usable", .bool ground.causes.isEmpty),
      ("causes", .arr (ground.causes.map .str))]
  repeat if (← child.stderr.read 4096).isEmpty then break

def start (events : Events) (state : String) : IO Bench := do
  let program := (← IO.appPath).toString
  let mut free := []
  for _ in [0:workers] do
    let child ← IO.Process.spawn { Pipes with
      cmd := "nice"
      args := #["-n", "19", program, "serve", "--worker", state]
      setsid := true }
    discard <| IO.asTask (prio := .dedicated) (listen events child)
    free := child :: free
  return { free := ← Std.Mutex.new free, left := ← IO.mkRef workers, events }

/-- What the runs of an earlier service left goes. Only for who has the store: nobody else has an
order in hand here then. At a first start no worker may have made their directory yet. -/
def sweep (state : String) : IO Unit := do
  unless ← (Check.runs state).pathExists do return
  for one in ← (Check.runs state).readDir do
    if one.fileName.length = 32 ∧ (← one.path.symlinkMetadata).type == .dir then
      IO.FS.removeDirAll one.path

/-- Nobody takes its place: there is one check fewer at a time from now on. -/
private def ended (bench : Bench) (child : IO.Process.Child Pipes) (why : String) :
    IO Unit := do
  bench.left.modify (· - 1)
  bench.events.tell "worker" [("why", .str why)]
  try child.kill catch _ => pure ()
  discard <| IO.asTask (prio := .dedicated) child.wait

/-- What the act gives, unless `over` or the worker ends first. -/
private partial def awaited {α : Type} (act : Task (Except IO.Error (Option α)))
    (over : IO Bool) : IO (Except String α) := do
  if ← IO.hasFinished act then
    match act.get with
    | .ok (some value) => return .ok value
    | _ => return .error "ended"
  if ← over then return .error "late"
  IO.sleep 2
  awaited act over

private partial def exactly (stream : IO.FS.Handle) (count : Nat) (there : ByteArray := .empty) :
    IO (Option ByteArray) := do
  if count ≤ there.size then return some there
  let more ← stream.read (count - there.size).toUSize
  if more.isEmpty then return none
  exactly stream count (there ++ more)

/-- What a worker says of the program: its end, then the line. Its word alone counts for nothing,
so the room for a line that no answer could have is not taken. -/
def told (out : IO.FS.Handle) : IO (Option (Ended × ByteArray)) := do
  let some ended := Ended.read (← out.getLine).toUTF8 | return Option.none
  if Check.longest < ended.bytes then return Option.none
  let some line ← exactly out ended.bytes | return Option.none
  return some (ended, line)

/-- One order, by a worker that is free. A certificate is awaited where the program's line counts +
a budget was given, as the worker itself decides it. -/
def run (bench : Bench) (job : Job) (input : ByteArray) (over : IO Bool) : IO Done := do
  let child? ← bench.free.atomically <| modifyGet fun
    | child :: rest => (some child, rest)
    | [] => (Option.none, [])
  let some child := child? | return .none
  let back : IO Unit := bench.free.atomically <| modify (child :: ·)
  let first ← IO.asTask (prio := .dedicated) do
    child.stdin.write job.line
    child.stdin.write input
    child.stdin.flush
    told child.stdout
  match ← awaited first over with
  | .error why => bench.ended child why; return .lost
  | .ok (ended, line) =>
    if ended.why.isSome ∨ job.budget = 0 ∨ (Check.taken line).isNone then
      back
      return .ran ended line none
    let second ← IO.asTask (prio := .dedicated) do
      return Tried.read (← child.stdout.getLine).toUTF8
    match ← awaited second over with
    | .ok tried => back; return .ran ended line (some tried)
    | .error why => bench.ended child why; return .ran ended line none

/-- They have nothing more to do; one that has an order in hand ends with its check. -/
def stop (bench : Bench) : IO Unit := do
  for child in ← bench.free.atomically <| modifyGet fun free => (free, []) do
    try child.kill catch _ => pure ()

end Bench
end Fvapi.Serve
