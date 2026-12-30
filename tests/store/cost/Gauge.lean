import tests.store.native.Rig

/-! What a measurement reads of its own process: times, CPU, memory. -/
namespace tests.store.cost

open Fvapi.Json Fvapi.Store tests.store.native tests.store.native.Engine

def percentile (sorted : Array Nat) (percent : Nat) : Nat :=
  sorted[(sorted.size * percent / 100).min (sorted.size - 1)]?.getD 0

def ms (nanos : Nat) : String :=
  let tenths := nanos / 100000
  s!"{tenths / 10}.{tenths % 10}"

/-- The CPU of this process' threads in ns, one of them left out; a thread that has ended is no
longer in it. -/
def cpu (but : String := "") : IO Nat := do
  let mut sum := 0
  for thread in ← System.FilePath.readDir "/proc/self/task" do
    if thread.fileName == but then continue
    let text ← try IO.FS.readFile (thread.path / "schedstat") catch _ => pure ""
    sum := sum + ((text.splitOn " ").head?.bind String.toNat?).getD 0
  return sum

/-- Of all threads but this one. -/
def others : IO Nat := do
  let this ← IO.FS.realPath "/proc/thread-self"
  cpu (this.fileName.getD "")

/-- Waits until the process does nothing more: an answer leaves its batch before the owner has given
the memory of that batch + of the state before it back. -/
def atRest : IO Unit := do
  let mut last ← cpu
  let mut busy := true
  while busy do
    IO.sleep 100
    let now ← cpu
    busy := now > last + 2000000
    last := now

/-- The CPU of this process in ms, threads that have ended included; in steps of 10 ms. -/
def ticks : IO Nat := do
  let text ← IO.FS.readFile "/proc/self/stat"
  let rest := ((text.splitOn ") ").getLast?.getD "").splitOn " "
  let nth (n : Nat) := (rest[n]?.bind String.toNat?).getD 0
  return (nth 11 + nth 12) * 10

/-- A first + a next page of each collection at a fixed number of items: the mean CPU of eight. -/
def pageCosts (engine : Engine) : IO Unit := do
  let state ← view engine fun pin => pin.root.state
  let some row := state.revisions.getLast? | throw (IO.userError "no row")
  let since (n : Nat) := Value.object [("since", .int n)]
  let queries : List (String × String × Value) := [("rows", "rows", .object []),
    ("rows queued", "rows", .object [("state", .str "queued")]),
    ("answers", "answers", .object []), ("requests", "requests", .object []),
    ("changes from 0", "changes", since 0),
    ("the last 10 changes", "changes", since (state.revisions.length - 10)),
    ("attempts", "attempts", .object [("row", .str row.id), ("revision", .int row.revision)]),
    ("catalog", "catalog", .object [])]
  let timed (act : IO Value) : IO (Value × Nat) := do
    let first ← cpu
    let mut last := Value.null
    for _ in [0:8] do last ← act
    return (last, ((← cpu) - first) / 8000)
  for (name, collection, filter) in queries do
    for limit in [10, 1000] do
      let query : Engine.Query :=
        { caller := founder, collection, filter, limit, budget := 1048576 }
      let (page, first) ← timed do must name (← engine.page query)
      let items := arrayAt page (if collection == "changes" then "rows" else "items")
      let next ← match member page "next_cursor" with
        | some (.str cursor) => do
          let (_, next) ← timed do must name (← engine.continuePage cursor query)
          pure s!" next_us={next}"
        | _ => pure ""
      IO.println s!"page of={name} revisions={state.revisions.length} limit={limit} \
        items={items.length} first_us={first}{next}"

/-- `FVAPI_LOAD_PLANT` = a defect that a check must find. -/
def planted (name : String) : IO Bool :=
  return (← IO.getEnv "FVAPI_LOAD_PLANT") == some name

/-- A new high-water mark from here on. -/
def freshPeak : IO Unit := IO.FS.writeFile "/proc/self/clear_refs" "5"

end tests.store.cost
