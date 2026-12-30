import tests.store.cost.Gauge

/-! What the engine's operations cost (`docs/contracts/U4B-cost.md` § 1), on the running system, in
`FVAPI_NATIVE_DIR`, else `/dev/shm` or `/tmp`; its bars: `bars.py`.
  fvapi-store-bench latency COUNT          submit to answer in ms, 1 | 8 | 64 callers
  fvapi-store-bench resident COUNT         what COUNT small requests keep in memory
  fvapi-store-bench commits COUNT          CPU of a commit, one caller, one generation a request
  fvapi-store-bench fill DIR KIND COUNT    a store to open: distinct | repeated | checkpointed
  fvapi-store-bench open DIR KIND          CPU + memory of its opening, in a process of its own
  fvapi-store-bench pages DIR KIND         CPU of a first + a next page of each collection -/
namespace tests.store.cost

open Fvapi.Json Fvapi.Sys Fvapi.Store tests.store.native tests.store.native.Engine

/-- Every caller sends the next one when the last is answered; a run takes what has come in. -/
private def crowd (callers count : Nat) (one : (who n : Nat) → IO Unit) : IO Unit := do
  let tasks ← (List.range callers).mapM fun who => IO.asTask (prio := .dedicated) do
    for n in [0:count / callers] do one who n
  for task in tasks do IO.ofExcept (← IO.wait task)

def latency (count : Nat) (root : Files.RootPath) : IO Unit := do
  for callers in [1, 8, 64] do
    let engine ← plain { root with name := s!"{root.name}-{callers}" }
    let times ← IO.mkRef (List.replicate callers ([] : List Nat))
    let start ← IO.monoNanosNow
    crowd callers count fun who n => do
      let submission := small s!"c{who}.{n}"
      let first ← IO.monoNanosNow
      expect "a request" "created" (← ask engine submission)
      let time := (← IO.monoNanosNow) - first
      times.modify fun times => times.modify who (time :: ·)
    let whole := (← IO.monoNanosNow) - start
    let runs := (← engine.health).generation
    let sorted := (← times.get).flatten.toArray.qsort (· < ·)
    IO.println s!"latency callers={callers} requests={sorted.size} runs={runs} \
      p50={ms (percentile sorted 50)}ms p99={ms (percentile sorted 99)}ms \
      max={ms (percentile sorted 100)}ms per_second={sorted.size * 1000000000 / whole}"
    ended engine

/-- In four parts, each read at rest: the first also pays for the room that a run takes + the
allocator keeps. -/
def resident (count : Nat) (root : Files.RootPath) : IO Unit := do
  let engine ← plain root
  atRest
  let mut before ← memory "VmRSS"
  let mut stored := (← engine.health).bytes
  let mut objects := (← engine.health).objects
  let requests := count / 256 * 64
  for part in [0:4] do
    let start ← IO.monoMsNow
    crowd 64 requests fun who n => do
      expect "a request" "created" (← ask engine (small s!"c{who}.{part}.{n}"))
    let answered ← memory "VmRSS"
    let seconds := ((← IO.monoMsNow) - start) / 1000
    atRest
    let now ← memory "VmRSS"
    let health ← engine.health
    let kept := Int.ofNat now - before
    IO.println s!"resident requests={(part + 1) * requests} generations={health.generation} \
      stored_per_request={(health.bytes - stored) / requests} \
      objects_per_request={(health.objects - objects) / requests} \
      resident_per_request={kept / requests} ratio={kept * 100 / (health.bytes - stored)}% \
      process={now / 1048576}MiB at_the_last_answer={answered / 1048576}MiB seconds={seconds}"
    (← IO.getStdout).flush
    before := now
    stored := health.bytes
    objects := health.objects
  ended engine

/-- The children of the nodes on a directory's last path = of those that its last append wrote. -/
private partial def lastPath : Directory → Nat
  | .leaf _ _ _ blocks => blocks.length
  | .branch _ _ _ _ _ children => children.length + (children.getLast?.map lastPath).getD 0

private def mean (commits : Array (Nat × Nat)) : Nat :=
  commits.foldl (fun sum commit => sum + commit.2) 0 / commits.size.max 1

/-- ns a child, by least squares over the commits. -/
private def slope (commits : Array (Nat × Nat)) : Int :=
  let (x, y, xx, xy) := commits.foldl (fun (x, y, xx, xy) (children, time) =>
    (x + children, y + time, xx + children * children, xy + children * time))
    ((0, 0, 0, 0) : Int × Int × Int × Int)
  let n := Int.ofNat commits.size
  (n * xy - x * y) / (n * xx - x * x)

/-- In eight parts, then the last three eighths + the slope over the children written. A commit's
CPU = all that the process used between two answers: what the owner still does behind an answer
falls to the next. -/
def commits (count : Nat) (root : Files.RootPath) : IO Unit := do
  let engine ← plain root
  let mut commits := #[]
  let mut last ← cpu
  for n in [0:count] do
    expect "a request" "created" (← ask engine (small s!"c.{n}"))
    let now ← cpu
    let children ← view engine fun pin =>
      let layout := pin.root.layout
      [layout.requests, layout.answers, layout.changes].foldl
        (fun sum head => sum + (head.root.map lastPath).getD 0) 0
    commits := commits.push (children, now - last)
    last := now
  let each := count / 8
  for part in [0:8] do
    let some' := commits.extract (part * each) ((part + 1) * each)
    IO.println s!"commits to={(part + 1) * each} cpu_us={mean some' / 1000} \
      children={some'.foldl (fun sum commit => sum + commit.1) 0 / each}"
  let health ← engine.health
  let late := commits.extract (count * 5 / 8)
  IO.println s!"commits last={late.size} cpu_us={mean late / 1000} ns_per_child={slope commits} \
    stored={health.bytes} objects={health.objects} process={(← memory "VmRSS") / 1048576}MiB"
  ended engine

/-- The limits that a store of this kind is filled + opened with. With a tail that ends, a due
checkpoint is charged for the index parts that it writes again. -/
private def limitsOf (kind : String) : Limits :=
  if kind == "checkpointed" then { limits with batchRetainedBytes := limits.queueRetainedBytes }
  else endless

/-- 64 callers: requests that differ, or one lookup miss again and again (one row, a revision for
each). -/
def fill (root : Files.RootPath) (kind : String) (count : Nat) : IO Unit := do
  let engine ← plain root (limitsOf kind)
  let state ← view engine fun pin => pin.root.state
  crowd 64 count fun who n => do
    let tag := s!"c{who}.{n}"
    if kind == "repeated" then
      expect "a miss" "answer" (← ask engine (miss tag "absent" state))
    else expect "a request" "created" (← ask engine (small tag))
  let health ← engine.health
  IO.println s!"fill kind={kind} requests={count / 64 * 64} generations={health.generation} \
    stored={health.bytes} objects={health.objects}"
  ended engine

def reopen (root : Files.RootPath) (kind : String) : IO Unit := do
  let outside ← Engine.Outside.system
  let base ← memory "VmRSS"
  let first ← ticks
  let start ← IO.monoMsNow
  let engine ← told "open" (← Engine.open'
    { root, limits := limitsOf kind, inboxEntries := 4096, inboxBytes := 268435456 } outside)
  let whole := (← IO.monoMsNow) - start
  let used := (← ticks) - first
  let peak ← memory "VmHWM"
  let now ← memory "VmRSS"
  let health ← engine.health
  IO.println s!"open kind={kind} generations={health.generation} objects={health.objects} \
    stored={health.bytes} cpu_ms={used} wall_ms={whole} start={base / 1048576}MiB \
    peak={peak / 1048576}MiB process={now / 1048576}MiB ratio={peak * 100 / now}% \
    above_the_start={(peak - base) * 100 / health.bytes}%"
  ended engine

/-- A first + a next page of each collection in a store that `fill` left. -/
def pages (root : Files.RootPath) (kind : String) : IO Unit := do
  let engine ← told "open" (← Engine.open' {
    root, inboxEntries := 4096, inboxBytes := 268435456, limits := { limitsOf kind with
      cursorHandles := 4096, cursorBytes := maxNumber, pinnedBytes := maxNumber } }
    (← Engine.Outside.system))
  pageCosts engine
  ended engine

def run (args : List String) : IO UInt32 := do
  let named (path : String) : IO Files.RootPath := do
    let some root := Files.RootPath.ofString? path | throw (IO.userError s!"no path: {path}")
    return root
  let fresh (measure : Files.RootPath → IO Unit) : IO Unit := do
    let memory := if ← System.FilePath.isDir "/dev/shm" then "/dev/shm" else "/tmp"
    let base := (← IO.getEnv "FVAPI_NATIVE_DIR").getD memory
    let directory := s!"{base}/fvapi-bench-{Fvapi.Hash.hex (← IO.getRandomBytes 8)}"
    IO.FS.createDirAll directory
    try measure ⟨directory, "store"⟩ finally IO.FS.removeDirAll directory
  let number (text : String) : IO Nat := do
    let some count := text.toNat? | throw (IO.userError s!"no number: {text}")
    return count
  match args with
  | ["latency", count] => fresh (latency (← number count))
  | ["resident", count] => fresh (resident (← number count))
  | ["commits", count] => fresh (commits (← number count))
  | ["fill", path, kind, count] => fill (← named path) kind (← number count)
  | ["open", path, kind] => reopen (← named path) kind
  | ["pages", path, kind] => pages (← named path) kind
  | _ => throw (IO.userError
      "latency | resident | commits | fill | open | pages, see the file's head")
  return 0

end tests.store.cost

/-- An engine that a failed measurement left open keeps a thread: `main` would wait for it. -/
def main (args : List String) : IO Unit := do
  let rc ← try tests.store.cost.run args catch error =>
    IO.println s!"FAIL {error}"
    pure 1
  (← IO.getStdout).flush
  IO.Process.exit rc.toUInt8
