import Fvapi.Check.Certify
import Fvapi.Client.Hands
import Fvapi.Sys.Net

/-! `fvapi serve --worker` + `--certify` (`docs/contracts/U10-check.md` B3, B4, D): a checker's
program is run, a certificate made + held against comparator + kernels, outside the process that
serves. What a line of theirs means is decided there (`Fvapi.Serve.Bench`). -/
namespace Fvapi.Check.Worker

open Fvapi.Client (Settings.builtProfile Settings.readProfile)
open Fvapi.Verify (Profile)
open System (FilePath)

/-! ## Places below the state -/

def programs (state : FilePath) : FilePath := state / "programs"

/-! ## The program (B) -/

/-- No crash of this process, or of any that it starts, leaves a dump: a caller's bytes lie in their
memory. A limit of 1 = the kernel's own word for none; behind 0 it hands all of it to a collector
that is a program. One that listens at a socket minds no limit at all: so a crash is tried. It
throws where none of that keeps a dump back; a filter takes the memory out of one all the same. -/
def undumped : IO Unit := do
  IO.FS.writeFile "/proc/self/coredump_filter" "0"
  let own := toString (← IO.Process.getPID)
  let set ← IO.Process.output { cmd := "prlimit", args := #["--core=1:1", "--pid", own] }
  unless set.exitCode = 0 do
    throw (.userError ("a crash would leave a dump: the limit for one cannot be set to 1 " ++
      s!"(a hard limit of 0 keeps none back): {set.stderr.trimAscii}"))
  let tried ← IO.Process.output {
    cmd := "bash"
    args := #["-c", "bash -c 'kill -SEGV $$'; exit 0"]
    env := #[("LC_ALL", some "C")] }
  let says (words : String) := 1 < (tried.stderr.splitOn words).length
  unless says "Segmentation fault" && !says "core dumped" do
    throw (.userError ("a crash leaves a dump here (/proc/sys/kernel/core_pattern): " ++
      s!"{tried.stderr.trimAscii}"))

/-- Everything that the program may touch, + for how long. Where memory runs out the kernel ends it
before the service, which holds the store. -/
def sandbox (program input : FilePath) : Array String :=
  #["-k", "1", "10", "choom", "-n", "1000", "--", "prlimit", "--cpu=10", "--as=4294967296",
    "--fsize=0", "bwrap", "--unshare-user", "--unshare-all", "--disable-userns",
    "--die-with-parent", "--new-session", "--cap-drop", "ALL", "--clearenv", "--dev", "/dev",
    "--setenv", "LEAN_ABORT_ON_PANIC", "1", "--setenv", "LEAN_NUM_THREADS", "1",
    "--setenv", "LC_ALL", "C", "--ro-bind", "/usr", "/usr",
    "--symlink", "usr/lib64", "/lib64", "--symlink", "usr/lib", "/lib",
    "--ro-bind", program.toString, "/program", "--ro-bind", input.toString, "/input",
    "--chdir", "/", "/usr/bin/bash", "-c",
    "exec /usr/bin/prlimit --nproc=16 --stack=268435456 /program 2>/dev/null"]

/-- Up to so many bytes + one more; the rest is not waited for. -/
private def most (stream : IO.FS.Handle) (count : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  while out.size ≤ count do
    let more ← stream.read (count + 1 - out.size).toUSize
    if more.isEmpty then break
    out := out ++ more
  return out

/-- What the program wrote, or a word for its end. -/
def execute (program input : FilePath) : IO (Option String × ByteArray) := do
  unless ← program.pathExists do return (some "missing", .empty)
  let began ← IO.monoMsNow
  let child ← IO.Process.spawn {
    cmd := "timeout"
    args := sandbox program input
    stdin := .null
    stdout := .piped
    stderr := .piped
    setsid := true }
  -- The program's own words go nowhere: these are the sandbox's.
  let said ← IO.asTask (most child.stderr 4096) .dedicated
  let out ← most child.stdout longest
  if longest < out.size then
    try child.kill catch _ => pure ()
    discard child.wait
    return (some "output", .empty)
  let exit ← child.wait
  let quiet := (← IO.wait said).toOption.all (·.isEmpty)
  -- `timeout` says 137 of its own last word + of a kill by somebody else.
  let over := 10000 ≤ (← IO.monoMsNow) - began
  let why := if !quiet then some "sandbox"
    else if exit = 124 ∨ (exit = 137 ∧ over) then some "time"
    else if 128 < exit then some "signal"
    else if exit ≠ 0 then some "status"
    else none
  return (why, if why.isNone then out else .empty)

/-! ## A certificate, in a process of its own (C, D1, D3) -/

def builtIn : Except String Profile :=
  Settings.readProfile Verify.sha256Hex .service Settings.builtProfile.toUTF8

/-- The run's directory holds the errand, the input, the program's line. -/
private def certified (state folder : FilePath) (began : Nat) : IO Tried := do
  let failed (causes : List String) : IO Tried :=
    return ⟨causes, none, (← IO.monoMsNow) - began⟩
  let some errand := Errand.read (← IO.FS.readBinFile (folder / "errand")) | failed ["errand"]
  let some (verdict, output) := taken (← IO.FS.readBinFile (folder / "line")) | failed ["errand"]
  let .ok profile := builtIn | failed ["profile_mismatch"]
  let input ← IO.FS.readBinFile (folder / "input")
  let held ← IO.mkRef { folder }
  match ← Client.Hands.perform held
      (certifying state.toString profile errand input verdict output) with
  | .ok (.ok sha256) => return ⟨[], some sha256, (← IO.monoMsNow) - began⟩
  | .ok (.error causes) => failed causes
  | .error _ => failed ["lost"]

/-- One line, whatever happens but a kill. The kernel ends this process + what it starts first,
where memory runs out. -/
def certify (state folder : FilePath) : IO UInt32 := do
  discard <| Sys.Net.forget none
  let began ← IO.monoMsNow
  try IO.FS.writeFile "/proc/self/oom_score_adj" "1000" catch _ => pure ()
  let tried ← try certified state folder began
    catch _ => pure ⟨["exception"], none, (← IO.monoMsNow) - began⟩
  let out ← IO.getStdout
  out.write tried.line
  out.flush
  return 0

/-! ## What every certificate rests on (D2) -/

/-- The Lean installation, or why no certificate can be made here. No other one than the helper's:
what PATH has is a caller's choice, never the service's. -/
def ground (state : FilePath) : IO (Except (List String) String) := do
  let .ok profile := builtIn | return .error ["profile_mismatch"]
  match ← Client.Hands.builtWith with
  | none => return .error ["tool_missing"]
  | some release =>
    let held ← IO.mkRef { folder := runs state }
    let (problems, causes) ← Client.Hands.host held usualAxioms profile release
    if problems.isEmpty then return .ok release
    else return .error (if causes = [] then ["profile_mismatch"] else causes)

/-! ## The worker (D5) -/

private def fresh (state : FilePath) : IO FilePath := do
  let name := Hash.hex (← IO.getRandomBytes 16)
  let folder := runs state / name
  Client.Hands.own folder
  return folder

/-- Every process whose arguments name this directory: a run's name is no other's. -/
private def those (folder : FilePath) : IO (Array String) := do
  let mut found := #[]
  for one in ← ("/proc" : FilePath).readDir do
    if one.fileName.all Char.isDigit then
      let said ← try IO.FS.readFile (one.path / "cmdline") catch _ => pure ""
      if 1 < (said.splitOn folder.toString).length then found := found.push one.fileName
  return found

/-- Checkers sit in sessions of their own + keep nothing open that is not theirs: where the
certificate's process was killed they go on. No other one begins beside them. -/
private def finish (folder : FilePath) : IO Unit := do
  for _ in [0:100] do
    let left ← those folder
    if left.isEmpty then return
    discard <| IO.Process.output { cmd := "kill", args := #["-KILL"] ++ left }
    IO.sleep 10

private def certificate (state folder : FilePath) (job : Job) (line : ByteArray)
    (ground : Task (Except IO.Error (Except (List String) String))) : IO Tried := do
  let began ← IO.monoMsNow
  let last := began + job.budget
  let failed (causes : List String) : IO Tried :=
    return ⟨causes, none, (← IO.monoMsNow) - began⟩
  while !(← IO.hasFinished ground) do
    if last ≤ (← IO.monoMsNow) then return ← failed ["late"]
    IO.sleep 20
  match ground.get with
  | .error _ => failed ["host"]
  | .ok (.error causes) => failed causes
  | .ok (.ok release) =>
    IO.FS.writeBinFile (folder / "line") line
    IO.FS.writeBinFile (folder / "errand") (Errand.line {
      archive := job.archive
      checker := job.checker
      release
      until' := last })
    let left := last - (← IO.monoMsNow)
    let child ← IO.Process.spawn {
      cmd := "timeout"
      args := #["-k", "1", Verify.Replay.seconds (left + 1000), "flock",
        (runs state / "turn").toString, (← IO.appPath).toString, "serve", "--certify",
        state.toString, folder.toString]
      stdin := .null
      stdout := .piped }
    let out ← most child.stdout Client.Helper.limit
    discard child.wait
    match Tried.read out with
    | some tried => return tried
    | none =>
      let why := if last ≤ (← IO.monoMsNow) then "late" else "lost"
      finish folder
      failed [why]

/-- An order: a line, then so many bytes. -/
private partial def exactly (stream : IO.FS.Stream) (count : Nat) (have' : ByteArray := .empty) :
    IO ByteArray := do
  if count ≤ have'.size then return have'
  let more ← stream.read (count - have'.size).toUSize
  if more.isEmpty then return have'
  exactly stream count (have' ++ more)

/-- Until nobody orders any more: the run's directory, the program, its end told, the certificate,
its end told. -/
partial def work (state : FilePath)
    (ground : Task (Except IO.Error (Except (List String) String))) : IO UInt32 := do
  let orders ← IO.getStdin
  let out ← IO.getStdout
  let some job := Job.read (← orders.getLine).toUTF8 | return 0
  let input ← exactly orders job.bytes
  if input.size ≠ job.bytes then return 0
  let began ← IO.monoMsNow
  let place ← (fresh state).toBaseIO
  let (why, line) ← try
      let folder ← IO.ofExcept place
      IO.FS.writeBinFile (folder / "input") input
      execute (programs state / job.archive / "program") (folder / "input")
    catch _ => pure (some "sandbox", .empty)
  out.write (Ended.line ⟨why, line.size, (← IO.monoMsNow) - began⟩)
  out.write line
  out.flush
  if let .ok folder := place then
    -- Only a line that counts gets a certificate; the service reads the same one.
    if why.isNone ∧ job.budget ≠ 0 ∧ (taken line).isSome then
      let tried ← try certificate state folder job line ground
        catch _ => pure ⟨["exception"], none, 0⟩
      out.write tried.line
      out.flush
    try IO.FS.removeDirAll folder catch _ => pure ()
  work state ground

/-- `fvapi serve --worker STATE`. Its one word on standard error = what D2 found. -/
def run (state : FilePath) : IO UInt32 := do
  -- Where this runtime has no memory left it ends, though a thread waits for an order.
  discard <| Sys.Net.forget none
  Client.Hands.own (runs state)
  let looked ← IO.asTask (ground state) .dedicated
  discard <| IO.mapTask (t := looked) fun found => do
    let causes := match found with
      | .ok (.ok _) => []
      | .ok (.error causes) => causes
      | .error _ => ["host"]
    let words ← IO.getStderr
    words.write (Ground.line ⟨causes⟩)
    words.flush
  let code ← try work state looked catch _ => pure 0
  -- At once: the look at the installation takes half a minute, + nobody is left to hear of it.
  Sys.Net.exit code.toUInt8
  return code

end Fvapi.Check.Worker
