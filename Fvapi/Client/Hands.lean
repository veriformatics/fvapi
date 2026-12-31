import Fvapi.Bundle.Unpack
import Fvapi.Check.Order
import Fvapi.Client.Run
import Fvapi.Hash.Sha256
import Fvapi.Serve.Pieces
import Fvapi.Verify.Host
import Fvapi.Verify.Replay.Process
import Std.Time

/-! The questions of a run, asked of this machine (contract U9 B1, C, D1, D6–D8, E3). What an
answer means is the flow's business; here stands how files are looked up + programs are started. -/
namespace Fvapi.Client.Hands

open Fvapi.Bundle (Bytes Content Listed)
open Fvapi.Sys
open Fvapi.Verify (Problem Profile Recheck.request Recheck.modeOf Recheck.pinProblems)
open System (FilePath)

abbrev Helping := IO.Process.Child { stdin := .piped, stdout := .piped }

/-- What a run holds of the machine until it ends. -/
structure Held where
  cache : FilePath := ""
  /-- The run's own directory (C2). -/
  folder : FilePath := ""
  /-- The descriptors that keep its lock. -/
  locks : Files.Table := ∅
  helper : Option Helping := none
  tools : Option FvaRecheck.Tools := none

abbrev Run := IO.Ref Held

/-- Unix time in milliseconds. -/
def now : IO Nat :=
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat

def environment : IO (List (String × String)) := do
  let names := ["FVAPI_URL", "FVAPI_KEY_FILE", "FVAPI_CA", "FVAPI_PROFILE", "FVAPI_CACHE",
    "FVAPI_JOBS", "FVAPI_LEAN_SYSROOT", "XDG_CONFIG_HOME", "XDG_CACHE_HOME", "HOME"]
  names.filterMapM fun name => do
    return ((← IO.getEnv name).filter (!·.isEmpty)).map fun value => (name, value)

private def reading (path : String) (read : IO Bytes) : IO Text := do
  match ← read.toBaseIO with
  | .ok bytes => return .bytes bytes
  | .error (.noFileOrDirectory ..) =>
    match ← (FilePath.symlinkMetadata path).toBaseIO with
    | .ok _ => return .unreadable "a link to nothing"
    | .error _ => return .missing
  | .error why => return .unreadable (toString why)

def text (path : String) : IO Text := reading path (IO.FS.readBinFile path)

/-- Up to one byte more than a checker takes; a pipe will do. -/
def input (path : String) : IO Text := reading path do
  let most := inputLimit + 1
  let file ← IO.FS.Handle.mk path .read
  let mut out := ByteArray.empty
  while out.size < most do
    let more ← file.read (most - out.size).toUSize
    if more.isEmpty then break
    out := out ++ more
  return out

/-! ### Below a directory that the caller names: no link on the way (D1) -/

private abbrev Walk := ExceptT String (StateT Files.Table IO)

private def call (what : String) (one : Files.Call) : Walk Files.Reply := do
  let (reply, table) ← Files.perform (← get) one
  set table
  match reply with
  | some (.errno 2) => throw s!"{what} is not there"
  | some (.errno 20) | some (.errno 40) => throw s!"{what} lies behind a link or a file"
  | some (.errno number) => throw s!"{what} cannot be read: errno {number}"
  | some reply => return reply
  | none => throw s!"{what} cannot be read"

private def opened (what : String) (one : Files.Call) : Walk Nat := do
  let .opened number ← call what one | throw s!"{what} cannot be opened"
  return number

/-- The regular file at `way` below the open directory `top`: its size, at most `most` bytes. -/
private def pull (top : Nat) (way : List String) (most : Nat) : Walk (Nat × Bytes) := do
  let what := "/".intercalate way
  let mut above := top
  let mut passed := []
  for name in way.dropLast do
    above ← opened what (.openAt above name .directory)
    passed := above :: passed
  let file ← opened what (.openAt above (way.getLast?.getD "") .read)
  let .facts facts ← call what (.stat file) | throw s!"{what} cannot be read"
  unless facts.kind = .regular do throw s!"{what} is no file"
  let mut bytes := ByteArray.empty
  repeat
    if most ≤ bytes.size then break
    let .bytes more ← call what (.read file (min 1048576 (most - bytes.size)))
      | throw s!"{what} cannot be read"
    if more.isEmpty then break
    bytes := bytes ++ more
  for number in file :: passed do discard (call what (.close number))
  return (facts.size, bytes)

/-- One byte more than a manifest may have, so that a longer one is told from a whole one. -/
def manifest (folder : String) : IO Text := do
  unless ← (FilePath.mk folder / "manifest.json").pathExists do return .missing
  let act : Walk Bytes := do
    return (← pull (← opened folder (.openParent folder)) ["manifest.json"] 4194305).2
  match (← act.run ∅).1 with
  | .ok bytes => return .bytes bytes
  | .error why => return .unreadable why

def files (folder : String) (listed : List Listed) : IO (Except String Content) := do
  if Bundle.Archive.limit < (listed.map (·.bytes)).sum then
    return .error "the manifest lists more than an archive holds"
  let act : Walk Content := do
    let top ← opened folder (.openParent folder)
    listed.mapM fun one => do
      let (size, bytes) ← pull top (one.path.splitOn "/") one.bytes
      unless size = one.bytes ∧ bytes.size = size do
        throw s!"{one.path} has {size} bytes, the manifest says {one.bytes}"
      return ⟨one.path, bytes⟩
  return (← act.run ∅).1

/-! ### The cache + the run's directory (C) -/

/-- For this user alone from now on; another user's directory cannot become that. -/
private def close (folder : FilePath) : IO Unit :=
  IO.setAccessRights folder { user := { read := true, write := true, execution := true } }

/-- A directory of the client's own, made where it is missing; a link is none. -/
def own (folder : FilePath) : IO Unit := do
  try IO.FS.createDir folder catch why =>
    unless (← folder.symlinkMetadata).type == .dir do throw why
  close folder

/-- The descriptors that keep the lock on a file of a directory; none if somebody has it. -/
private def locked (folder : FilePath) (name : String) : IO (Option Files.Table) := do
  let (some (.opened top), table) ← Files.perform ∅ (.openParent folder.toString) | return none
  let (some (.opened file), table) ← Files.perform table (.openAt top name .lock) | return none
  let (some .done, table) ← Files.perform table (.lock file) | return none
  return some table

/-- The name of a run's directory: 16 random bytes. -/
private def ranHere (name : String) : Bool :=
  name.length == 32 && name.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Has the run that this directory belongs to ended without taking it away? -/
private def abandoned (folder : FilePath) : IO Bool := do
  if ← (folder / "lock").pathExists then return (← locked folder "lock").isSome
  return 3600000 + 1000 * (← folder.metadata).modified.sec.toNat < (← now)

def start (held : Run) (cache : String) : IO (Except String Unit) := do
  let cache := (← IO.currentDir) / cache
  let runs := cache / "run"
  try
    IO.FS.createDirAll cache
    -- First it is left as it is where it is not the client's; behind the second look nobody else
    -- can put anything there.
    for act in [close cache, pure ()] do
      for one in ← cache.readDir do
        unless ["objects", "run"].contains one.fileName ∧
            (← one.path.symlinkMetadata).type == .dir do
          return .error s!"{cache} holds other things: the cache needs a directory of its own"
      act
    for folder in [cache / "objects", runs] do own folder
  catch
    | why@(.resourceExhausted ..) => throw why
    | why => return .error (toString why)
  -- Nothing but a run's own: a link would lead out of here, another name is somebody else's.
  for one in ← runs.readDir do
    try
      if ranHere one.fileName ∧ (← one.path.symlinkMetadata).type == .dir then
        if ← abandoned one.path then IO.FS.removeDirAll one.path
    catch _ => pure ()
  let folder := runs / Hash.hex (← IO.getRandomBytes 16)
  own folder
  held.modify ({ · with cache, folder })
  -- Nobody tries the lock before it is held: until then the file has another name.
  IO.FS.writeFile (folder / "lock.new") ""
  let some locks ← locked folder "lock.new"
    | throw (IO.userError
        s!"{folder} cannot be locked: the cache has to lie on a disk of this machine")
  IO.FS.rename (folder / "lock.new") (folder / "lock")
  held.modify ({ · with locks })
  return .ok ()

private def object (held : Run) (sha256 : String) : IO FilePath :=
  return objectPath (← held.get).cache.toString sha256

def kept (held : Run) (sha256 : String) : IO (Option Bytes) := do
  let path ← object held sha256
  try
    if Bundle.Archive.limit < (← path.metadata).byteSize.toNat then
      IO.FS.removeFile path
      return none
    return some (← IO.FS.readBinFile path)
  catch _ => return none

def keep (held : Run) (sha256 : String) (bytes : Bytes) : IO Unit := do
  let path ← object held sha256
  let fresh := (← held.get).folder / "object"
  IO.FS.writeBinFile fresh bytes
  IO.setAccessRights fresh { user := { read := true, write := true } }
  if let some above := path.parent then own above
  IO.FS.rename fresh path

def forget (held : Run) (sha256 : String) : IO Unit := do
  try IO.FS.removeFile (← object held sha256) catch _ => pure ()

/-- What the checkers read is written no more. -/
def settle (path : FilePath) : IO Unit :=
  IO.setAccessRights path { user.read := true, group.read := true, other.read := true }

private def pour (source : Unit → IO Bytes) (path : FilePath) : IO Unit := do
  let out ← IO.FS.Handle.mk path .write
  repeat
    let bytes ← source ()
    if bytes.isEmpty then break
    out.write bytes
  out.flush

def sum (path : FilePath) : IO Sum := do
  try return some (Hash.hex (← Hash.sha256File path), (← path.metadata).byteSize.toNat)
  catch _ => return none

/-- These objects of the cache, one behind the other, as this file of the run. -/
private def joined (held : Run) (name : String) (pieces : List String) : IO Sum := do
  let whole := (← held.get).folder / name
  let out ← IO.FS.Handle.mk whole .write
  for piece in pieces do out.write (← IO.FS.readBinFile (← object held piece))
  out.flush
  settle whole
  sum whole

def join (held : Run) (pieces : List String) : IO Sum := joined held "export" pieces

def source (held : Run) (pieces : List String) : IO Sum := joined held "source" pieces

def borrow (held : Run) (path : String) : IO (Except String (String × Nat)) := do
  let whole := (← held.get).folder / "export"
  try
    let source ← IO.FS.Handle.mk path .read
    pour (fun _ => source.read 1048576) whole
    settle whole
    return (← sum whole).elim (.error "its copy cannot be read") .ok
  catch why => return .error (toString why)

def sums (held : Run) : IO Sums := do
  let folder := (← held.get).folder
  let text (name : String) : IO (Option Bytes) :=
    return (← (IO.FS.readBinFile (folder / name)).toBaseIO).toOption
  let whole ← IO.asTask (sum (folder / "export"))
  let challenge ← sum (folder / "challenge")
  let canary ← sum (folder / "canary")
  let orders := (← text "challenge.json", ← text "canary.json")
  return { whole := ← IO.ofExcept (← IO.wait whole), challenge, canary, orders }

/-! ### curl (B1) -/

private def variables : IO (Array (String × Option String)) :=
  return #[("PATH", some ((← IO.getEnv "PATH").getD "")), ("LC_ALL", some "C")]

/-- One run in a directory of its own: what goes out waits there, what comes back counts up to
`most + 3` bytes; one that sends more is ended. -/
private def curl (held : Run) (one : Sent) (place : Nat) : IO Ended := do
  let folder := (← held.get).folder / s!"curl-{place}"
  own folder
  if let some body := one.body then IO.FS.writeBinFile (folder / "body") body
  if let some authority := one.authority then
    IO.FS.writeBinFile (folder / "ca.pem") authority
    own (folder / "none")
  let args : IO.Process.SpawnArgs := {
    cmd := "curl"
    args := #["-q", "--config", "-"]
    cwd := some folder
    env := ← variables
    inheritEnv := false
    stdin := .piped
    stdout := .piped
    stderr := .piped }
  match ← (IO.Process.spawn args).toBaseIO with
  | .error _ =>
    return { exit := 127, out := .empty, more := false, why := "curl cannot be started" }
  | .ok child =>
    let (stdin, child) ← child.takeStdin
    let why ← IO.asTask child.stderr.readToEnd .dedicated
    try stdin.write one.lines; stdin.flush catch _ => pure ()
    let mut out := ByteArray.empty
    let mut more := false
    repeat
      let chunk ← child.stdout.read 65536
      if chunk.isEmpty then break
      if one.most + 3 < out.size + chunk.size then
        more := true
        try child.kill catch _ => pure ()
        break
      out := out ++ chunk
    let exit ← child.wait
    let lines := ((← IO.wait why).toOption.getD "").trimAscii.toString.splitOn "\n"
    -- Behind its reason curl may go on with advice of several lines.
    let why := (lines.filter (·.startsWith "curl: (")).getLast? <|> lines.getLast?
    return { exit := exit.toNat, out, more, why := why.getD "" }

def send (held : Run) (runs : List Sent) : IO (List Ended) := do
  let runs := runs.zipIdx.map fun (one, place) => curl held one place
  return (← FvaRecheck.parallel 4 runs.toArray).toList

/-! ### The Lean installation + the helper (E3) -/

private def helper : IO FilePath := return ((← IO.appPath).parent.getD ".") / "fvapi-digest"

/-- Its own name, where a Lean installation lies at this path. -/
private def installation (path : String) : IO (Option String) := do
  try
    let root ← IO.FS.realPath path
    return if ← (root / "bin" / "lean").pathExists then some root.toString else none
  catch _ => return none

/-- The one that a program tells of. -/
private def toldBy (command : String) (args : Array String) : IO (Option String) := do
  try installation (← IO.Process.output { cmd := command, args }).stdout.trimAscii.toString
  catch _ => return none

/-- The one that the helper was built with. -/
def builtWith : IO (Option String) := do toldBy (← helper).toString #["--release"]

/-- The one that is asked for; else the one that this program was built with, else PATH's. -/
def release (asked : Option String) : IO (Except String String) := do
  match asked with
  | some path =>
    return ((← installation path).map .ok).getD
      (.error s!"FVAPI_LEAN_SYSROOT: {path} is no Lean installation")
  | none =>
    if let some root ← builtWith then return .ok root
    if let some root ← toldBy "lean" #["--print-prefix"] then return .ok root
    return .error "FVAPI_LEAN_SYSROOT is not set, and there is no lean on PATH"

private def spoiled (exit : UInt32) : String :=
  if exit = 124 ∨ exit = 137 then "the helper was stopped: it took more than its limits allow"
  else s!"the helper ended with status {exit} and no valid answer: code in the file may have " ++
    "written to standard output"

def state (held : Run) (file : String) (name : Option String) (release : String) :
    IO (Except (Unstated × String) Stated) := do
  let helper ← helper
  unless ← helper.pathExists do
    return .error (.digest .internal, DigestAnswer.detail s!"{helper} is missing")
  let child ← IO.Process.spawn {
    cmd := helper.toString
    args := #["--challenge", (← held.get).folder.toString, file] ++ name.toArray
    env := #[("FVAPI_LEAN_SYSROOT", some release)]
    stdin := .piped
    stdout := .piped }
  held.modify ({ · with helper := some child })
  let line ← try child.stdout.getLine catch _ => pure ""
  match Helper.readFirst line.toUTF8 with
  | some (.ok stated) => return .ok stated
  | first =>
    if first.isNone then try child.kill catch _ => pure ()
    let exit ← child.wait
    held.modify ({ · with helper := none })
    if let some (.error (cause, why)) := first then
      if exit = cause.exit then return .error (cause, why)
    return .error (.digest .internal, spoiled exit)

/-- The helper's last word on this order. Nothing may come behind it, + nobody waits for who writes
on: the pipe is full before he ends. -/
private def made (held : Run) (helper : Helping) (order : Bytes) :
    IO (Except (Unmade × String) Made) := do
  let folder := (← held.get).folder
  try
    helper.stdin.write order
    helper.stdin.flush
    let line ← helper.stdout.getLine
    let last := (← helper.stdout.read 1).isEmpty
    unless last do try helper.kill catch _ => pure ()
    let exit ← helper.wait
    held.modify ({ · with helper := none })
    match (Helper.readLast line.toUTF8).filter fun _ => last, exit with
    | some (.ok made), 0 =>
      for name in ["challenge", "canary", "challenge.json", "canary.json"] do
        if ← (folder / name).pathExists then settle (folder / name)
      return .ok made
    | some (.error (cause, why)), 1 => return .error (cause, why)
    | _, _ => return .error (.failed, spoiled exit)
  catch why => return .error (.failed, toString why)

private def challenge (held : Run) (wanted : Wanted) : IO (Except (Unmade × String) Made) := do
  let { folder, helper := some helper, .. } ← held.get
    | return .error (.failed, "the helper is gone")
  made held helper (Helper.order { wanted, whole := (folder / "export").toString })

/-- The helper's third mode (U10 C), over `input` in the run's directory. It runs no code of anybody
else, but a service wrote what it reads, + a type there can keep Lean's kernel busy without an end:
so it has the comparator's limits; in the foreground, for an interrupt from the terminal ends it
too. -/
def asked (held : Run) (one : Check.Asked) (profile : Profile) (release : String) :
    IO (Except (Unmade × String) Made) := do
  let folder := (← held.get).folder
  let path ← helper
  unless ← path.pathExists do return .error (.failed, s!"{path} is missing")
  try
    let child ← IO.Process.spawn {
      cmd := "timeout"
      args := #["--foreground", "-k", "1", Verify.Replay.seconds profile.comparatorMs, "prlimit",
        s!"--as={profile.memoryBytes}", path.toString, "--certificate", folder.toString]
      env := #[("FVAPI_LEAN_SYSROOT", some release)]
      stdin := .piped
      stdout := .piped }
    held.modify ({ · with helper := some child })
    made held child one.line
  catch why => return .error (.failed, s!"{path}: {why}")

private def stated (held : Run) (wanted : Answering) (certificate : Option String)
    (source : String) (profile : Profile) (release : String) :
    IO (Except (Unmade × String) Made) := do
  IO.FS.writeBinFile ((← held.get).folder / "input") wanted.input
  asked held {
    axioms := wanted.permitted
    certificate
    declaration := wanted.checker
    source
    output := wanted.output
    targets := wanted.targets
    verdict := wanted.verdict } profile release

/-! ### The host (D7) -/

/-- What the checks start by name. -/
def programs : List String :=
  ["bash", "bwrap", "env", "git", "kill", "prlimit", "setsid", "sha256sum", "timeout"]

def host (held : Run) (permitted : List String) (profile : Profile) (release : String) :
    IO (List Problem × List String) := do
  let lacking ← programs.filterM fun name => return (← FvaRecheck.findTool name).isNone
  unless lacking.isEmpty do
    return (lacking.map fun name => ⟨"PATH", s!"{name} is not there"⟩, ["tool_missing"])
  match ← FvaRecheck.Tools.resolve (Recheck.modeOf profile.recheck.mode) with
  | .error why => return ([⟨"sandbox", why⟩], ["sandbox_failed"])
  | .ok tools =>
    unless tools.notes.isEmpty do
      return (tools.notes.map fun note => ⟨"sandbox", note⟩, ["sandbox_failed"])
    held.modify ({ · with tools := some tools })
    try
      let problems ← Verify.checkHost release profile true
      let pins := Recheck.pinProblems profile (declared permitted)
      let causes ← Verify.hostCauses release profile problems
      return (problems ++ pins, causes ++ if pins.isEmpty then [] else ["profile_mismatch"])
    catch why => return ([⟨"toolchain", toString why⟩], ["profile_mismatch"])

/-- The helper's work beside the look at the host. -/
private def beside (held : Run) (permitted : List String) (profile : Profile) (release : String)
    (work : IO (Except (Unmade × String) Made)) : IO Ready := do
  let host ← IO.asTask (host held permitted profile release) .dedicated
  let made ← work
  let (problems, causes) ← IO.ofExcept (← IO.wait host)
  return { made, problems, causes }

def ready (held : Run) (wanted : Wanted) (profile : Profile) (release : String) : IO Ready :=
  beside held wanted.permitted profile release (challenge held wanted)

def answering (held : Run) (wanted : Answering) (profile : Profile) (release : String) :
    IO Ready := do
  let folder := (← held.get).folder
  beside held wanted.permitted profile release
    (stated held wanted (some (folder / "export").toString) (folder / "source").toString profile
      release)

/-- A worker has looked at the host when it began (U10 D2): its sandbox alone is found here. -/
def certify (held : Run) (wanted : Answering) (source : String) (profile : Profile)
    (release : String) : IO (Ready × Sum) := do
  let made ← stated held wanted none source profile release
  let whole := (← held.get).folder / "export"
  if made matches .ok _ then settle whole
  match ← FvaRecheck.Tools.resolve (Recheck.modeOf profile.recheck.mode) with
  | .error why =>
    return ({ made, problems := [⟨"sandbox", why⟩], causes := ["sandbox_failed"] }, ← sum whole)
  | .ok tools =>
    held.modify ({ · with tools := some tools })
    return ({ made, problems := [], causes := [] }, ← sum whole)

/-- U10 F2. -/
def place (held : Run) (state sha256 : String) : IO (Except String Sum) := do
  let bytes ← IO.FS.readBinFile ((← held.get).folder / "export")
  match ← Serve.Pieces.put state Serve.Pieces.certificates sha256 bytes with
  | none => return .ok (some (Verify.sha256Hex bytes, bytes.size))
  | some why => return .error why

/-! ### The checkers (D6, D8) -/

/-- `False` by `True.intro`: what no kernel may accept (`tests/client/canary.sh` writes it). -/
def falseProof : String := include_str "canary.ndjson"

/-- The comparator with nothing of the caller's environment but PATH, in an empty directory:
`lake env` of a project on another release names that release's programs there. -/
private def compare (held : Run) (order : Order) (label config challenge solution : String) :
    IO Ran := do
  let folder := (← held.get).folder
  let file (name : String) := (folder / name).toString
  let ended ← Verify.Replay.runProcess (folder / "empty") folder label order.profile.comparatorMs
    order.profile.memoryBytes "env"
    #["-i", s!"PATH={(← IO.getEnv "PATH").getD ""}", "LEAN_STACK_SIZE_KB=65536",
      "LEAN_NUM_THREADS=2", "LEAN_IMPORT_WORKERS=1", "LC_ALL=C",
      (Verify.resolve order.release order.profile.comparator.executable).toString, "comparator",
      "--config", file config, "--challenge-from-export", file challenge, "--solution-from-export",
      file solution]
  return { exit := ended.rc, late := ended.timedOut, stderr := ended.stderr }

/-- Half the cores, 1 at least, 3 at most. -/
private def usual : IO Nat := do
  let cores ← try return ((← IO.Process.output { cmd := "nproc" }).stdout.trimAscii.toNat?).getD 2
    catch _ => pure 2
  return max 1 (min 3 (cores / 2))

private def kernels (held : Run) (order : Order) (jobs : Nat) : IO (FvaRecheck.Outcome × Sum) := do
  let { folder, tools := some tools, .. } ← held.get
    | return (.infra [{ kind := .setup, msg := "no launcher" }] [] [], none)
  let canary := falseProof.toUTF8
  IO.FS.writeBinFile (folder / "false") canary
  let work := folder / "kernels"
  own work
  let request := Recheck.request order.profile order.axioms order.release work
    (some ⟨(folder / "export").toString, order.sha256⟩) order.profile.kernels
  let request := { request with
    profile := { request.profile with
      proofJobs := jobs
      canaryJobs := jobs }
    canaries := some {
      files := [{
        name := "false"
        sha256 := Verify.sha256Hex canary
        path := (folder / "false").toString }]
      known := []
      cache := none } }
  let outcome ← FvaRecheck.recheck request tools (FvaRecheck.Effects.real tools)
  -- The package's own copy: without a sandbox a kernel could write to it.
  return (outcome, ← sum (work / "fvaRecheck" / "stage" / "export"))

def check (held : Run) (order : Order) : IO Checks := do
  own ((← held.get).folder / "empty")
  let jobs ← order.jobs.getDM usual
  let compared := do
    let comparator ← compare held order "comparator" "challenge.json" "challenge" "export"
    let canary ← compare held order "comparator-canary" "canary.json" "canary" "canary"
    return (comparator, canary)
  if jobs ≤ 1 then
    let (comparator, canary) ← compared
    let (kernels, copy) ← kernels held order 1
    return { comparator, canary, kernels, copy }
  let beside ← IO.asTask compared .dedicated
  let (kernels, copy) ← kernels held order (jobs - 1)
  let (comparator, canary) ← IO.ofExcept (← IO.wait beside)
  return { comparator, canary, kernels, copy }

/-! ### A run -/

def answer (held : Run) : (question : Ask) → IO question.Answer
  | .environment => environment
  | .text path => text path
  | .input path => input path
  | .release asked => release asked
  | .start cache => start held cache
  | .manifest folder => manifest folder
  | .files folder listed => files folder listed
  | .state file name release => state held file name release
  | .kept sha256 => kept held sha256
  | .keep sha256 object => keep held sha256 object
  | .forget sha256 => forget held sha256
  | .join pieces => join held pieces
  | .source pieces => source held pieces
  | .borrow path => borrow held path
  | .send runs => send held runs
  | .wait seconds => IO.sleep (1000 * seconds).toUInt32
  | .ready wanted profile release => ready held wanted profile release
  | .answering wanted profile release => answering held wanted profile release
  | .certify wanted source profile release => certify held wanted source profile release
  | .place state sha256 => place held state sha256
  | .clock => IO.monoMsNow
  | .sums => sums held
  | .check order => check held order
  | .unpack content folder => Bundle.Unpack.run content folder
  | .now => now

/-- Question by question; the claims speak of the same flow. -/
def perform {α : Type} (held : Run) : Flow α → IO (Except Told α)
  | .done value => return .ok value
  | .stop told => return .error told
  | .ask question next => do perform held (next (← answer held question))

/-- Nothing of a run stays but what the cache keeps. -/
private def finish (held : Run) : IO Unit := do
  let { folder, helper, .. } ← held.get
  if let some helper := helper then
    try helper.kill catch _ => pure ()
    try discard helper.wait catch _ => pure ()
  unless folder.toString.isEmpty do
    try IO.FS.removeDirAll folder catch _ => pure ()

def run (args : List String) : IO Told := do
  let held ← IO.mkRef {}
  try
    match ← perform held (program Verify.sha256Hex args) with
    | .ok told | .error told => return told
  catch why => return .refused "internal" (toString why)
  finally finish held

end Fvapi.Client.Hands
