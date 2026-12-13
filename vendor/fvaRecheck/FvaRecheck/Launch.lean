import FvaRecheck.Identity
import FvaRecheck.Records

/-! Launching one kernel attempt (contract C7, MAIN's security review): a trampoline shell gives
the supervisor its own stderr (SUP) and the kernel its output files, then `timeout` (deadline +
grace) runs `prlimit` (address space, core, file size, stack), which runs an inner shell that
points the kernel's fds 1 + 2 at its output files and `exec`s the sandbox (`bwrap`; `off`: `env -i`
+ a status record of its own). Tools by absolute path, resolved once per invocation (`Tools`); the
records → `endOf` (C8). -/

namespace FvaRecheck

/-- What an attempt runs on: the export, or a canary. -/
inductive Phase where
  | proof
  | canary (name : String)
deriving Repr, DecidableEq, Inhabited

/-- The launcher's tools: absolute paths, `--version` lines + digests (they enter every
identity). -/
structure Tools where
  bash : ToolInfo
  env : ToolInfo
  timeout : ToolInfo
  prlimit : ToolInfo
  hash : ToolInfo
  /-- bwrap, for the sandboxed modes. -/
  bwrap : Option ToolInfo := none
  /-- bwrap takes `--size` (else `/tmp` stays unsized: noted). -/
  bwrapSize : Bool := true
  /-- The host's top-level `/bin /lib /lib64 /sbin`: a symlink's target, or `none` for a
  directory. -/
  top : List (String × Option String) := []
  /-- What weakens this host's sandbox (reported with the mode). -/
  notes : List String := []
deriving Repr, Inhabited

/-- The tools an identity names. -/
def Tools.launcher (t : Tools) : List ToolInfo :=
  [t.bash, t.env, t.timeout, t.prlimit, t.hash] ++ t.bwrap.toList

/-- One attempt, prepared. -/
structure Invocation where
  phase : Phase
  kernel : Kernel
  limits : Limits
  prepared : Prepared
  identity : String
  sysroot : System.FilePath
  mode : Mode
  /-- The staged input (export or canary copy). -/
  input : System.FilePath
  /-- The rendered config file, when the kernel has a template. -/
  config : Option System.FilePath
  /-- Its bytes (the mode's paths). -/
  configBytes : Option ByteArray
  /-- The arguments (the mode's paths). -/
  argv : List String
  /-- The attempt's private directory. -/
  dir : System.FilePath

/-- What a launch observed. -/
structure Observation where
  «end» : End
  out : Kept
  err : Kept
  wallMs : Nat
  /-- The raw records: STATUS + the supervisor's stderr. -/
  statusRecords : ByteArray := .empty
  supRecords : ByteArray := .empty

instance : Inhabited Observation :=
  ⟨{ «end» := .timedOut, out := default, err := default, wallMs := 0 }⟩

/-- A piece list as text, the two paths substituted. -/
def render (exportP configP : String) (ps : List Piece) : String :=
  String.join (ps.map fun
    | .lit s => s
    | .exportPath => exportP
    | .configPath => configP)

/-- The paths an attempt's arguments + config name: fixed guest paths in a sandbox, relative to
the attempt's directory under `off`, symbolic in an identity (`none`). -/
def paths (id : String) : Option Mode → String × String
  | some .off => ("export", s!"{id}.config")
  | some _ => ("/fvaRecheck/src/export", s!"/fvaRecheck/src/{id}.config")
  | none => ("<stage>/export", s!"<stage>/{id}.config")

/-- The executable's path inside a sandbox. -/
def exeGuest (k : Kernel) : String := match k.exe with
  | .sysroot rel => s!"/fvaRecheck/sysroot/{rel}"
  | .absolute _ => s!"/fvaRecheck/exe/{k.id}"

/-- A millisecond count as `timeout`'s duration. -/
def duration (ms : Nat) : String :=
  let r := toString (ms % 1000)
  s!"{ms / 1000}.{String.ofList (List.replicate (3 - r.length) '0')}{r}s"

/-- The trampoline (`bash -c`): `$1–$4` = STATUS, SUP, OUT, ERR, then `--` + the supervisor. Every
inherited fd ≥ 3 closed; fd 3 = STATUS, 4 = OUT, 5 = ERR, 2 = SUP, 1 + 0 = `/dev/null`. The
supervisor runs as a child: once it exits, whatever is left of its process group is killed (uutils
`timeout` sends the grace's KILL to its child alone, so a grandchild ignoring TERM would outlive
the deadline under `off`; a sandbox's tree dies with bwrap). -/
def trampoline : String :=
  "s=$1 p=$2 o=$3 e=$4; shift 5
for f in /proc/self/fd/*; do
n=${f##*/}
case $n in ''|*[!0-9]*|0|1|2) ;; *) eval \"exec $n>&-\" ;; esac
done
exec 3>\"$s\" 4>\"$o\" 5>\"$e\" 2>\"$p\" 1>/dev/null </dev/null || exit 125
\"$@\" &
c=$!
wait \"$c\"
r=$?
kill -KILL -- \"-$c\" 2>/dev/null
exit \"$r\""

/-- The inner shell (between `prlimit` and the sandbox): `$1` = capture, `$2` = mode, `$3` = the
attempt's directory, then `--` + the command. fd 1 → OUT, fd 2 → ERR (merged: OUT), fds 4 + 5
closed, so the kernel never holds SUP; `off`: the kernel without fd 3, then its exit record. -/
def inner : String :=
  "c=$1 m=$2 d=$3; shift 4
if [ \"$c\" = merged ]; then exec 1>&4 2>&4 4>&- 5>&-; else exec 1>&4 2>&5 4>&- 5>&-; fi || exit 125
if [ \"$m\" = off ]; then
cd -- \"$d\" || exit 125
\"$@\" 3>&-
r=$?
printf '{\"exit-code\": %d}\\n' \"$r\" >&3
exit \"$r\"
fi
exec \"$@\""

/-- bwrap's arguments for `inv` (C7): namespaces by mode, a cleared environment + the profile's,
read-only `/usr` + the host's top-level links, the sysroot, the attempt's input + config alone
(D122: the export alone visible), a sized `/tmp`, read-only root. -/
def bwrapArgs (t : Tools) (inv : Invocation) : List String :=
  let k := inv.kernel
  let ns := match inv.mode with
    | .full => ["--unshare-all", "--unshare-user", "--disable-userns"]
    | .nested => ["--unshare-all"]
    | _ => ["--unshare-user", "--unshare-ipc", "--unshare-pid", "--unshare-uts",
        "--unshare-cgroup-try", "--disable-userns"]
  let absPins := k.pins.filterMap fun (l, _) => match l with
    | .absolute p => if l == k.exe || p.startsWith "/usr/" then none else some p
    | .sysroot _ => none
  ns ++ ["--die-with-parent", "--new-session", "--cap-drop", "ALL", "--clearenv"] ++
    k.env.flatMap (fun (key, v) => ["--setenv", key, v]) ++ ["--ro-bind", "/usr", "/usr"] ++
    t.top.flatMap (fun (d, tgt) => match tgt with
      | some to => ["--symlink", to, d]
      | none => ["--ro-bind", d, d]) ++
    ["--ro-bind", inv.sysroot.toString, "/fvaRecheck/sysroot",
      "--ro-bind", inv.input.toString, "/fvaRecheck/src/export"] ++
    (match inv.config with
      | some c => ["--ro-bind", c.toString, s!"/fvaRecheck/src/{k.id}.config"]
      | none => []) ++
    (match k.exe with
      | .absolute p => ["--ro-bind", p, exeGuest k]
      | .sysroot _ => []) ++
    absPins.flatMap (fun p => ["--ro-bind", p, p]) ++
    (if t.bwrapSize then ["--size", toString inv.limits.tmpBytes] else []) ++
    ["--tmpfs", "/tmp", "--proc", "/proc", "--dev", "/dev", "--remount-ro", "/",
      "--chdir", "/fvaRecheck/src", "--json-status-fd", "3", "--"]

/-- The command line after `env`: trampoline, supervisor, limits, inner shell, sandbox, kernel. -/
def commandLine (t : Tools) (inv : Invocation) (io cwd : System.FilePath) : List String :=
  let l := inv.limits
  let k := inv.kernel
  let (sandbox, exe) := match inv.mode with
    | .off => ([t.env.path, "-i"] ++ k.env.map (fun p : String × String => s!"{p.1}={p.2}"),
        (k.exe.host inv.sysroot).toString)
    | _ => ((t.bwrap.map ToolInfo.path).getD "bwrap" :: bwrapArgs t inv, exeGuest k)
  ["-i", "LC_ALL=C", t.bash.path, "-c", trampoline, "_", (io / "STATUS").toString,
      (io / "SUP").toString, (io / "OUT").toString, (io / "ERR").toString, "--",
      t.timeout.path, "--verbose"] ++
    (match l.graceMs with
      | some g => ["-k", duration g]
      | none => ["-s", "KILL"]) ++
    [duration l.deadlineMs, t.prlimit.path, s!"--as={l.asBytes}", "--core=0",
      s!"--fsize={l.outputBytes}"] ++
    (if l.stack == Stack.unlimited then ["--stack=unlimited"] else []) ++
    ["--", t.bash.path, "-c", inner, "_", k.capture.name, inv.mode.name, cwd.toString, "--"] ++
    sandbox ++ exe :: inv.argv

/-- The first `keep` bytes of a file + its size. -/
def readKept (p : System.FilePath) (keep cap : Nat) : IO Kept := do
  let total := (← p.metadata).byteSize.toNat
  let h ← IO.FS.Handle.mk p .read
  let mut buf := ByteArray.empty
  while buf.size < keep do
    let chunk ← h.read (min (keep - buf.size) 65536).toUSize
    if chunk.isEmpty then break
    buf := buf ++ chunk
  return Kept.of buf total keep cap

/-- A record file, at most `cap` bytes of it. -/
def readRecords (p : System.FilePath) (cap : Nat := 1048576) : IO ByteArray := do
  return (← readKept p cap (cap + 1)).bytes

/-- Run `inv` to its end; `error` = the launch itself failed (spawn or IO). -/
def launch (t : Tools) (inv : Invocation) : IO (Except String Observation) := do
  try
    let io := inv.dir / "io"
    let cwd := inv.dir / "cwd"
    IO.FS.createDirAll io
    if inv.mode == .off then
      IO.FS.createDirAll cwd
      IO.FS.hardLink inv.input (cwd / "export")
      if let some c := inv.config then IO.FS.hardLink c (cwd / s!"{inv.kernel.id}.config")
    let t0 ← IO.monoMsNow
    let child ← IO.Process.spawn { cmd := t.env.path, args := (commandLine t inv io cwd).toArray,
                                   stdin := .null, stdout := .null, stderr := .null }
    let rc ← child.wait
    let wall := (← IO.monoMsNow) - t0
    let l := inv.limits
    let status ← readRecords (io / "STATUS")
    let sup ← readRecords (io / "SUP")
    let out ← readKept (io / "OUT") l.keepBytes l.outputBytes
    let err ← match inv.kernel.capture with
      | .split => readKept (io / "ERR") l.keepBytes l.outputBytes
      | .merged => pure Kept.none
    let diag := match inv.kernel.capture with
      | .split => err.bytes
      | .merged => out.bytes
    return .ok { «end» := endOf rc.toNat status sup diag, out, err, wallMs := wall,
                 statusRecords := status, supRecords := sup }
  catch e => return .error (toString e)

/-- The first line of a tool's `--version` output (`""` when it has none). -/
def versionLine (tool : String) : IO String := do
  try
    let o ← IO.Process.output { cmd := tool, args := #["--version"], stdin := .null }
    return (o.stdout.splitOn "\n").headD ""
  catch _ => return ""

/-- A file's sha256 by the hash tool (`sha256sum`'s output: an optional `\`, 64 hex digits). -/
def hashWith (tool : String) (p : System.FilePath) : IO (Except String String) := do
  try
    let o ← IO.Process.output { cmd := tool, args := #[p.toString], stdin := .null }
    if o.exitCode != 0 then return .error s!"{tool} {p}: exit {o.exitCode}"
    let cs := o.stdout.toList
    let d := String.ofList ((if cs.head? == some '\\' then cs.tail else cs).take 64)
    return if isSha256 d then .ok d else .error s!"{tool} {p}: unreadable output"
  catch e => return .error s!"{tool} {p}: {e}"

/-- `name` on `PATH` (absolute entries alone). -/
def findTool (name : String) : IO (Option System.FilePath) := do
  let path := (← IO.getEnv "PATH").getD ""
  for d in path.splitOn ":" do
    let p : System.FilePath := (d : System.FilePath) / name
    if p.isAbsolute then
      if (← p.pathExists) && !(← p.isDir) then return some p
  return none

/-- Resolve the launcher's tools for `mode` (`error` names what is missing). -/
def Tools.resolve (mode : Mode) : IO (Except String Tools) := do
  let some hashP ← findTool "sha256sum" | return .error "sha256sum not found on PATH"
  let info (name : String) : ExceptT String IO ToolInfo := do
    let some p ← (findTool name : IO _) | throw s!"{name} not found on PATH"
    let d ← ExceptT.mk (hashWith hashP.toString p)
    return { name, path := p.toString, version := ← (versionLine p.toString : IO _), sha256 := d }
  let r : ExceptT String IO Tools := do
    let bash ← info "bash"
    let env ← info "env"
    let timeout ← info "timeout"
    let prlimit ← info "prlimit"
    let hash ← info "sha256sum"
    if mode == .off then return { bash, env, timeout, prlimit, hash }
    let bwrap ← info "bwrap"
    let help ← (IO.Process.output { cmd := bwrap.path, args := #["--help"], stdin := .null } : IO _)
    let has (flag : String) := (help.stdout.splitOn flag).length > 1
    if mode != .nested && !has "--disable-userns" then
      throw s!"{bwrap.version}: no --disable-userns (bwrap 0.8.0 or later needed)"
    let mut top : List (String × Option String) := []
    for d in ["/bin", "/lib", "/lib64", "/sbin"] do
      let p : System.FilePath := d
      if ← (p.pathExists : IO _) then
        let real ← (IO.FS.realPath p : IO _)
        top := top ++ [(d, if real == p then none else some real.toString)]
    let size := has "--size"
    return { bash, env, timeout, prlimit, hash, bwrap, bwrapSize := size, top,
             notes := if size then [] else ["bwrap without --size: /tmp unsized"] }
  try r.run catch e => return .error (toString e)

end FvaRecheck
