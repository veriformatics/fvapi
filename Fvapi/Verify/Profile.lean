import Fvapi.Hash.Sha256
import Fvapi.Json
import Fvapi.Verify.Policy
import Fvapi.Verify.Regex

/-! The verification profile (`docs/contracts/U2-trust.md` P2 + D131, schema 2): parsed from its
JSON with every problem named by its field path, the run-set rule per scope, and the id rule. Host
identity checks (executables, comparator source, runtime) live in `Fvapi.Verify.Host`; the
re-check package's own checks in `Fvapi.Verify.Recheck`. -/

namespace Fvapi.Verify

open Fvapi.Json

/-- Every kernel id, in profile-schema order. -/
def KernelId.all : List KernelId :=
  [.leanchecker, .leancheckerParanoid, .lean4lean, .nanoda, .conLeche, .conRon]

def KernelId.ofName? (s : String) : Option KernelId :=
  KernelId.all.find? (·.name == s)

/-- Whose profile: fvapi's own (all six kernels) or a caller-held one. -/
inductive Scope where
  | caller
  | service
  deriving DecidableEq, Repr

/-- P2 run set: fvapi's own profile names the six kernels once each; a caller-held one names
kernels without repeats that include leanchecker + a kernel of another lineage. -/
def runSetOk : Scope → List KernelId → Bool
  | .service, ks => decide ks.Nodup && KernelId.all.all (· ∈ ks)
  | .caller, ks => decide ks.Nodup && ks.contains .leanchecker && ks.any (·.lineage != .lean)

/-- An executable the profile pins by its bytes (`{lean_prefix}` = the toolchain root). -/
structure Pinned where
  executable : String
  sha256 : String
  deriving Repr

inductive Mapped where
  | accept
  | reject
  | decline
  deriving DecidableEq, Repr

structure KernelSpec where
  id : KernelId
  pinned : Pinned
  /-- Sysroot shared libraries the executable loads, pinned beside it (D131: per-kernel pins). -/
  libraries : List Pinned := []
  args : List String
  /-- The kernel's whole environment (D131: nothing else is inherited). -/
  env : List (String × String) := []
  timeoutMs : Nat
  /-- Exit code → status; an unmapped exit is a crash. -/
  statusMap : List (Nat × Mapped)
  declinePattern : Option String
  /-- Each looked for in both streams (U2 L2 + L3). -/
  crashPatterns : List String := []
  /-- `stack: "unlimited"` (U2 L1); else the caller's own soft limit. -/
  unlimitedStack : Bool := false
  configTemplate : Option Value
  deriving Repr

/-- How the re-check package isolates each kernel run: its bwrap sandbox, or none. -/
inductive RecheckMode where
  | full
  | off
  deriving DecidableEq, Repr

/-- The fva re-check package release the kernels run through (D131): the vendored copy's lock
(`vendor/fvaRecheck/lock.json`) by name, version, tag, commit, package tree, source key + files
digest, and the isolation mode. -/
structure RecheckPin where
  package : String
  version : String
  tag : String
  commit : String
  tree : String
  sourceKey : String
  filesSha256 : String
  mode : RecheckMode
  deriving Repr

structure Profile where
  id : String
  toolchain : String
  runtimeSha256 : String
  exportFormat : String
  exporter : Pinned
  comparator : Pinned
  comparatorSource : String
  comparatorSourceSha256 : String
  comparatorTargets : List String
  canaries : Value
  policyVersion : Nat
  exportMs : Nat
  comparatorMs : Nat
  memoryBytes : Nat
  /-- Bytes of each kernel stream the status rules read; the output file cap; sandbox `/tmp`. -/
  keepBytes : Nat
  outputBytes : Nat
  tmpBytes : Nat
  recheck : RecheckPin
  kernels : List KernelSpec
  deriving Repr

/-- A failed check: the field path (e.g. `kernels[2].sha256`) + what was wrong. -/
structure Problem where
  field : String
  detail : String
  deriving Repr

def Problem.toJson (p : Problem) : Value :=
  .object [("field", .str p.field), ("detail", .str p.detail)]

abbrev Read := Except Problem

namespace Read

def join (path key : String) : String := if path.isEmpty then key else path ++ "." ++ key

def members (path : String) : Value → Read (List (String × Value))
  | .obj ms => pure ms
  | _ => throw ⟨path, "not an object"⟩

/-- The object's keys are exactly `required` plus some of `optional`. -/
def keys (path : String) (ms : List (String × Value)) (required optional : List String) :
    Read Unit := do
  for (k, _) in ms do
    unless required.contains k || optional.contains k do
      throw ⟨join path k, "unknown field"⟩
  for k in required do
    unless ms.any (·.1 == k) do throw ⟨join path k, "missing"⟩

def get (path : String) (ms : List (String × Value)) (key : String) : Read Value :=
  match (Value.obj ms).get? key with
  | some v => pure v
  | none => throw ⟨join path key, "missing"⟩

def str (path : String) : Value → Read String
  | .str s => pure s
  | _ => throw ⟨path, "not a string"⟩

def nat (path : String) : Value → Read Nat
  | .int n => if 0 ≤ n then pure n.toNat else throw ⟨path, "negative"⟩
  | _ => throw ⟨path, "not an integer"⟩

def positive (path : String) (v : Value) : Read Nat := do
  let n ← nat path v
  unless n > 0 do throw ⟨path, "must be positive"⟩
  return n

def strs (path : String) : Value → Read (List String)
  | .arr xs => xs.mapIdxM fun i v => str s!"{path}[{i}]" v
  | _ => throw ⟨path, "not an array"⟩

/-- `n` lowercase hex digits. -/
def hex (n : Nat) (path : String) (v : Value) : Read String := do
  let s ← str path v
  unless s.length == n && s.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw ⟨path, s!"not {n} lowercase hex digits"⟩
  return s

/-- 64 lowercase hex digits. -/
def sha256 (path : String) (v : Value) : Read String := hex 64 path v

/-- A pinned file: `exeKey` (`executable`, a library's `path`) + `sha256`. -/
def pinned (path : String) (v : Value) (optional : List String := [])
    (exeKey : String := "executable") : Read Pinned := do
  let ms ← members path v
  keys path ms [exeKey, "sha256"] optional
  let exe ← str (join path exeKey) (← get path ms exeKey)
  -- The hashed file and the executed one must be one file: no working-directory-relative path.
  unless exe.startsWith "/" || exe.startsWith "{lean_prefix}/" do
    throw ⟨join path exeKey, exe ++ " is neither absolute nor under {lean_prefix}"⟩
  -- D131: the package roots `{lean_prefix}/…` at the sysroot and reads any other path as is,
  -- while the host check substitutes: anywhere else the two would hash different files.
  let lead := if exe.startsWith "{lean_prefix}/" then 1 else 0
  unless (exe.splitOn "{lean_prefix}").length == lead + 1 do
    throw ⟨join path exeKey, exe ++ " names {lean_prefix} past its first component"⟩
  return ⟨exe, ← sha256 (join path "sha256") (← get path ms "sha256")⟩

/-- A kernel's environment: names without `=` or NUL, values without NUL (duplicate names are a
JSON decode error). -/
def env (path : String) (v : Value) : Read (List (String × String)) := do
  (← members path v).mapM fun (k, x) => do
    unless !k.isEmpty && !k.contains '=' && !k.contains (Char.ofNat 0) do
      throw ⟨join path k, "not an environment variable name"⟩
    let s ← str (join path k) x
    if s.contains (Char.ofNat 0) then throw ⟨join path k, "holds NUL"⟩
    return (k, s)

/-- The re-check package pin (D131). -/
def recheck (v : Value) : Read RecheckPin := do
  let ms ← members "recheck" v
  keys "recheck" ms ["package", "version", "tag", "commit", "tree", "source_key", "files_sha256",
    "mode"] []
  let field (key : String) : Read Value := get "recheck" ms key
  let package ← str "recheck.package" (← field "package")
  unless package == "fvaRecheck" do throw ⟨"recheck.package", s!"{package} is not fvaRecheck"⟩
  let mode ← match ← field "mode" with
    | .str "full" => pure RecheckMode.full
    | .str "off" => pure RecheckMode.off
    | _ => throw ⟨"recheck.mode", "not full or off"⟩
  return {
    package
    version := ← str "recheck.version" (← field "version")
    tag := ← str "recheck.tag" (← field "tag")
    commit := ← hex 40 "recheck.commit" (← field "commit")
    tree := ← hex 40 "recheck.tree" (← field "tree")
    sourceKey := ← sha256 "recheck.source_key" (← field "source_key")
    filesSha256 := ← sha256 "recheck.files_sha256" (← field "files_sha256")
    mode }

/-- The canary pins: `{source_repo, source_commit (40 hex), set_sha256, known_sha256,
files {name: sha256}}` (bytes join with the capsule, U2 part B). -/
def canaries (v : Value) : Read Unit := do
  let ms ← members "canaries" v
  keys "canaries" ms ["source_repo", "source_commit", "set_sha256", "known_sha256", "files"] []
  let _ ← str "canaries.source_repo" (← get "canaries" ms "source_repo")
  let commit ← str "canaries.source_commit" (← get "canaries" ms "source_commit")
  unless commit.length == 40 && commit.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw ⟨"canaries.source_commit", "not 40 lowercase hex digits"⟩
  let _ ← sha256 "canaries.set_sha256" (← get "canaries" ms "set_sha256")
  let _ ← sha256 "canaries.known_sha256" (← get "canaries" ms "known_sha256")
  for (name, d) in ← members "canaries.files" (← get "canaries" ms "files") do
    let _ ← sha256 s!"canaries.files.{name}" d

def mapped (path : String) : Value → Read Mapped
  | .str "accept" => pure .accept
  | .str "reject" => pure .reject
  | .str "decline" => pure .decline
  | _ => throw ⟨path, "not accept, reject or decline"⟩

def statusMap (path : String) (v : Value) : Read (List (Nat × Mapped)) := do
  let ms ← members path v
  ms.mapM fun (k, m) => do
    let some code := k.toNat? | throw ⟨join path k, "not an exit code"⟩
    -- Lean reports signal N as 128 + N; only normal exits through 128 are unambiguous.
    unless code ≤ 128 && toString code == k do throw ⟨path, "not a normal exit code (0…128)"⟩
    return (code, ← mapped (join path k) m)

def hasPlaceholder (s placeholder : String) : Bool := (s.splitOn placeholder).length > 1

mutual
def templateHasExport : Value → Bool
  | .str s => hasPlaceholder s "{export}"
  | .arr xs => templatesHaveExport xs
  | .obj ms => membersHaveExport ms
  | _ => false
def templatesHaveExport : List Value → Bool
  | [] => false
  | v :: vs => templateHasExport v || templatesHaveExport vs
def membersHaveExport : List (String × Value) → Bool
  | [] => false
  | (_, v) :: ms => templateHasExport v || membersHaveExport ms
end

/-- A pattern of the regex subset. -/
def pattern (path : String) (v : Value) : Read (String × Regex.Pattern) := do
  let text ← str path v
  match Regex.compile text with
  | .error e => throw ⟨path, e⟩
  | .ok parsed => return (text, parsed)

/-- U2 L2: one crash pattern, or a nonempty array of them. -/
def crashPatterns (path : String) : Value → Read (List String)
  | .arr [] => throw ⟨path, "an empty array"⟩
  | .arr vs => vs.mapIdxM fun j v => (·.1) <$> pattern s!"{path}[{j}]" v
  | v => return [(← pattern path v).1]

def kernel (path : String) (v : Value) : Read KernelSpec := do
  let ms ← members path v
  keys path ms ["name", "executable", "sha256", "args", "env", "timeout_ms", "status_map"]
    ["libraries", "decline_pattern", "crash_pattern", "config_template", "stack"]
  let name ← str (join path "name") (← get path ms "name")
  let some id := KernelId.ofName? name | throw ⟨join path "name", s!"{name} is not a kernel id"⟩
  let opt {α : Type} (key : String) (read : String → Value → Read α) : Read (Option α) :=
    ((Value.obj ms).get? key).mapM (read (join path key))
  let args ← strs (join path "args") (← get path ms "args")
  let configTemplate := (Value.obj ms).get? "config_template"
  unless args.any (hasPlaceholder · "{export}") ||
      (args.any (hasPlaceholder · "{config}") &&
        (configTemplate.map templateHasExport).getD false) do
    throw ⟨join path "args", "must reach {export} directly or through {config}'s template"⟩
  let timeoutMs ← nat (join path "timeout_ms") (← get path ms "timeout_ms")
  unless timeoutMs > 0 do throw ⟨join path "timeout_ms", "must be positive"⟩
  let decline ← opt "decline_pattern" pattern
  if decline.any (·.2.captures != 1) then
    throw ⟨join path "decline_pattern", "must have one feature capture"⟩
  let crash ← opt "crash_pattern" crashPatterns
  let stack ← opt "stack" str
  unless stack.all (· == "unlimited") do throw ⟨join path "stack", "not unlimited"⟩
  let libraries ← match (Value.obj ms).get? "libraries" with
    | none => pure []
    | some (.arr xs) => xs.mapIdxM fun i x => pinned s!"{join path "libraries"}[{i}]" x [] "path"
    | some _ => throw ⟨join path "libraries", "not an array"⟩
  return {
    id
    pinned := ← pinned path (.obj (ms.filter fun m => m.1 == "executable" || m.1 == "sha256"))
    libraries
    args
    env := ← env (join path "env") (← get path ms "env")
    timeoutMs
    statusMap := ← statusMap (join path "status_map") (← get path ms "status_map")
    declinePattern := decline.map (·.1)
    crashPatterns := crash.getD []
    unlimitedStack := stack.isSome
    configTemplate }

end Read

/-- SHA-256 in small hex digits: what `hash` stands for. A claim that names this function itself
would rest on an opaque one, so its flow takes it as an argument. -/
def sha256Hex (bytes : ByteArray) : String := Hash.hex (Hash.sha256 bytes)

/-- The id rule: `"sha256:"` + the SHA-256 of the canonical text of the profile without its
root `id` (= jq `-S -c 'del(.id)'` without the final LF; U2 P2). -/
def profileId (hash : ByteArray → String) (v : Value) : String :=
  let rest := match v with
    | .obj ms => Value.obj (ms.filter (·.1 != "id"))
    | other => other
  "sha256:" ++ hash (print rest)

/-- The schema-2 profile `v` (a decoded JSON value), or the first problem found. The version is
read first: another schema's fields are not this one's. -/
def parseProfile (hash : ByteArray → String) (v : Value) : Read Profile := do
  let ms ← Read.members "" v
  let version ← Read.nat "version" (← Read.get "" ms "version")
  unless version == 2 do throw ⟨"version", s!"{version} is not schema 2"⟩
  Read.keys "" ms ["id", "version", "toolchain", "runtime", "export_format", "exporter",
    "comparator", "canaries", "policy_version", "caps", "recheck", "kernels"] []
  let id ← Read.str "id" (← Read.get "" ms "id")
  unless id == profileId hash v do throw ⟨"id", s!"{id} != recomputed {profileId hash v}"⟩
  let runtime ← Read.members "runtime" (← Read.get "" ms "runtime")
  let comparator ← Read.get "" ms "comparator"
  let cms ← Read.members "comparator" comparator
  Read.keys "comparator" cms ["executable", "sha256", "source", "source_sha256", "targets"] []
  let caps ← Read.members "caps" (← Read.get "" ms "caps")
  Read.keys "caps" caps ["export_ms", "comparator_ms", "memory_bytes", "keep_bytes", "output_bytes",
    "tmp_bytes"] []
  let kernels ← match ← Read.get "" ms "kernels" with
    | .arr xs => xs.mapIdxM fun i k => Read.kernel s!"kernels[{i}]" k
    | _ => throw ⟨"kernels", "not an array"⟩
  -- Values the pinned tools + the fixed P1 policy implement: anything else describes other tools.
  let exportFormat ← Read.str "export_format" (← Read.get "" ms "export_format")
  unless exportFormat == "fvapi.export.v1" do
    throw ⟨"export_format", s!"{exportFormat} is not fvapi.export.v1"⟩
  let policyVersion ← Read.nat "policy_version" (← Read.get "" ms "policy_version")
  unless policyVersion == 1 do throw ⟨"policy_version", s!"{policyVersion} is not policy 1"⟩
  let canaries ← Read.get "" ms "canaries"
  Read.canaries canaries
  let keepBytes ← Read.positive "caps.keep_bytes" (← Read.get "caps" caps "keep_bytes")
  let outputBytes ← Read.positive "caps.output_bytes" (← Read.get "caps" caps "output_bytes")
  unless keepBytes ≤ outputBytes do throw ⟨"caps.keep_bytes", "exceeds caps.output_bytes"⟩
  return {
    id
    toolchain := ← Read.str "toolchain" (← Read.get "" ms "toolchain")
    runtimeSha256 := ← Read.sha256 "runtime.sha256" (← Read.get "runtime" runtime "sha256")
    exportFormat
    exporter := ← Read.pinned "exporter" (← Read.get "" ms "exporter")
    comparator := ← Read.pinned "comparator"
      (.obj (cms.filter fun m => m.1 == "executable" || m.1 == "sha256"))
    comparatorSource := ← Read.str "comparator.source" (← Read.get "comparator" cms "source")
    comparatorSourceSha256 :=
      ← Read.sha256 "comparator.source_sha256" (← Read.get "comparator" cms "source_sha256")
    comparatorTargets := ← Read.strs "comparator.targets" (← Read.get "comparator" cms "targets")
    canaries
    policyVersion
    exportMs := ← Read.positive "caps.export_ms" (← Read.get "caps" caps "export_ms")
    comparatorMs := ← Read.positive "caps.comparator_ms" (← Read.get "caps" caps "comparator_ms")
    memoryBytes := ← Read.positive "caps.memory_bytes" (← Read.get "caps" caps "memory_bytes")
    keepBytes
    outputBytes
    tmpBytes := ← Read.positive "caps.tmp_bytes" (← Read.get "caps" caps "tmp_bytes")
    recheck := ← Read.recheck (← Read.get "" ms "recheck")
    kernels }

/-- Parses the profile and checks its run set for `scope`. -/
def checkProfile (hash : ByteArray → String) (scope : Scope) (v : Value) : Read Profile := do
  let p ← parseProfile hash v
  unless runSetOk scope (p.kernels.map (·.id)) do
    throw ⟨"kernels", match scope with
      | .service => "fvapi's own profile names the six kernels, once each"
      | .caller => "a caller profile names kernels once each, incl. leanchecker + one of " ++
          "another lineage (nanoda, con-leche, con-ron)"⟩
  return p

end Fvapi.Verify
