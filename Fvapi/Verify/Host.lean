import Fvapi.Verify.Profile

/-! Host identity for a verification profile (`docs/contracts/U2-trust.md` P2): the pinned
executables, the comparator source + its fixed target set, and the toolchain runtime manifest
match what this host would execute. Mirrors `tools/check-profile.sh` (the gate's stage). -/

namespace Fvapi.Verify

open Fvapi.Json

/-- The toolchain root (`lean --print-prefix`): `{lean_prefix}` in a profile. -/
def leanPrefix : IO System.FilePath := do
  let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
  if out.exitCode != 0 then
    throw <| IO.userError s!"lean --print-prefix failed: {out.stderr.trimAscii}"
  return out.stdout.trimAscii.toString

/-- The toolchain below `pre` as a profile names it: what its own `lean` says (`Lean (version
4.35.0, …)` → `leanprover/lean4:v4.35.0`). PATH's may be another: `lake env` of a project has its
own release there. -/
def leanToolchain (pre : System.FilePath) : IO String := do
  let out ← IO.Process.output { cmd := (pre / "bin" / "lean").toString, args := #["--version"] }
  let some rest := (out.stdout.splitOn "version ")[1]?
    | throw (IO.userError s!"lean --version: unexpected output {out.stdout.trimAscii}")
  return "leanprover/lean4:v" ++ String.ofList (rest.toList.takeWhile (· != ','))

def resolve (pre : System.FilePath) (exe : String) : System.FilePath :=
  exe.replace "{lean_prefix}" pre.toString

/-- `field` names the pin's sha256; a missing or unreadable file is a problem too. -/
def checkPinned (pre : System.FilePath) (field : String) (p : Pinned) : IO (List Problem) := do
  let path := resolve pre p.executable
  match ← (Hash.sha256File path).toBaseIO with
  | .error e => return [⟨field, s!"{path}: {e}"⟩]
  | .ok d =>
    let got := Hash.hex d
    return if got == p.sha256 then [] else [⟨field, s!"{path} sha256 {got} != profile {p.sha256}"⟩]

/-- The comparator's fixed targets as `Lake/CLI/Check.lean` lists them: the backquoted names of
`primitiveTargets`, then each ``` ``Quot… ``` name of `builtinTargets` except `Quot.sound` (an
axiom the allowlist decides). Same rule as `tools/check-profile.sh`. -/
def comparatorTargets (source : String) : List String :=
  let lines := source.splitOn "\n"
  let afterDef (name : String) := lines.dropWhile (!·.startsWith s!"def {name}")
  let primitive := (afterDef "primitiveTargets").drop 1
    |>.takeWhile (fun l => !(l.trimAsciiStart.startsWith "]"))
    |>.filterMap fun l =>
      let t := l.trimAsciiStart.toString
      if t.startsWith "``" then some ((t.drop 2).toString.replace "," "" |>.trimAscii.toString)
      else none
  let builtin := (afterDef "builtinTargets").takeWhile (· != "")
    |>.flatMap fun l => (l.splitOn "``").drop 1 |>.filterMap fun piece =>
      let name := String.ofList (piece.toList.takeWhile fun c => c.isAlpha || c == '.')
      if name.startsWith "Quot" && name != "Quot.sound" then some name else none
  (primitive ++ builtin).eraseDups

/-- Regular files under `dir` (lstat: symlinks are neither followed nor listed), as paths
relative to `dir`, sorted by bytes — `find . -type f | LC_ALL=C sort`. -/
partial def regularFiles (dir : System.FilePath) : IO (Array String) := do
  let rec walk (rel : String) (acc : Array String) : IO (Array String) := do
    let mut acc := acc
    for e in ← (dir / rel).readDir do
      let r := if rel.isEmpty then e.fileName else rel ++ "/" ++ e.fileName
      match (← e.path.symlinkMetadata).type with
      | .dir => acc ← walk r acc
      | .file => acc := acc.push r
      | _ => pure ()
    return acc
  return (← walk "" #[]).qsort (· < ·)

/-- `sha256sum`'s lines for these files below `pre`. -/
def digestLines (pre : System.FilePath) (files : Array String) : IO String := do
  let mut lines := ""
  for rel in files do
    lines := lines ++ s!"{Hash.hex (← Hash.sha256File (pre / rel))}  ./{rel}\n"
  return lines

/-- The runtime manifest digest: SHA-256 over `sha256sum`'s lines (`<hex>  ./<path>`) for every
regular file of the toolchain, in byte order (`runtime.rule`). Lots of files side by side: Lean's
pool takes as many as there are cores (3 GB = half a minute for one). -/
def runtimeDigest (pre : System.FilePath) : IO String := do
  let files ← regularFiles pre
  let lots := (List.range ((files.size + 63) / 64)).map fun n =>
    files.extract (64 * n) (64 * n + 64)
  let tasks ← lots.mapM fun lot => IO.asTask (digestLines pre lot)
  let mut s := Hash.Sha256.init
  for task in tasks do
    s := Hash.Sha256.update s (← IO.ofExcept (← IO.wait task)).toUTF8
  return Hash.hex (Hash.Sha256.finish s)

/-- Every host-identity problem of `p`: kernel, exporter + comparator bytes, the comparator
source + target set; the runtime manifest when `runtime` (≈ 18k files: callers opt in). -/
def checkHost (pre : System.FilePath) (p : Profile) (runtime : Bool) : IO (List Problem) := do
  let mut problems := []
  let installed ← leanToolchain pre
  if p.toolchain != installed then
    problems := problems ++ [⟨"toolchain", s!"{p.toolchain} != installed {installed}"⟩]
  for (k, i) in p.kernels.zipIdx do
    problems := problems ++ (← checkPinned pre s!"kernels[{i}].sha256" k.pinned)
    for (l, j) in k.libraries.zipIdx do
      problems := problems ++ (← checkPinned pre s!"kernels[{i}].libraries[{j}].sha256" l)
  problems := problems ++ (← checkPinned pre "exporter.sha256" p.exporter)
  problems := problems ++ (← checkPinned pre "comparator.sha256" p.comparator)
  let src := pre / p.comparatorSource
  match ← (IO.FS.readFile src).toBaseIO with
  | .error e => problems := problems ++ [⟨"comparator.source", s!"{src}: {e}"⟩]
  | .ok text =>
    let got := Hash.hex (Hash.sha256 text.toUTF8)
    if got != p.comparatorSourceSha256 then
      problems := problems ++
        [⟨"comparator.source_sha256", s!"{src} sha256 {got} != profile {p.comparatorSourceSha256}"⟩]
    let parsed := comparatorTargets text
    let listed := p.comparatorTargets.eraseDups
    unless !parsed.isEmpty && parsed.all listed.contains && listed.all parsed.contains do
      problems := problems ++
        [⟨"comparator.targets", s!"{listed} != installed source {parsed}"⟩]
  if runtime then
    let got ← runtimeDigest pre
    if got != p.runtimeSha256 then
      problems := problems ++ [⟨"runtime.sha256", s!"{got} != profile {p.runtimeSha256}"⟩]
  return problems

/-- Every applicable host-preflight cause (P3): per differing pinned kernel file (a library is the
kernel's as much as its executable: the package's own rule) `kernel_missing` when it is gone, else
`kernel_identity_mismatch`; any other host problem → `profile_mismatch`. -/
def hostCauses (pre : System.FilePath) (p : Profile) (problems : List Problem) :
    IO (List String) := do
  let mut causes : List String := []
  let mut pinned : List String := []
  for (k, i) in p.kernels.zipIdx do
    let files := (s!"kernels[{i}].sha256", k.pinned) ::
      k.libraries.zipIdx.map fun (l, j) => (s!"kernels[{i}].libraries[{j}].sha256", l)
    for (field, f) in files do
      if problems.any (·.field == field) then
        pinned := field :: pinned
        let c := if (← (resolve pre f.executable).pathExists) then "kernel_identity_mismatch"
          else "kernel_missing"
        unless causes.contains c do causes := causes ++ [c]
  if problems.any (fun x => !pinned.contains x.field) then causes := causes ++ ["profile_mismatch"]
  return causes

end Fvapi.Verify
