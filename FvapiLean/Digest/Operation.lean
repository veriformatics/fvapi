import Fvapi.DigestAnswer
import FvapiLean.Digest.Encode
import Lean.Elab.Frontend

/-! `fvapi digest FILE [THEOREM]` (`docs/contracts/U5-lookup.md` D1–D8): elaborate FILE with the
Lean release this executable was built with, select one declaration, encode its type, answer with
one record on standard output. It runs FILE's own code; the server and the main CLI executable
never link this module (D8). -/

namespace FvapiLean.Digest

open Lean
open Fvapi.DigestAnswer (Answer Cause)

abbrev Outcome := ExceptT (Cause × String) IO

/-- An IO step whose failure is `cause`. -/
def attempt {α : Type} (cause : Cause) (act : IO α) : Outcome α := do
  match ← act.toBaseIO with
  | .ok a => return a
  | .error e => throw (cause, toString e)

/-! ## The Lean release -/

/-- The root directory of the release that compiles this module. -/
elab "build_sysroot%" : term => do
  let some root := (← IO.appPath).parent.bind (·.parent) |
    throwError "the compiler's executable has no root directory"
  return mkStrLit root.toString

/-- Where the release that this module was compiled with lay then. -/
def builtWith : String := build_sysroot%

/-- The library in `dir` is this release's: an `.olean` file names its compiler at bytes 40–79. -/
def ofThisRelease (dir : System.FilePath) : IO Bool := do
  let header ← IO.FS.withFile (dir / "Init.olean") .read (·.read 80)
  return header.extract 40 80 == githash.toUTF8

/-- The search path: `LEAN_PATH`, then this release's library, from `FVAPI_LEAN_SYSROOT` where set
(a moved installation), else from the directory it was built with. `LEAN_SYSROOT` is not read:
`lake env` sets it to the caller project's release. Nothing is installed or downloaded; an `Init`
of another release anywhere on the path is refused before any import. -/
def setSearchPath : Outcome Unit := do
  let root : System.FilePath := (← IO.getEnv "FVAPI_LEAN_SYSROOT").getD builtWith
  unless ← (root / "lib" / "lean" / "Init.olean").pathExists do
    throw (.wrongToolchain, s!"no Lean {versionString} library under {root}")
  initSearchPath root
  for dir in ← searchPathRef.get do
    if ← (dir / "Init.olean").pathExists then
      unless ← attempt .wrongToolchain (ofThisRelease dir) do
        throw (.wrongToolchain,
          s!"{dir} holds another Lean release; this client needs {versionString}")

/-! ## Selection -/

def kindName : ConstantKind → String
  | .axiom => "axiom"
  | .defn => "definition"
  | .thm => "theorem"
  | .opaque => "opaque constant"
  | .quot => "quotient primitive"
  | .induct => "inductive type"
  | .ctor => "constructor"
  | .recursor => "recursor"

/-- The kind a constant was declared with: a module shows its importers a definition without its
value as an axiom. -/
def kindOf (env : Environment) (info : ConstantInfo) : ConstantKind :=
  (getOriginalConstKind? env info.name).getD (.ofConstantInfo info)

/-- The kinds with a statement digest. -/
def isStated (env : Environment) (info : ConstantInfo) : Bool :=
  kindOf env info matches .axiom | .thm

/-- The file's own constants. -/
def ownConstants (env : Environment) : List ConstantInfo :=
  env.constants.foldStage2 (fun out _ info => info :: out) []

/-- The file's theorems + axioms with a declaration range of their own, by position, then name. Most
generated lemmas have no range; one that an attribute such as `ext` places in the source has. -/
def statedInSource (env : Environment) : List ConstantInfo :=
  let stated := (ownConstants env).filterMap fun info => do
    guard (isStated env info)
    let ranges ← declRangeExt.find? (level := .server) env info.name
    return (ranges.range.pos, info)
  let before a b := a.1.lt b.1 || (a.1 == b.1 && a.2.name.lt b.2.name)
  (stated.toArray.qsort before).toList.map (·.2)

def userName (info : ConstantInfo) : String := toString (privateToUserName info.name)

/-- THEOREM's constant: the full name, else FILE's own private declaration of that name. -/
def named (env : Environment) (name : Name) : Outcome ConstantInfo := do
  if let some info := env.find? name then return info
  match (ownConstants env).filter fun info => privateToUserName? info.name == some name with
  | [info] => return info
  | [] => throw (.missingDeclaration, s!"{name} is not declared")
  | found =>
    throw (.ambiguousDeclaration, s!"{found.length} private declarations are named {name}")

/-- The one theorem or axiom of a file that names no other. -/
def sole (env : Environment) : Outcome ConstantInfo := do
  match statedInSource env with
  | [info] => return info
  | [] => throw (.missingDeclaration, "the file states no theorem or axiom")
  | found =>
    let shown := ", ".intercalate ((found.take 20).map userName)
    throw (.ambiguousDeclaration, s!"name one of the file's {found.length} statements: {shown}")

/-! ## The operation -/

/-- FILE + the declaration name, if any. A leading `-` marks an option, and there is none. -/
def arguments (args : List String) : Outcome (String × Option Name) := do
  let (path, name?) ← match args with
    | [path] => pure (path, none)
    | [path, name] =>
      match Syntax.decodeNameLit ("`" ++ name) with
      | none | some .anonymous => throw (.usage, s!"{name} is not a declaration name")
      | some decoded => pure (path, some decoded)
    | _ => throw (.usage, "fvapi digest FILE [THEOREM]")
  if path.startsWith "-" then
    throw (.usage, Fvapi.DigestAnswer.unknownOption path)
  return (path, name?)

/-- FILE's text. -/
def source (path : String) : Outcome String := do
  let bytes ← attempt .unreadableFile (IO.FS.readBinFile path)
  let some text := String.fromUTF8? bytes | throw (.unreadableFile, s!"{path} is not UTF-8 text")
  return text

/-- FILE's environment; Lean's messages and whatever FILE prints go to standard error. -/
unsafe def elaborate (path source : String) : Outcome Environment := do
  setSearchPath
  enableInitializersExecution
  let options := ({} : Options).setBool `autoImplicit false |>.setBool `relaxedAutoImplicit false
  let some env ← attempt .elaborationFailed
      (do IO.withStdout (← IO.getStderr) <| Elab.runFrontend source options path `Challenge) |
    throw (.elaborationFailed, s!"{path} has errors")
  return env

/-- The digest of a declaration's type. -/
def encode (env : Environment) (info : ConstantInfo) : Outcome String := do
  unless isStated env info do
    throw (.unsupportedDeclaration, s!"{userName info} is a {kindName (kindOf env info)}: " ++
      "only a theorem or an axiom has a statement digest")
  if info.type.hasSorry then
    throw (.incompleteStatement, s!"the statement of {userName info} contains sorry")
  match statement Fvapi.Hash.sha256 info.levelParams info.type with
  | .ok digest _ => return text digest
  | .refused r _ => throw (.internal, s!"{userName info}: {repr r}")
  | .tooLarge => throw (.tooLarge, s!"the statement of {userName info} exceeds the digest limits")

unsafe def digest (args : List String) : Outcome String := do
  let (path, name?) ← arguments args
  let env ← elaborate path (← source path)
  encode env (← match name? with
    | some name => named env name
    | none => sole env)

/-- The answer's one record on standard output, its status as the exit status. -/
unsafe def run (args : List String) : IO UInt32 := do
  let answer := match ← (digest args).run with
    | .ok text => Answer.digest text
    | .error (cause, why) => .failure cause (Fvapi.DigestAnswer.detail why)
  let out ← IO.getStdout
  out.write answer.print
  out.flush
  return answer.exit

end FvapiLean.Digest
