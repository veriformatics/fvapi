import Fvapi.Client.Helper
import Fvapi.Client.Settings
import FvapiLean.Digest.Operation
import LeanExport.Basic

/-! `fvapi-digest --challenge RUN FILE [THEOREM]` (`docs/contracts/U9-client.md` D2–D4, E3): the
caller's statement; then, if the client wants it, an export of the caller's own environment that
states it under the name that a bundle gives it. It runs FILE's own code, as `fvapi digest` does. -/

namespace FvapiLean.Challenge

open Lean
open Fvapi.Client (Helper.first Helper.last Helper.readOrder Made Stated Unmade Unstated readName)
open FvapiLean.Digest

abbrev Act (ε : Type) := ExceptT (ε × String) IO

def digesting {α : Type} (act : Outcome α) : Act Unstated α := do
  match ← (act.run : IO _) with
  | .ok value => return value
  | .error (cause, why) => throw (.digest cause, why)

/-- The comparator's fixed targets as this release's profile has them. -/
def fixed : List Name :=
  match Fvapi.Client.Settings.readProfile Fvapi.Verify.sha256Hex .service
      Fvapi.Client.Settings.builtProfile.toUTF8 with
  | .ok profile => profile.comparatorTargets.filterMap readName
  | .error _ => []

/-- The modules that FILE's own header names. -/
def headed (path source : String) : IO (List String) := do
  let (header, _) ← Parser.parseHeader (Parser.mkInputContext source path)
  return (Elab.HeaderSyntax.imports header (includeInit := false)).toList.map (toString ·.module)

/-- D2. FILE's code gets no standard input: the client's words come there. -/
unsafe def stated (args : List String) : Act Unstated (Environment × ConstantInfo × Stated) := do
  let (path, name?) ← digesting (arguments args)
  let source ← digesting (source path)
  let nothing ← IO.mkRef {}
  let env ← digesting (IO.withStdin (.ofBuffer nothing) (elaborate path source))
  if env.header.isModule then
    throw (.moduleFile, s!"{path} is a module: Lean gives it its imports without their proofs. " ++
      "State the theorem in a file without the word module at its start")
  if let some lost := (``False :: ``sorryAx :: fixed).find? (!env.contains ·) then
    throw (.incompleteEnvironment, s!"{path} has no {lost}: a statement needs Lean's Init")
  let info ← digesting (match name? with
    | some name => named env name
    | none => sole env)
  let digest ← digesting (encode env info)
  let declaration := userName info
  unless readName declaration = some (privateToUserName info.name) do
    throw (.digest .unsupportedDeclaration, s!"no text names {declaration} alone")
  return (env, info, { declaration, digest, imports := ← headed path source })

/-! ## What the export says of a theorem -/

def nat? (record : Json) (key : String) : Option Nat :=
  (record.getObjVal? key).toOption.bind (·.getNat?.toOption)

/-- A line of the export's table of names: its place + the name. -/
def nameRow (names : Std.HashMap Nat Name) (line : String) : Option (Nat × Name) := do
  let record ← (Lean.Json.parse line).toOption
  let place ← nat? record "in"
  match record.getObjVal? "str", record.getObjVal? "num" with
  | .ok part, _ =>
    let text ← (part.getObjVal? "str").toOption.bind (·.getStr?.toOption)
    return (place, .str (← names[← nat? part "pre"]?) text)
  | _, .ok part => return (place, .num (← names[← nat? part "pre"]?) (← nat? part "i"))
  | _, _ => none

/-- The universe names in a theorem's record, if it is this theorem's. -/
def theoremRow (names : Std.HashMap Nat Name) (name : Name) (line : String) :
    Option (List Name) := do
  let record ← ((Lean.Json.parse line).toOption).bind (·.getObjVal? "thm" |>.toOption)
  guard (names[← nat? record "name"]? = some name)
  let places ← (record.getObjVal? "levelParams").toOption.bind (·.getArr?.toOption)
  places.toList.mapM fun place => do names[← place.getNat?.toOption]?

/-- The universe names that the export's own record of the theorem has. A wrong word there can make
a check fail, never pass: the comparator holds the two records against each other. -/
def labels (path : System.FilePath) (name : Name) : IO (Option (List Name)) := do
  let file ← IO.FS.Handle.mk path .read
  let mut names : Std.HashMap Nat Name := {(0, .anonymous)}
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    if line.startsWith "{\"in\":" then
      if let some (place, one) := nameRow names line then names := names.insert place one
    else if line.startsWith "{\"thm\":" then
      if let some found := theoremRow names name line then return some found
  return none

/-! ## The two exports -/

def addTheorem (env : Environment) (name : Name) (levelParams : List Name) (type : Expr) :
    Act Unmade Environment := do
  let value := mkApp2 (mkConst ``sorryAx [.zero]) type (mkConst ``Bool.true)
  match env.addDeclCore 0 0 (.thmDecl { name, levelParams, type, value }) none with
  | .ok env => return env
  | .error why => throw (.failed, s!"{name}: {← (why.toMessageData {}).toString}")

/-- These constants with all that they rest on, by Lean's own writer. -/
def export' (path : System.FilePath) (env : Environment) (names : List Name) : IO Unit := do
  let file ← IO.FS.Handle.mk path .write
  IO.withStdout (.ofHandle file) (LeanExport.dumpEnv env (some names))
  file.flush

def configuration (path : System.FilePath) (name : String) (permitted : List String) : IO Unit :=
  IO.FS.writeBinFile path (Fvapi.Client.Helper.line
    (Fvapi.Client.Helper.configuration name permitted))

/-- A name that the environment does not have. -/
def unused (env : Environment) : Name := Id.run do
  let mut name := `fvapi.canary
  let mut count := 0
  while env.contains name do
    count := count + 1
    name := .str `fvapi s!"canary{count}"
  return name

/-- D3 + D4. -/
def made (env : Environment) (info : ConstantInfo) (digest : String) (folder : System.FilePath)
    (order : Fvapi.Client.Helper.Order) : Act Unmade Made := do
  let wanted := order.wanted
  let some name := readName wanted.name
    | throw (.unprintable, s!"{wanted.name} is not a declaration name")
  unless wanted.name.toName = name do
    throw (.unprintable, s!"the comparator would read {wanted.name} as another name")
  let same (env : Environment) (info : ConstantInfo) : IO Bool := do
    match ← (encode env info).run with
    | .ok own => return own = digest
    | .error _ => return false
  let some names ← labels order.whole name
    | throw (.mismatch, s!"the export has no theorem {wanted.name}")
  unless names.length = info.levelParams.length ∧ names.eraseDups = names ∧ .anonymous ∉ names do
    throw (.mismatch, s!"the export's {wanted.name} has other universes than the statement")
  let env ← match env.find? name with
    | none =>
      addTheorem env name names
        (info.type.instantiateLevelParams info.levelParams (names.map .param))
    | some old => do
      unless kindOf env old matches .thm ∧ old.levelParams = names ∧ (← same env old) do
        throw (.taken, s!"the file has another {wanted.name}, the name that the bundle gives " ++
          "its theorem: state yours under another name")
      pure env
  -- Our own steps above are unproved, the encoder is proved: a check of the first by the second.
  let stands : Bool ← match env.find? name with
    | some own => same env own
    | none => pure false
  unless stands do throw (.failed, s!"{wanted.name} does not state what the file states")
  let listed := wanted.axioms.map (·.filterMap readName)
  let permitted := wanted.permitted.filter fun text => (readName text).any fun one =>
    one ≠ ``sorryAx && listed.all (·.contains one) &&
      (env.find? one).any fun info => kindOf env info matches .axiom
  let targets := wanted.targets.filterMap readName
  if let some lost := targets.find? (!env.contains ·) then
    throw (.failed, s!"the file's environment has no {lost}")
  let rest := permitted.filterMap readName ++ targets
  export' (folder / "challenge") env (name :: rest)
  configuration (folder / "challenge.json") wanted.name permitted
  let canary := unused env
  export' (folder / "canary") (← addTheorem env canary [] (mkConst ``False)) (canary :: rest)
  configuration (folder / "canary.json") canary.toString permitted
  let modules := Fvapi.Client.Helper.fromPackage wanted.paths env.header.moduleNames.toList
  return {
    name := wanted.name
    permitted
    canary := canary.toString
    modules := modules.map toString }

/-- RUN FILE [THEOREM]: every end of it is a record. -/
unsafe def run (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let say (line : ByteArray) : IO Unit := do
    out.write line
    out.flush
  match ← (stated args.tail).run with
  | .error (cause, why) =>
    say (Helper.first (.error (cause, Fvapi.DigestAnswer.detail why)))
    return cause.exit
  | .ok (env, info, own) =>
    say (Helper.first (.ok own))
    let line ← (← IO.getStdin).getLine
    if line.isEmpty then return 0
    let last ← match Helper.readOrder line.toUTF8 with
      | none => pure (.error (.failed, "the client's words cannot be read"))
      | some order =>
        try (made env info own.digest (args.headD "") order).run
        catch why => pure (.error (Unmade.failed, toString why))
    match last with
    | .ok one =>
      say (Helper.last (.ok one))
      return 0
    | .error (cause, why) =>
      say (Helper.last (.error (cause, Fvapi.DigestAnswer.detail why)))
      return 1

end FvapiLean.Challenge
