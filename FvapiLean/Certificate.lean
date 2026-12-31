import Fvapi.Check.Order
import FvapiLean.Certificate.Proof
import FvapiLean.Challenge
import Lake.Check.Compare
import Lake.Check.Util
import LeanExport.Parse

/-! `fvapi-digest --certificate RUN` (`docs/contracts/U10-check.md` C): the statement that a checker
gives this answer on the bytes of `RUN/input`, as a challenge; its proof too, where there is none
yet. No module of an entry is imported, none of its code runs: what the checker is made of comes out
of an export, as terms. -/
namespace FvapiLean.Certificate

open Lean
open Fvapi.Check (Asked chunks kit)
open Fvapi.Client (Helper.last Made Unmade readName)
open FvapiLean.Challenge (Act)
open LeanExport (ExportedEnv)

/-- The text of the kit that this program knows. -/
def kitText : String := include_str "../FvapiKit.lean"

/-- The most bytes of a certificate (C5). -/
def limit : Nat := 16777216

/-- Lean's own `Init` + the kit, nothing else. -/
unsafe def ground : Act Unmade Environment := do
  match ← (Digest.elaborate "FvapiKit.lean" kitText).run with
  | .ok env => return env
  | .error (_, why) => throw (.failed, s!"the kit: {why}")

def parsed (path : System.FilePath) : IO ExportedEnv :=
  IO.FS.withFile path .read fun file => LeanExport.parseStream (.ofHandle file)

/-- The checker with all that it needs, as the export has it: the way the comparator goes. -/
partial def reached (x : ExportedEnv) (from' : Name) : Except String (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut work := [from']
  repeat
    let name :: rest := work | break
    work := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := x.constMap[name]? | throw s!"the export has no {name}"
    if info.isUnsafe || info.isPartial then throw s!"{name} is not safe"
    let (_, more) := (Lake.Check.runForUsedConsts (m := StateM (List Name)) info
      fun one => modify (one :: ·)).run work
    work := more
  return seen

def constructor (x : ExportedEnv) (name : Name) : Except String Constructor :=
  match x.constMap[name]? with
  | some (.ctorInfo one) => return { name, type := one.type }
  | _ => throw s!"the export has no constructor {name}"

def inductive' (x : ExportedEnv) (name : Name) : Except String InductiveType := do
  match x.constMap[name]? with
  | some (.inductInfo one) =>
    return { name, type := one.type, ctors := ← one.ctors.mapM (constructor x) }
  | _ => throw s!"the export has no type {name}"

/-- What has to be declared for a constant; none for what comes with another one. -/
def declaration? (x : ExportedEnv) : ConstantInfo → Except String (Option Declaration)
  | .axiomInfo v => return some (.axiomDecl v)
  | .defnInfo v => return some (.defnDecl v)
  | .thmInfo v => return some (.thmDecl v)
  | .opaqueInfo v => return some (.opaqueDecl v)
  | .quotInfo v => throw s!"the export brings a {v.name} of its own"
  | .ctorInfo _ | .recInfo _ => return none
  | .inductInfo v => do
    unless v.all.head? = some v.name do return none
    return some (.inductDecl v.levelParams v.numParams (← v.all.mapM (inductive' x)) v.isUnsafe)

/-- What the checker needs + neither `Init` nor the kit has, unchecked, in the export's order. -/
def extended (env : Environment) (x : ExportedEnv) (names : Std.HashSet Name) :
    Except String Environment := do
  let mut env := env
  for name in x.constOrder do
    if names.contains name && !env.contains name then
      let some info := x.constMap[name]? | throw s!"the export has no {name}"
      if let some declaration ← declaration? x info then
        match env.addDeclCore 0 0 declaration none (doCheck := false) with
        | .ok more => env := more
        | .error _ => throw s!"{name} cannot be declared"
  return env

/-- The type that a checker has (A). -/
def checker' : Expr → Bool
  | .forallE _ (.const ``ByteArray []) answer _ => answer == answer'
  | _ => false

/-- The body of the checker of this name. -/
def body (x : ExportedEnv) (checker : Name) : Except String Expr :=
  match x.constMap[checker]? with
  | some (.defnInfo v) =>
    if v.levelParams.isEmpty && checker' v.type then return v.value
    else throw s!"{checker} is no function from bytes to a verdict + a value"
  | _ => throw s!"the export has no definition {checker}"

/-- Without the recursors that a type within another one brings the writer stops: only the
kernel's own environment has them all. -/
def settled (env : Environment) : Environment := .ofKernelEnv env.toKernelEnv

def failing {α : Type} : Except String α → Act Unmade α
  | .ok one => return one
  | .error why => throw (.failed, why)

/-- C1 + C2. -/
unsafe def made (folder : System.FilePath) (asked : Asked) : Act Unmade Made := do
  let some checker := readName asked.declaration
    | throw (.unprintable, s!"{asked.declaration} is not a declaration name")
  let input ← IO.FS.readBinFile (folder / "input")
  let x ← parsed asked.source
  let body ← failing (body x checker)
  let names ← failing (reached x checker)
  let ground ← ground
  let env ← failing (extended ground x names)
  if names.any space.isPrefixOf || env.contains theoremName then
    throw (.taken, s!"the checker needs a constant of the name {space}")
  let targets ← asked.targets.mapM fun text => do
    let some one := (readName text).filter env.contains | throw (.failed, s!"there is no {text}")
    return one
  let list := chunks input.data.toList
  let output := kit asked.output
  let certificate ← match asked.certificate with
    | some path => pure (path : System.FilePath)
    | none => do
      let (_, now) ← failing ((prove checker body list asked.verdict output).run { env })
      let path := folder / "export"
      Challenge.export' path (settled now.env) (theoremName :: targets)
      if limit < (← path.metadata).byteSize.toNat then
        throw (.failed, "the certificate is too long")
      pure path
  let c ← parsed certificate
  -- An axiom that the export alone brings has the statement that the export gives it.
  let permitted := asked.axioms.filter fun text => (readName text).any fun one =>
    one ≠ ``sorryAx && (ground.find? one).any (· matches .axiomInfo _) &&
      (c.constMap[one]?).any (· matches .axiomInfo _)
  let rest := permitted.filterMap readName ++ targets
  let type := statement checker list asked.verdict output
  let value := mkApp2 (mkConst ``sorryAx [.zero]) type (mkConst ``Bool.true)
  let stated ← match env.addDeclCore 0 0
      (.thmDecl { name := theoremName, levelParams := [], type, value }) none
      (doCheck := false) with
    | .ok env => pure env
    | .error _ => throw (.failed, "the statement cannot be declared")
  Challenge.export' (folder / "challenge") (settled stated) (theoremName :: rest)
  -- The checker of the challenge is the export's, down to the last constant that it needs. The
  -- fixed targets are those that a literal needs without naming them.
  let own ← parsed (folder / "challenge")
  if let .error why := Lake.Check.compareAt own x #[] #[] (checker :: targets).toArray then
    throw (.failed, s!"the export's checker is another one: {why}")
  Challenge.configuration (folder / "challenge.json") theoremName.toString permitted
  let canary := Challenge.unused env
  Challenge.export' (folder / "canary")
    (settled (← Challenge.addTheorem env canary [] (mkConst ``False))) (canary :: rest)
  Challenge.configuration (folder / "canary.json") canary.toString permitted
  return { name := theoremName.toString, permitted, canary := canary.toString, modules := [] }

/-- RUN: what is asked for comes as one line on standard input; every end of it is a record. -/
unsafe def run (folder : String) : IO UInt32 := do
  let out ← IO.getStdout
  let last ← match Asked.read (← (← IO.getStdin).getLine).toUTF8 with
    | none => pure (.error (.failed, "what is asked for cannot be read"))
    | some asked =>
      try (made folder asked).run catch why => pure (.error (Unmade.failed, toString why))
  match last with
  | .ok one =>
    out.write (Helper.last (.ok one))
    out.flush
    return 0
  | .error (cause, why) =>
    out.write (Helper.last (.error (cause, Fvapi.DigestAnswer.detail why)))
    out.flush
    return 1

end FvapiLean.Certificate
