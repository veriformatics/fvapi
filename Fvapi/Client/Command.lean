import Fvapi.Client.Names
import Fvapi.Wire.Tables
import Fvapi.Wire.Model

/-! The commands that ask the service (contracts U9 D, E, U10 G): what their arguments say. -/
namespace Fvapi.Client

open Fvapi.Json (Value)

/-- A check (U10 G): the entry, the file whose bytes the checker is to judge, the specification +
the revision that he expects; the axioms that he permits where the certificate is to be checked
here; whether anything less than a certificate counts as a failure. -/
structure Checking where
  id : String
  file : String
  spec : String
  revision : Nat
  axioms : Option (List String)
  certified : Bool
  deriving Repr, DecidableEq

/-- The caller's side of a re-check: his file, the theorem in it, the axioms he permits. -/
structure Challenge where
  file : String
  name : Option String
  axioms : List String
  deriving Repr, DecidableEq

inductive Command where
  | lookup (keys : List (String × String)) (challenge : Option Challenge)
  | fetch (what : String) (revision : Option Nat) (folder : String)
  | verify (folder : String) (challenge : Challenge) (whole : Option String)
  | check (one : Checking)
  deriving Repr, DecidableEq

namespace Command

abbrev Options := List (String × String)

/-- Options with one value each + flags without one, none twice, + what stands between them. -/
def split (known : List String) (flags : List String) :
    List String → Except String (Options × List String)
  | [] => .ok ([], [])
  | item :: rest =>
    if flags.contains item then do
      let (options, others) ← split known flags rest
      if (options.lookup item).isSome then .error s!"{item} is there twice"
      else .ok ((item, "") :: options, others)
    else if known.contains item then
      match rest with
      | [] => .error s!"{item} needs a value"
      | value :: later => do
        let (options, others) ← split known flags later
        if (options.lookup item).isSome then .error s!"{item} is there twice"
        else .ok ((item, value) :: options, others)
    else if item.startsWith "-" then .error s!"no such option: {item}"
    else do
      let (options, others) ← split known flags rest
      .ok (options, item :: others)

/-- Decimal digits without a leading zero, 1 to `most`. -/
def number (text : String) (most : Nat) : Option Nat :=
  let digits := text.toList
  if digits.all Char.isDigit then
    match digits.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 with
    | 0 => none
    | n => if n ≤ most ∧ toString n = text then some n else none
  else none

def challenge (options : Options) : Except String (Option Challenge) :=
  let needs := ["--theorem", "--axioms"].filter fun one => (options.lookup one).isSome
  match options.lookup "--challenge", needs with
  | none, [] => .ok none
  | none, one :: _ => .error s!"{one} goes with --challenge FILE"
  | some file, _ =>
    match axiomList ((options.lookup "--axioms").getD standardAxioms) with
    | none => .error "--axioms takes names of axioms between commas, sorryAx is none"
    | some axioms => .ok (some ⟨file, options.lookup "--theorem", axioms⟩)

/-- The members of a lookup by the options that give them. -/
def keyOptions : List (String × String) :=
  [("--spec", "spec_id"), ("--sha256", "artifact_sha256"), ("--digest", "statement_digest")]

def keyValue (keys : List (String × String)) : Value :=
  .object (keys.map fun (name, text) => (name, .str text))

/-- What the arguments ask for, + the profile that they name. -/
def read : List String → Except String (Command × Option String)
  | "lookup" :: args => do
    let (options, others) ← split
      ["--spec", "--sha256", "--digest", "--challenge", "--theorem", "--axioms", "--profile"] []
      args
    unless others.isEmpty do throw s!"lookup takes options alone, not {others.headD ""}"
    let keys := keyOptions.filterMap fun (option, name) =>
      (options.lookup option).map fun text => (name, text)
    unless Decidable.decide (Wire.HasShape Wire.keys (keyValue keys)) do
      throw "--spec takes an id, --sha256 64 lowercase hex digits, \
        --digest the text of fvapi digest"
    let stated ← challenge options
    if stated.isSome ∧ (options.lookup "--digest").isSome then
      throw "--challenge brings its own digest: no --digest beside it"
    if stated.isNone ∧ (options.lookup "--profile").isSome then
      throw "--profile goes with --challenge FILE"
    if stated.isNone ∧ keys.isEmpty then throw "lookup needs a key or --challenge FILE"
    return (.lookup keys stated, options.lookup "--profile")
  | "fetch" :: args => do
    let (options, others) ← split ["--revision", "-o"] [] args
    let [what] := others | throw "fetch takes one entry id or one SHA-256"
    let some folder := options.lookup "-o" | throw "fetch needs -o DIR"
    let named := Decidable.decide (Wire.HasShape (.scalar .sha256) (.str what))
    unless named || Decidable.decide (Wire.HasShape (.scalar .ident) (.str what)) do
      throw s!"{what} is no entry id and no SHA-256"
    let revision ← match options.lookup "--revision" with
      | none => pure none
      | some text => match number text 9007199254740991 with
        | none => throw s!"{text} is no revision"
        | some n => pure (some n)
    if named ∧ revision.isSome then throw "an archive's SHA-256 has no revisions"
    return (.fetch what revision folder, none)
  | "verify" :: args => do
    let (options, others) ←
      split ["--challenge", "--theorem", "--axioms", "--export", "--profile"] [] args
    let [folder] := others | throw "verify takes one directory"
    let some stated ← challenge options | throw "verify needs --challenge FILE"
    return (.verify folder stated (options.lookup "--export"), options.lookup "--profile")
  | "check" :: args => do
    let (options, others) ← split ["--spec", "--revision", "--axioms", "--profile"]
      ["--verify", "--require-certificate"] args
    let [id, file] := others | throw "check takes an entry id and a file"
    let some spec := options.lookup "--spec" | throw "check needs --spec ID"
    unless [id, spec].all (Decidable.decide <| Wire.HasShape (.scalar .ident) <| .str ·) do
      throw "an entry and a specification have ids: small letters, digits, . _ -"
    let some revision := (options.lookup "--revision").bind (number · 9007199254740991)
      | throw "check needs --revision N"
    let verified := (options.lookup "--verify").isSome
    if let some lone := ["--axioms", "--profile"].find? fun one =>
        !verified && (options.lookup one).isSome then
      throw s!"{lone} goes with --verify"
    let some axioms := axiomList ((options.lookup "--axioms").getD standardAxioms)
      | throw "--axioms takes names of axioms between commas, sorryAx is none"
    return (.check {
      id, file, spec, revision
      axioms := if verified then some axioms else none
      certified := verified || (options.lookup "--require-certificate").isSome },
      options.lookup "--profile")
  | _ => .error "no such command"

end Command

end Fvapi.Client
