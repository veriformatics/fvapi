import Fvapi.Code.Record
import Fvapi.DigestAnswer

/-! `fvapi fingerprint FILE [FUNCTION]...` (contract `docs/contracts/U5-lookup.md` G6): the
functions of a WebAssembly file by their code, computed here; the file, the fingerprints + the names
stay on this machine. -/
namespace Fvapi.Code

open Fvapi.Json (Value)
open Fvapi.DigestAnswer (detail)

/-- Why there is no report: its name, `docs/api.md`'s outcome code, the exit status. -/
inductive Failure
  | usage | unreadableFile | missingFunction | file (cause : Cause)

def Cause.name : Cause → String
  | .malformed _ => "malformed" | .unsupported _ => "unsupported" | .tooLarge => "too_large"

def Cause.detail : Cause → String
  | .malformed place => s!"no module of the binary format, at byte {place}"
  | .unsupported place => s!"a form that cf1 leaves out, at byte {place}"
  | .tooLarge => s!"more than {mostThings} things or a listing of more than {mostBytes} bytes"

def Cause.exit : Cause → UInt32
  | .unsupported _ => 6 | _ => 2

def Failure.text : Failure → String
  | .usage => "usage" | .unreadableFile => "unreadable_file"
  | .missingFunction => "missing_function" | .file cause => cause.name

def Failure.code : Failure → String
  | .usage => "usage" | .file cause => cause.name | _ => "malformed"

def Failure.exit : Failure → UInt32
  | .file cause => cause.exit | _ => 2

/-- A function of the file: its lowest name that fits, its code or why that has no fingerprint. -/
structure Row where
  name : Option String
  index : Nat
  code : Except Cause Known

def Row.value (own : Row) : Value := .object (maybe "name" .str own.name ++
    [("index", nat own.index)] ++
  match own.code with
  | .ok known => [("fingerprint", .str known.fingerprint),
      ("things", .str (thingsText known.things))]
  | .error cause => [("refused", .str cause.name), ("detail", .str cause.detail)])

def Row.line (own : Row) : String :=
  (match own.code with
    | .ok known => known.fingerprint
    | .error cause => s!"- {cause.name}") ++ "  " ++ own.name.elim s!"#{own.index}" detail ++ "\n"

/-- The function that is asked for: `#` + its index in decimal, else a name under which it is
exported; one that the file defines. -/
def Source.find (source : Source) (asked : String) : Option Nat := do
  let index ← match asked.toList with
    | '#' :: digits => (decimal? digits).orElse fun _ => source.module_.exported asked
    | _ => source.module_.exported asked
  if source.imports ≤ index && index < source.functions.size then some index else none

/-- The rows: the functions asked for, each once; without any, all exported ones that the file
defines. Ascending. -/
def Source.rows (source : Source) (asked : List String) : Except String (List Row) := do
  let names := source.names
  let indices ← if asked.isEmpty then pure (source.defined names) else do
    let picked ← asked.mapM fun one => match source.find one with
      | some index => pure index
      | none => throw one
    pure ((List.range source.functions.size).filter picked.contains)
  return indices.map fun index =>
    ⟨(names[index]?.join).join, index, (source.known names index Hash.sha256).map (·.1)⟩

/-- Exit 0 where every row has a fingerprint or no function was named; 2 goes before 6. -/
def status (asked : List String) (rows : List Row) : UInt32 :=
  if asked.isEmpty then 0 else
    let exits := rows.filterMap fun row => match row.code with
      | .ok _ => none
      | .error cause => some cause.exit
    if exits.contains 2 then 2 else exits.head?.getD 0

def reportValue (artifact : String) (source : Source) (rows : List Row) : Value :=
  .object [("artifact_sha256", .str artifact),
    ("code", .object (source.numbers.members ++ [("functions", .arr (rows.map Row.value))]))]

end Fvapi.Code
