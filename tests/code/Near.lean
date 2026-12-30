import Fvapi.Code.Near
import Fvapi.Code.Report

/-! The nearest entry over files (contract `docs/contracts/U5-lookup.md` G4, G5), for the tests:
`fvapi-code-near OWN ID=FILE#FUNCTION#…`: each further argument = an entry about these functions of
FILE, by exported name or index. One line of JSON: the matches in order, each with its pairs + their
differences; the entries pass through their JSON form. -/
open Fvapi.Code
open Fvapi.Json (Value)

private def text (own : Option String) : Value := own.elim .null .str

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def source (path : String) : IO Source := do
  match Source.read (← IO.FS.readBinFile path) with
  | .ok own => return own
  | .error cause => failed s!"{path}: {cause.name}"

private def entry (argument : String) : IO Candidate := do
  let id :: rest := argument.splitOn "=" | failed argument
  let path :: functions := ("=".intercalate rest).splitOn "#" | failed argument
  let own ← source path
  let names := own.names
  let known ← functions.mapM fun one => do
    let some index := (one.toNat?).orElse fun _ => own.module_.exported one | failed one
    match own.known names index Fvapi.Hash.sha256 with
    | .ok (known, _) => return known
    | .error cause => failed s!"{one}: {cause.name}"
  let code : Code := ⟨own.numbers, known⟩
  let some back := Code.read code.value | failed "no way back"
  unless back == code do failed "another way back"
  return ⟨id, 1, back⟩

def main (args : List String) : IO UInt32 := do
  let path :: entries := args | return 2
  let own ← source path
  let names := own.names
  let ours := (own.defined names).filterMap fun index =>
    match own.known names index Fvapi.Hash.sha256 with
    | .ok (known, bytes) => some (Own.mk known bytes)
    | .error _ => none
  let found := nearest own.numbers ours (← entries.mapM entry)
  let index (known : Known) : Value := nat ((known.things.head?.map (·.index)).getD 0)
  let shown := found.map fun one => Value.object [("id", .str one.candidate.id),
    ("common", nat one.common), ("apart", nat one.apart),
    ("pairs", .arr (one.pairs.flatMap fun (proven, others) => others.map fun other =>
      Value.object [("proven", index proven), ("own", index other.known),
        ("differences", .arr ((differences one.candidate.code.numbers proven.things own.numbers
          other.known.things).map fun one =>
            .arr [.str one.what, text one.proven, text one.own]))]))]
  IO.println (String.fromUTF8! (Fvapi.Json.print (.arr shown)))
  return 0
