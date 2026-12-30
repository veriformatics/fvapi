import Fvapi.Code.Near
import Fvapi.Code.Report

/-! Fuzz target `code-listing` (contract `docs/contracts/U5-lookup.md` G9): the compiled reader of a
WebAssembly file, the listings of its functions, the record that an entry carries, on any input. A
refusal names a place of the file; the record is read back from its JSON as it was; each function is
the nearest one to itself, with no number apart. A violation panics, an abort under
`LEAN_ABORT_ON_PANIC=1` = the engine's crash. -/
namespace FvapiFuzz

open Fvapi.Code

private def inside (file : ByteArray) : Cause → Bool
  | .malformed place | .unsupported place => place ≤ file.size
  | .tooLarge => true

/-- The first eight functions alone: each may take a listing of two MiB. -/
@[export fvapi_fuzz_code_listing]
def codeListingTarget (file : ByteArray) : UInt8 :=
  match Source.read file with
  | .error cause => if inside file cause then 0 else
    panic! "code-listing: a refusal that names no place of the file"
  | .ok source =>
    let names := source.names
    let rows := (List.range (min 8 source.functions.size)).map
      (source.known names · Fvapi.Hash.sha256)
    let own := rows.filterMap fun row => row.toOption.map fun (known, bytes) => Own.mk known bytes
    let code : Code := ⟨source.numbers, own.map (·.known)⟩
    if rows.any fun | .error cause => !inside file cause | .ok _ => false then
      panic! "code-listing: a function's refusal that names no place of the file"
    else if Code.read code.value != some code then
      panic! "code-listing: a record read back as another one"
    else match nearest source.numbers own [⟨"own", 1, code⟩] with
      | [] => if own.isEmpty then 0 else panic! "code-listing: a file's own code is not near it"
      | [one] => if one.apart == 0 && one.pairs.length == own.length then 0 else
        panic! "code-listing: a file's own code is apart from it"
      | _ => panic! "code-listing: one entry, more than one match"

end FvapiFuzz
