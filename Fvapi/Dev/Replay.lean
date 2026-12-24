import Fvapi.Dev
import Fvapi.Verify.Replay

/-! `fvapi dev replay`. -/

namespace Fvapi.Dev

open Fvapi.Verify

/-- Replay takes its challenge and allowlist independently of the package under test. -/
def replayFlags (args : List String) : Option Replay.Options := do
  let rec flags (fields : List (String × String)) (json : Bool) :
      List String → Option (List (String × String) × Bool)
    | [] => some (fields, json)
    | "--json" :: rest => flags fields true rest
    | key :: value :: rest =>
      if ["--package", "--inventory", "--profile", "--expected-source", "--axioms"].contains key &&
          !value.startsWith "--" && !(fields.any (·.1 == key)) then
        flags ((key, value) :: fields) json rest
      else none
    | _ => none
  let (fields, json) ← flags [] false args
  let axioms ← fields.lookup "--axioms"
  let axioms := if axioms.isEmpty then [] else axioms.splitOn ","
  unless axioms.all Replay.safeName do none
  return {
    packagePath := ← fields.lookup "--package"
    inventoryPath := ← fields.lookup "--inventory", profilePath := ← fields.lookup "--profile"
    expectedSource := ← fields.lookup "--expected-source", axioms, json }

/-- Flags in any order; an unrecognized or incomplete invocation exits 2. -/
def runReplay (args : List String) : IO UInt32 := do
  match replayFlags args with
  | none => refuse
  | some opts =>
    let cwd ← IO.currentDir
    let absolute (p : System.FilePath) := if p.isAbsolute then p else cwd / p
    Replay.run { opts with
      packagePath := absolute opts.packagePath
      inventoryPath := absolute opts.inventoryPath
      profilePath := absolute opts.profilePath
      expectedSource := absolute opts.expectedSource }

end Fvapi.Dev
