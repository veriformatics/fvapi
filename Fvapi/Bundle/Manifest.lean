import Fvapi.Bundle.Archive
import Fvapi.Json.Decode
import Fvapi.Json.Print
import Fvapi.Json.Valid
import Fvapi.Wire.Model
import Fvapi.Wire.Tables

/-! A bundle's manifest (contract `docs/contracts/U8-bundles.md` part B): one text for one
manifest. The reader prints anew what it has understood + compares: a member that it does not know,
another order, another way to write a number are never looked at one by one. -/
namespace Fvapi.Bundle.Manifest

open Fvapi.Json (Value)
open Fvapi.Wire (Schema Field)

/-- The longest manifest; also what a hostile text can cost before its first rule is looked at. -/
def limit : Nat := 4194304

/-- The bytes of each piece of an export but the last. -/
def piece : Nat := 4194304

/-! The print. -/

def texts (items : List String) : Value := .arr (items.map .str)

def fileValue (file : Listed) : Value :=
  .object [("path", .str file.path), ("bytes", .int file.bytes), ("sha256", .str file.sha256)]

def proofValue (proof : Proved) : Value :=
  .object [("axioms", texts proof.axioms), ("export", .int proof.place)]

def exportValue (each : Export) : Value :=
  .object [("axioms", texts each.axioms), ("bytes", .int each.bytes), ("pieces", texts each.pieces),
    ("sha256", .str each.sha256)]

def foreignValue (part : Foreign) : Value :=
  .object [("path", .str part.path), ("licence_spdx", .str part.licence),
    ("source", .str part.source)]

def value (manifest : Manifest) : Value :=
  .object ([("format", .str "fvapi.bundle.v1"), ("entry", manifest.entry),
    ("files", .arr (manifest.files.map fileValue)), ("profile", .str manifest.profile),
    ("proofs", .arr (manifest.proofs.map proofValue)),
    ("exports", .arr (manifest.exports.map exportValue))] ++
      match manifest.foreign with
      | [] => []
      | parts => [("third_party", .arr (parts.map foreignValue))])

def print (manifest : Manifest) : Bytes := Json.print (value manifest)

/-! The rules. -/

private def must (name : String) (kind : Schema) : Field := (name, true, kind)
private def list (least most : Nat) (members : List Field) : Schema :=
  .array least most (.record members)
private def names (least most : Nat) (kind : Wire.Scalar) : Schema :=
  .array least most (.scalar kind)

/-- An entry revision's members on the wire without those that the service adds; `terms` is always
there. -/
def entryFields : List Field :=
  (Wire.entrySummaryFields.filter (·.1 ≠ "has_checker")).map (fun (name, required, kind) =>
    (name, required || name == "terms", kind)) ++ [("checker", false, Wire.checker)]

/-- Any text: the archive has the rules for its files' paths. -/
private def path : Field := must "path" (.scalar (.text 0 Json.maxStringBytes))

def table : Schema := .record [
  must "format" (.scalar (.oneOf ["fvapi.bundle.v1"])), must "entry" (.record entryFields),
  must "files" (list 0 4095 [path, must "bytes" (.scalar .nat),
    must "sha256" (.scalar .sha256)]),
  must "profile" (.scalar .profileId),
  must "proofs" (list 1 256 [must "axioms" (names 0 256 .leanName),
    must "export" (.scalar .nat)]),
  must "exports" (list 1 256 [must "axioms" (names 0 256 .leanName), must "bytes" (.scalar .pos),
    must "pieces" (names 1 10000 .sha256), must "sha256" (.scalar .sha256)]),
  ("third_party", false, list 1 4095 [path, must "licence_spdx" (.scalar .spdx),
    must "source" (.scalar (.text 1 1024))])]

/-- An entry's targets, each as its members in the order in which they are compared. -/
def targets (entry : Value) : List (List String) :=
  (((entry.get? "targets").bind Value.asArr?).getD []).map fun target =>
    ["spec_id", "statement_digest", "module", "declaration"].map fun name =>
      ((target.get? name).bind Value.asStr?).getD ""

/-- How many exports the places name, if each one is an earlier place or the next new one. -/
def used : (seen : Nat) → List Nat → Option Nat
  | seen, [] => some seen
  | seen, place :: rest =>
    if place < seen then used seen rest else if place = seen then used (seen + 1) rest else none

/-- What the table does not say. The table comes first: it bounds every list. -/
def fine (manifest : Manifest) : Bool :=
  let value := value manifest
  let targets := targets manifest.entry
  decide (Wire.HasShape table value) && decide (Wire.HasKnown table value) && Json.valid value &&
    decide (targets.Pairwise (· < ·)) && manifest.proofs.length == targets.length &&
    manifest.proofs.all (Archive.ascending ·.axioms) &&
    used 0 (manifest.proofs.map (·.place)) == some manifest.exports.length &&
    decide (manifest.exports.map (·.sha256)).Nodup &&
    manifest.exports.all (fun each => Archive.ascending each.axioms &&
      each.pieces.length == (each.bytes + (piece - 1)) / piece) &&
    (manifest.foreign.map (·.path)).isSublist (manifest.files.map (·.path)) &&
    decide (manifest.foreign.map (·.path)).Nodup

/-! The reader. -/

def text? (value : Value) (name : String) : Option String := (value.get? name).bind Value.asStr?

def number? (value : Value) (name : String) : Option Nat :=
  ((value.get? name).bind Value.asInt?).map Int.toNat

def list? {α : Type} (item? : Value → Option α) (value : Value) (name : String) :
    Option (List α) :=
  ((value.get? name).bind Value.asArr?).bind (·.mapM item?)

def file? (value : Value) : Option Listed := do
  let path ← text? value "path"
  let bytes ← number? value "bytes"
  let sha256 ← text? value "sha256"
  return { path, bytes, sha256 }

def proof? (value : Value) : Option Proved := do
  let axioms ← list? Value.asStr? value "axioms"
  let place ← number? value "export"
  return { axioms, place }

def export? (value : Value) : Option Export := do
  let axioms ← list? Value.asStr? value "axioms"
  let bytes ← number? value "bytes"
  let pieces ← list? Value.asStr? value "pieces"
  let sha256 ← text? value "sha256"
  return { axioms, bytes, pieces, sha256 }

def foreign? (value : Value) : Option Foreign := do
  let path ← text? value "path"
  let licence ← text? value "licence_spdx"
  let source ← text? value "source"
  return { path, licence, source }

/-- Absent = nothing of others. -/
def parts? (value : Value) : Option (List Foreign) :=
  match value.get? "third_party" with
  | none => some []
  | some _ => list? foreign? value "third_party"

def view? (value : Value) : Option Manifest := do
  let entry ← value.get? "entry"
  let files ← list? file? value "files"
  let profile ← text? value "profile"
  let proofs ← list? proof? value "proofs"
  let exports ← list? export? value "exports"
  let foreign ← parts? value
  return { entry, files, profile, proofs, exports, foreign }

def read (text : Bytes) : Option Manifest :=
  if limit < text.size then none
  else match Json.decode text with
    | .error _ => none
    | .ok value => match view? value with
      | none => none
      | some manifest =>
        if fine manifest = true ∧ print manifest = text then some manifest else none

/-! What a manifest is asked. -/

/-- The bytes of the piece at `place` of an export. -/
def sizeAt (each : Export) (place : Nat) : Nat :=
  if place + 1 < each.pieces.length then piece else each.bytes - piece * place

/-- The size of the first piece of this name. -/
def pieceSize? (manifest : Manifest) (sha256 : String) : Option Nat :=
  manifest.exports.findSome? fun each => (each.pieces.idxOf? sha256).map (sizeAt each)

end Fvapi.Bundle.Manifest
