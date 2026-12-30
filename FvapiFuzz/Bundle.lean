import Fvapi.Bundle.Plan
import Fvapi.Bundle.Read

/-! Fuzz target `bundle-read` (contract `docs/contracts/U8-bundles.md` F): what reads a bundle, on
any bytes. The first byte chooses what the rest is: an archive | a manifest | files for the writer |
files behind a manifest that is then made to list them. What is read is written back to the same
bytes; what keeps the rules is read back from what the writer makes of it, all else is refused; each
step of a plan finds the directory above it. A violation panics, an abort under
`LEAN_ABORT_ON_PANIC=1` = the engine's crash. -/
namespace FvapiFuzz

open Fvapi.Bundle

/-- No SHA-256: a digest that no mutation can hit would hide all that stands behind its check. -/
private def oneHash (_ : Bytes) : String := String.ofList (List.replicate 64 '0')

private def walks (content : Content) : Bool := Id.run do
  let mut made : Std.HashSet (List String) := {[]}
  for step in plan content do
    unless made.contains step.way.dropLast && !made.contains step.way do return false
    if let .directory way := step then made := made.insert way
  return true

private def ofArchive (bytes : Bytes) : Option String :=
  match Archive.read bytes, read oneHash bytes with
  | .error _, .error _ => none
  | .error _, .ok _ => some "a bundle that is no archive"
  | .ok content, whole =>
    if Archive.write content != bytes then some "an archive that the writer does not make"
    else if !walks content then some "a step without its place"
    else match whole with
      | .error _ => none
      | .ok bundle =>
        if write bundle == bytes then none else some "a bundle that is not written back"

private def ofManifest (text : Bytes) : Option String := do
  let manifest ← Manifest.read text
  let sized (name : String) : Bool := (Manifest.pieceSize? manifest name).any fun size =>
    0 < size && size ≤ Manifest.piece
  if Manifest.print manifest != text then some "a manifest that is not its own print"
  else if manifest.exports.all fun each => each.pieces.all sized then none
  else some "a piece without a size"

/-- One byte = a path's length, the path, two bytes = the length of what is in the file, that. -/
private partial def filesOf (bytes : Bytes) (start : Nat := 0) (made : Content := []) : Content :=
  if bytes.size ≤ start then made.reverse else
    let byte (at_ : Nat) : Nat := (bytes[at_]?.getD 0).toNat
    let stop := start + 1 + byte start % 128
    let path := (String.fromUTF8? (bytes.extract (start + 1) stop)).getD "?"
    let next := stop + 2 + byte stop + 256 * byte (stop + 1)
    filesOf bytes next (⟨path, bytes.extract (stop + 2) next⟩ :: made)

private def ofFiles (content : Content) : Option String :=
  let bytes := Archive.write content
  match Archive.read bytes, (Archive.ruled content).isOk with
  | .ok back, true => if back = content then none else some "other files than were written"
  -- A path that breaks the rules can have the same header as another one.
  | .ok back, false => if Archive.write back == bytes then none else some "a rule that is not kept"
  | .error _, false => none
  | .error _, true => some "good files that are refused"

private def ofBundle (rest : Bytes) : Option String := do
  let byte (at_ : Nat) : Nat := (rest[at_]?.getD 0).toNat
  let stop := 3 + byte 0 + 256 * byte 1 + 65536 * byte 2
  let manifest ← Manifest.read (rest.extract 3 stop)
  let files := filesOf (rest.extract stop rest.size)
  let bundle : Bundle := ⟨{ manifest with files := files.map (listed oneHash) }, files⟩
  let bytes := write bundle
  let text := Manifest.print bundle.manifest
  let keeps :=
    (Archive.ruled (⟨"manifest.json", text⟩ :: files)).isOk && (Manifest.read text).isSome
  match read oneHash bytes, keeps with
  | .ok back, true => if write back == bytes then none else some "another bundle than was written"
  | .error _, false => none
  | .ok _, false => some "a bundle that breaks a rule"
  | .error _, true => some "a good bundle that is refused"

@[export fvapi_fuzz_bundle_read]
def bundleReadTarget (input : ByteArray) : UInt8 :=
  let rest := input.extract 1 input.size
  let wrong := match (input[0]?.getD 0).toNat % 4 with
    | 0 => ofArchive rest
    | 1 => ofManifest rest
    | 2 => ofFiles (filesOf rest)
    | _ => ofBundle rest
  match wrong with
  | some what => panic! "bundle-read: " ++ what
  | none => 0

end FvapiFuzz
