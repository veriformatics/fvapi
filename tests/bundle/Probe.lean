import Fvapi.Bundle.Take
import Fvapi.Bundle.Unpack
import Fvapi.Wire.Decide

/-! The bundle's functions over files, for the tests (contract `docs/contracts/U8-bundles.md` F):
each line of standard input = a JSON array of texts, a word + its arguments; each gets one line of
JSON.

  archive FILE | bundle FILE | manifest FILE   what it holds, or `cause`
  pack OUT PATH FILE PATH FILE …               the archive of these files, or `cause`
  piece MANIFEST SHA256                        the size that the manifest gives this piece, or null
  object archive|piece BYTES SHA256 FILE       is FILE the object of that size + hash?
  export MANIFEST PLACE FILE …                 are the FILEs the pieces of that export?
  hit ARCHIVE ANSWER | entry ARCHIVE REVISION  does it agree with what the service said, as a client
                                               of the page reads it (no such answer: false)?
  unpack ARCHIVE PATH                          `done`, or `why` not -/
open Fvapi.Bundle
open Fvapi.Json (Value)

private def nat (number : Nat) : Value := .int number

private def hash (bytes : ByteArray) : String := Fvapi.Hash.hex (Fvapi.Hash.sha256 bytes)

private def Fvapi.Bundle.Cause.name : Cause → String
  | .size => "size" | .header => "header" | .path => "path" | .order => "order"
  | .padding => "padding" | .end => "end" | .manifest => "manifest" | .files => "files"

private def refused (cause : Cause) : Value := .object [("cause", .str cause.name)]

private def shown (content : Content) : Value :=
  .arr (content.map fun file =>
    .arr [.str file.path, nat file.bytes.size, .str (hash file.bytes)])

private def said (route : Fvapi.Wire.Route) (path : String) (agrees : Value → Bool) : IO Value := do
  match Fvapi.Wire.decideResponse route 200 (← IO.FS.readBinFile path) with
  | .ok (.json value) => return .bool (agrees value)
  | _ => return .bool false

private def files : List String → IO Content
  | path :: file :: rest => return ⟨path, ← IO.FS.readBinFile file⟩ :: (← files rest)
  | [] => return []
  | [path] => throw (IO.userError s!"{path}: without a file")

private def named (path : String) (manifest : Manifest → IO Value) : IO Value := do
  match Manifest.read (← IO.FS.readBinFile path) with
  | none => return refused .manifest
  | some own => manifest own

private def whole (path : String) (bundle : Bytes → Bundle → IO Value) : IO Value := do
  let bytes ← IO.FS.readBinFile path
  match Fvapi.Bundle.read hash bytes with
  | .error cause => return refused cause
  | .ok own => bundle bytes own

private def pieces (manifest : Manifest) : Value :=
  .arr (manifest.exports.map fun each => .arr (each.pieces.mapIdx fun place sha256 =>
    .arr [.str sha256, nat (Manifest.sizeAt each place)]))

private def answer : List String → IO Value
  | ["archive", file] => do
    match Archive.read (← IO.FS.readBinFile file) with
    | .error cause => return refused cause
    | .ok content => return .object [("files", shown content)]
  | "pack" :: out :: rest => do
    let content ← files rest
    if let .error cause := Archive.ruled content then return refused cause
    let bytes := Archive.write content
    IO.FS.writeBinFile out bytes
    return .object [("bytes", nat bytes.size)]
  | ["manifest", file] => named file fun manifest => return .object [("pieces", pieces manifest)]
  | ["piece", file, sha256] => named file fun manifest =>
    return ((Manifest.pieceSize? manifest sha256).map nat).getD .null
  | ["bundle", file] => whole file fun _ bundle =>
    return .object [("files", shown bundle.files), ("pieces", pieces bundle.manifest),
      ("unpacked_bytes", nat (unpacked bundle))]
  | ["object", kind, bytes, sha256, file] => do
    let ruled := if kind == "archive" then archiveCounts hash else counts hash Manifest.piece
    return .bool (ruled (bytes.toNat?.getD 0) sha256 (← IO.FS.readBinFile file))
  | "export" :: file :: place :: rest => named file fun manifest => do
    let some each := manifest.exports[place.toNat?.getD 0]? | return .null
    let objects ← rest.mapM fun (path : String) => IO.FS.readBinFile path
    return .bool (exportCounts hash each objects)
  | ["hit", file, answer] => whole file fun packed bundle =>
    said .lookup answer (hitAgrees hash packed bundle)
  | ["entry", file, revision] => whole file fun packed bundle =>
    said .entry revision (entryAgrees hash packed bundle)
  | ["unpack", file, path] => do
    match Archive.read (← IO.FS.readBinFile file) with
    | .error cause => return refused cause
    | .ok content => match ← Unpack.run content path with
      | .ok () => return .object [("done", .bool true)]
      | .error why => return .object [("why", .str why)]
  | line => throw (IO.userError s!"no such line: {line}")

def main : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let words ← match Fvapi.Json.decode line.trimAsciiEnd.toString.toUTF8 with
      | .ok (.arr items) => pure (items.filterMap Value.asStr?)
      | _ => throw (IO.userError s!"no array: {line}")
    output.write ((Fvapi.Json.print (← answer words)).push 10)
    output.flush
  return 0
