import Fvapi.Store.Allocation
import Fvapi.Store.DevProtocol
import Fvapi.Store.DevRender
import Fvapi.Store.Native

namespace Fvapi.Store.Dev

open Fvapi.Json

private def emit (value : Value) : IO Unit :=
  IO.println (String.fromUTF8! (Fvapi.Json.print value))

private def codecResult : Except ReadError Value → Value
  | .ok payload => .object [("ok", payload)]
  | .error error => .object [("error", DevRender.readError error)]

private inductive CodecCommand where
  | record (kind : Kind) (reference : Option AnyRecordRef)
  | current
  | blob (reference : BlobRef)

private def codecCommand : List String → Option CodecCommand
  | ["record", name] => (kindOfName name).map fun kind => .record kind none
  | ["record", name, "--ref", hash, size] => do
    let kind ← kindOfName name
    let size ← DevProtocol.decimal size
    let reference : AnyRecordRef := ⟨kind, ⟨hash⟩, size⟩
    if reference.Valid then return .record kind (some reference) else none
  | ["current"] => some .current
  | ["blob", hash, size] => do
    let size ← DevProtocol.decimal size
    let reference : BlobRef := ⟨⟨hash⟩, size⟩
    if reference.Valid then return .blob reference else none
  | _ => none

private def codec (command : CodecCommand) : IO UInt32 := do
  let bytes ← (← IO.getStdin).readBinToEnd
  let result := match command with
    | .record kind none => decodeRecord kind bytes
    | .record _ (some reference) =>
      (readObject sha256 (.record reference) (.bytes bytes)).bind fun value =>
        match value with
        | .record _ payload => .ok payload
        | .blob _ => .error (.corrupt .graph)
    | .current => decodeCurrent bytes
    | .blob reference =>
      (readObject sha256 (.blob reference) (.bytes bytes)).bind fun value =>
        match value with
        | .blob bytes => .ok (.object [("bytes", .int bytes.size),
            ("sha256", .str (sha256 bytes).hex)])
        | .record _ _ => .error (.corrupt .graph)
  emit (codecResult result)
  return 0

private def backendOptions : List String → Option DevRuntime.Backend
  | ["--backend", "pure"] => some .pure
  | ["--backend", "model"] => some .model
  | ["--backend", "native", "--root", root]
  | ["--root", root, "--backend", "native"] => (Fvapi.Sys.Files.RootPath.ofString? root).map .native
  | _ => none

def usage : String :=
  "usage: fvapi dev store codec record KIND [--ref SHA256 N]\n" ++
  "       fvapi dev store codec current\n" ++
  "       fvapi dev store codec blob SHA256 N\n" ++
  "       fvapi dev store run --backend pure|model|native [--root PATH]\n"

/-- Decided outcomes exit0, transport misuse exits2, and missing runtime capabilities exit70. -/
def run (args : List String) : IO UInt32 := do
  try
    match args with
    | "codec" :: args =>
      let some command := codecCommand args | IO.eprint usage; return 2
      codec command
    | "run" :: args =>
      let some backend := backendOptions args | IO.eprint usage; return 2
      match backend with
      | .native root =>
        let some setting ← DevRuntime.Native.Setting.read root |
          IO.eprintln "store: invalid_cut"; return 2
        DevRuntime.Native.run setting
      | backend => DevRuntime.run backend
    | _ => IO.eprint usage; return 2
  catch _ =>
    IO.eprintln "store: runtime_failure"
    return 70

end Fvapi.Store.Dev
