import Fvapi.Store.Packed
import Fvapi.Sys.Files

/-! The files of a state beside its store: the pieces of exports, each by its SHA-256 (contract
`docs/contracts/U8-bundles.md` C2). -/
namespace Fvapi.Serve.Pieces

open Fvapi.Sys

def name : String := "pieces"

private abbrev Act := ExceptT String (StateT Files.Table IO)

/-- 2: not there; 20, 40: something else than a directory or a file is there, a link too. -/
private def ask (call : Files.Call) : Act Files.Reply := do
  let (reply, table) ← Files.perform (← get) call
  set table
  match reply with
  | some (.errno 2) => throw "missing"
  | some (.errno 20) | some (.errno 40) => throw "kind"
  | some (.errno _) | none => throw "io"
  | some reply => return reply

private def opened (call : Files.Call) : Act Nat := do
  let .opened number ← ask call | throw "io"
  return number

/-- The bytes of a piece that has so many; else the word for what is wrong with it. Whether they are
the ones of that name is not looked at here. -/
def read (state sha256 : String) (size : Nat) : IO (Except String ByteArray) := do
  let act : Act ByteArray := do
    let mut folder ← opened (.openParent state)
    for next in [name, (sha256.take 2).toString] do
      folder ← opened (.openAt folder next .directory)
    let file ← opened (.openAt folder (sha256.drop 2).toString .read)
    let .facts facts ← ask (.stat file) | throw "io"
    if facts.kind ≠ .regular then throw "kind"
    if facts.size ≠ size then throw "size"
    let mut bytes := ByteArray.empty
    repeat
      let .bytes more ← ask (.read file (size + 1 - bytes.size)) | throw "io"
      if more.isEmpty then break
      bytes := Store.joined bytes more
      if size < bytes.size then break
    if bytes.size ≠ size then throw "size"
    return bytes
  return (← act.run ∅).1

end Fvapi.Serve.Pieces
