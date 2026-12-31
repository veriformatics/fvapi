import Fvapi.Hash.Sha256
import Fvapi.Store.Packed
import Fvapi.Sys.Files

/-! The files of a state beside its store, each by its SHA-256: the pieces of exports (contract
`docs/contracts/U8-bundles.md` C2), the certificates of checks (`docs/contracts/U10-check.md`
F2). -/
namespace Fvapi.Serve.Pieces

open Fvapi.Sys

def name : String := "pieces"
def certificates : String := "certificates"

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

/-- The bytes of an open file, up to one more than `most`: so a longer one shows. -/
private def upTo (file most : Nat) : Act ByteArray := do
  let mut bytes := ByteArray.empty
  repeat
    let .bytes more ← ask (.read file (most + 1 - bytes.size)) | throw "io"
    if more.isEmpty then break
    bytes := Store.joined bytes more
    if most < bytes.size then break
  return bytes

/-- The bytes of a file of this kind that has so many, or `most` where nobody has said; else the
word for what is wrong with it. Whether they are the ones of that name is not looked at here. -/
def read (state kind sha256 : String) (size : Option Nat) (most : Nat := 16777216) :
    IO (Except String ByteArray) := do
  let act : Act ByteArray := do
    let mut folder ← opened (.openParent state)
    for next in [kind, (sha256.take 2).toString] do
      folder ← opened (.openAt folder next .directory)
    let file ← opened (.openAt folder (sha256.drop 2).toString .read)
    let .facts facts ← ask (.stat file) | throw "io"
    if facts.kind ≠ .regular then throw "kind"
    if size.any (· ≠ facts.size) ∨ most < facts.size then throw "size"
    let bytes ← upTo file most
    if bytes.size ≠ facts.size then throw "size"
    return bytes
  return (← act.run ∅).1

/-- 17: something of this name is there already. -/
private def unless17 (call : Files.Call) : Act Bool := do
  let (reply, table) ← Files.perform (← get) call
  set table
  match reply with
  | some (.errno 17) => return false
  | some (.errno _) | none => throw "io"
  | some _ => return true

/-- A new file under its name, all of it + its place on disk before this returns; one that is there
already has to have these very bytes. A word for what went wrong. -/
def put (state kind sha256 : String) (bytes : ByteArray) : IO (Option String) := do
  let act : Act Unit := do
    let mut folder ← opened (.openParent state)
    for next in [kind, (sha256.take 2).toString] do
      if ← unless17 (.makeDirectory folder next) then discard <| ask (.sync folder)
      folder ← opened (.openAt folder next .directory)
    let name := (sha256.drop 2).toString
    let .bytes drawn ← ask (.random 16) | throw "io"
    let temporary := "new-" ++ Hash.hex drawn
    let file ← opened (.createFile folder temporary)
    let mut rest := bytes
    while !rest.isEmpty do
      let .wrote count ← ask (.write file (rest.extract 0 1048576)) | throw "io"
      if count = 0 then throw "io"
      rest := rest.extract count rest.size
    discard <| ask (.sync file)
    unless ← unless17 (.renameNew folder temporary name) do
      discard <| ask (.unlink folder temporary)
      let there ← opened (.openAt folder name .read)
      if (← upTo there bytes.size) ≠ bytes then throw "damaged"
    discard <| ask (.sync folder)
  match (← act.run ∅).1 with
  | .ok () => return none
  | .error why => return some why

end Fvapi.Serve.Pieces
