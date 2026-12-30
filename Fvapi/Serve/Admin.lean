import Fvapi.Serve.KeyFile
import Fvapi.Store.Draw
import Fvapi.Store.Profile

/-! `fvapi admin init` + `fvapi admin key replace` (contract `docs/contracts/U7-server.md` A3): the
state of a service, on its machine. -/
namespace Fvapi.Serve.Admin

open Fvapi.Json Fvapi.Store Fvapi.Sys

structure Options where
  state : String
  /-- Where the key goes; standard output without one. -/
  output : Option String := none
  json : Bool

/-- What a command came to. -/
inductive End where
  /-- Nothing has changed. -/
  | kept (why : String)
  /-- The state has a new key. `unsure`: a loss of power now may bring the old state back. -/
  | made (key : Key) (unsure : Option String)

/-! ## What is random -/

/-- So many lowercase hex digits of the kernel's random bytes. -/
private def digits (count : Nat) : IO String := do
  let mut text := ""
  while text.length < count do
    let some bytes ← Draw.all fun missing => return (← Files.perform ∅ (.random missing)).1
      | throw (IO.userError "the system gives no random bytes")
    text := text ++ Fvapi.Hash.hex bytes
  return .ofList (text.toList.take count)

/-- A key for the caller of this store. -/
private def keyFor (caller store : String) : IO (Key × Founder) := do
  let key : Key := ⟨← digits 12, ← digits 64⟩
  let created ← (← Engine.Outside.system).wall
  return (key, ⟨caller, store, key.id, Fvapi.Hash.hex (Fvapi.Hash.sha256 key.text.toByteArray),
    created⟩)

private def put (state : String) (made : Key × Founder) (fresh : Bool) : IO End := do
  let (key, founder) := made
  match ← KeyFile.put state key.id founder fresh with
  | .kept why => return .kept why
  | .unsure why => return .made key (some why)
  | .done => return .made key none

/-! ## The commands -/

/-- A directory of its own, nobody else's to read. -/
private def makeState (state : String) : IO (Option String) := do
  if ← System.FilePath.isDir state then return none
  let some root := Files.RootPath.ofString? state | return some s!"no such directory: {state}"
  let (some (.opened folder), table) ← Files.perform ∅ (.openParent root.parent)
    | return some s!"no such directory: {root.parent}"
  let (some .done, table) ← Files.perform table (.makeDirectory folder root.name)
    | return some s!"cannot make {state}"
  let (some .done, _) ← Files.perform table (.sync folder)
    | return some s!"cannot sync {root.parent}"
  return none

/-- The stores of a state that has none, or whose key file is lost. -/
private def stores (state : String) : IO (List String) := do
  let mut found := []
  for entry in ← System.FilePath.readDir state do
    if Hex 32 entry.fileName ∧ (← (entry.path / "CURRENT").pathExists) then
      found := entry.path.toString :: found
  return found

private def init (state : String) : IO End := do
  if let some why ← makeState state then return .kept why
  if ← (System.FilePath.mk state / KeyFile.name).pathExists then
    return .kept s!"{state}/{KeyFile.name} is there already: this state has its key"
  if let one :: _ ← stores state then
    return .kept (s!"{one} is a store whose key file is lost: bring {KeyFile.name} back, " ++
      "or move the store away")
  let caller ← digits 32
  let store ← digits 32
  let some root := Files.RootPath.ofString? s!"{state}/{store}" | return .kept "no store there"
  let said (error : Value) := String.fromUTF8! (print error)
  let outcome : IO End := do
    match ← Engine.init (Engine.Settings.service root) store caller (← Engine.Outside.system) with
    | .error error => return .kept s!"cannot make a store: {said error}"
    | .ok engine =>
      if let some error ← engine.close then return .kept s!"cannot close the store: {said error}"
      put state (← keyFor caller store) (fresh := true)
  let outcome ← try outcome catch error => pure (.kept (toString error))
  -- A store that nobody has a key for would bar the next one.
  if outcome matches .kept _ then discard (IO.FS.removeDirAll s!"{state}/{store}").toBaseIO
  return outcome

private def replace (state : String) : IO End := do
  let some old := (← KeyFile.read state).bind Founder.read
    | return .kept s!"{state}/{KeyFile.name} is no key file"
  put state (← keyFor old.caller old.store) (fresh := false)

/-! ## What is told -/

private def out (bytes : ByteArray) : IO Unit := do
  let stream ← IO.getStdout
  stream.write bytes
  stream.flush

private def keyText (key : Key) : String := String.fromUTF8! key.text.toByteArray

private def handOver (writer : Fsync.Writer) (key : Key) : IO (Option String) := do
  let act : ExceptT Fsync.SysError IO Unit := do
    ExceptT.mk (writer.write (keyText key ++ "\n").toUTF8)
    ExceptT.mk writer.sync
    ExceptT.mk writer.close
  match ← act.run with
  | .ok _ => return none
  | .error error => return some (KeyFile.explained error)

/-- A failure: an object on standard output, or a line on standard error. -/
private def fail (json : Bool) (code : UInt32) (word why : String)
    (more : List (String × Value) := []) : IO UInt32 := do
  if json then
    out ((print (.object ([("detail", .str why), ("error", .str word)] ++ more))).push 10)
  else IO.eprintln s!"fvapi: admin: {why}"
  return code

/-- The key goes to one place alone, made before anything else changes. -/
private def perform (options : Options) (act : IO End) : IO UInt32 := do
  let writer ← match options.output with
    | none => pure none
    | some path => match Fsync.Path.ofString? path with
      | none => return ← fail options.json 2 "usage" s!"no such file: {path}"
      | some path => match ← Fsync.Writer.create path KeyFile.owned with
        | .error error => return ← fail options.json 2 "usage" (KeyFile.explained error)
        | .ok writer => pure (some writer)
  let unmake : IO Unit := do
    if let some path := options.output then discard (IO.FS.removeFile path).toBaseIO
  let outcome ← try act catch error => pure (.kept (toString error))
  match outcome with
  | .kept why => unmake; fail options.json 5 "internal" s!"nothing has changed: {why}"
  | .made key unsure =>
    let id := ("id", Value.str key.id)
    let untold (why : String) :=
      s!"the key is a new one, but it could not be told ({why}): run admin key replace"
    let shown ← match writer with
      | some writer =>
        if let some why ← handOver writer key then
          return ← fail options.json 5 "internal" (untold why) [id]
        pure [id]
      | none => pure [id, ("key", Value.str (keyText key))]
    let told : IO UInt32 := do
      if let some why := unsure then
        let why := "the key is a new one, but a loss of power now may bring the old state back: " ++
          why
        if ¬options.json ∧ writer.isNone then out (keyText key ++ "\n").toUTF8
        return ← fail options.json 5 "internal" why shown
      if options.json then out ((print (.object shown)).push 10)
      else if writer.isNone then out (keyText key ++ "\n").toUTF8
      return 0
    match ← told.toBaseIO with
    | .ok code => return code
    | .error error =>
      -- Standard output takes nothing: the object of a failure neither.
      fail false 5 "internal" (untold (toString error))

/-! ## The command line -/

def Options.read (json : Bool) : List String → Option Options
  | ["--state", state] => named state none
  | ["--state", state, "--output", output] => named state (some output)
  | ["--output", output, "--state", state] => named state (some output)
  | _ => none
where
  named (state : String) (output : Option String) : Option Options :=
    if (state :: output.toList).all fun text => text ≠ "" ∧ ¬text.startsWith "--" then
      some { state, output, json }
    else none

def usage : String :=
  "usage: fvapi admin init --state DIR [--output FILE]\n" ++
  "       fvapi admin key replace --state DIR [--output FILE]\n"

def run (json : Bool) (args : List String) : IO UInt32 := do
  let (command, rest) := match args with
    | "init" :: rest => (some init, rest)
    | "key" :: "replace" :: rest => (some replace, rest)
    | _ => (none, [])
  let some command := command | return ← wrong
  let some options := Options.read json rest | return ← wrong
  perform options (command options.state)
where
  wrong : IO UInt32 := do
    if json then return ← fail true 2 "usage" usage
    IO.eprint usage
    return 2

end Fvapi.Serve.Admin
