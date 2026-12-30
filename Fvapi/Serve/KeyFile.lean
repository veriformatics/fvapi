import Fvapi.Serve.Core
import Fvapi.Sys.Files
import Fvapi.Sys.Fsync

/-! The key file of a state (contract `docs/contracts/U7-server.md` A2–A4): read anew each time, put
in place as a whole or not at all. -/
namespace Fvapi.Serve.KeyFile

open Fvapi.Sys

def name : String := "keys.json"

/-- What is there now; `none`: nothing that can be read, or more than the 512 bytes that a key file
has at most. -/
def read (state : String) : IO (Option ByteArray) := do
  let (some (.opened folder), table) ← Files.perform ∅ (.openParent state) | return none
  let (some (.opened file), table) ← Files.perform table (.openAt folder name .read) | return none
  let mut table := table
  let mut text := ByteArray.empty
  repeat
    if 512 < text.size then return none
    let (answer, next) ← Files.perform table (.read file (513 - text.size))
    table := next
    let some (.bytes piece) := answer | return none
    if piece.isEmpty then return some text
    text := text ++ piece
  return none

/-- What became of a new one. -/
inductive Put where
  /-- Nothing has changed. -/
  | kept (why : String)
  /-- It is in place, but a loss of power now may bring back what was there before. -/
  | unsure (why : String)
  | done

private def cause : Fsync.Cause → String
  | .errno number => s!"errno {number}"
  | .retryExhausted => "interrupted again and again"
  | .noProgress => "no byte goes out"
  | .alreadyClosed => "closed"

private def step : Fsync.Op → String
  | .create => "make" | .write => "write" | .sync => "sync" | .close => "close"
  | .openDir => "open" | .syncDir => "sync" | .closeDir => "close"

def explained (error : Fsync.SysError) : String :=
  s!"cannot {step error.op} {error.path}: {cause error.cause}"

/-- Nobody but its owner reads or writes it. -/
def owned : Fsync.Mode := ⟨0o600, by decide⟩

/-- Under the file's name in one step, over what has it; `fresh`: only where nothing has it. -/
private def give (state temporary : String) (fresh : Bool) : IO (Option String) := do
  let (some (.opened folder), table) ← Files.perform ∅ (.openParent state)
    | return some s!"cannot open {state}"
  let call := if fresh then Files.Call.renameNew folder temporary name
    else .replace folder temporary name
  match (← Files.perform table call).1 with
  | some .done => return none
  | some (.errno 17) => return some s!"{state}/{name} is there already"
  | some (.errno number) => return some s!"cannot name {state}/{name}: errno {number}"
  | _ => return some s!"cannot name {state}/{name}"

/-- Written beside it as `mark` says, synced, then named. -/
def put (state mark : String) (founder : Founder) (fresh : Bool) : IO Put := do
  let temporary := s!"{name}.{mark}"
  let (some home, some beside) :=
    (Fsync.Path.ofString? state, Fsync.Path.ofString? s!"{state}/{temporary}")
    | return .kept "a path has no byte 0"
  let kept (why : String) : IO Put := do
    discard (IO.FS.removeFile beside.toString).toBaseIO
    return .kept why
  let writer ← match ← Fsync.Writer.create beside owned with
    | .error error => return .kept (explained error)
    | .ok writer => pure writer
  let written : ExceptT Fsync.SysError IO Unit := do
    ExceptT.mk (writer.write founder.text)
    ExceptT.mk writer.sync
    ExceptT.mk writer.close
  if let .error error ← written.run then return ← kept (explained error)
  if let some why ← give state temporary fresh then return ← kept why
  match ← Fsync.syncDir home with
  | .error error => return .unsure (explained error)
  | .ok _ => return .done

end Fvapi.Serve.KeyFile
