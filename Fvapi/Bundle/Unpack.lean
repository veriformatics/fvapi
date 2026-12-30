import Fvapi.Bundle.Archive
import Fvapi.Bundle.Plan
import Fvapi.Hash.Sha256
import Fvapi.Sys.Files

/-! A content as files of a new directory (contract `docs/contracts/U8-bundles.md` D2). Each name is
looked up alone, below a handle that this run has opened: no text of a path ever reaches the kernel,
no link is followed. -/
namespace Fvapi.Bundle.Unpack

open Fvapi.Sys

/-- This run's descriptors, the directories that are open now (each lies in the one before it), +
what it has made: ways below the new directory's parent, the newest first. -/
private structure Site where
  table : Files.Table := ∅
  trail : List (String × Nat) := []
  files : List (List String) := []
  directories : List (List String) := []

private abbrev Act := ExceptT String (StateT Site IO)

private def tell (call : Files.Call) : Act (Option Files.Reply) := do
  let (reply, table) ← Files.perform (← get).table call
  modify ({ · with table })
  return reply

private def judged (doing what : String) : Option Files.Reply → Act Files.Reply
  | some (.errno 17) => throw s!"{what} is there already"
  | some (.errno number) => throw s!"cannot {doing} {what}: errno {number}"
  | some reply => return reply
  | none => throw s!"cannot {doing} {what}"

private def ask (doing what : String) (call : Files.Call) : Act Files.Reply := do
  judged doing what (← tell call)

private def opened (doing what : String) (call : Files.Call) : Act Nat := do
  let .opened number ← ask doing what call | throw s!"cannot {doing} {what}"
  return number

private def shared : List (String × Nat) → List String → Nat
  | (own, _) :: trail, name :: way => if own == name then shared trail way + 1 else 0
  | _, _ => 0

/-- The directory at `way` below `top`, entered name by name behind what is open of it. -/
private def enter (top : Nat) (way : List String) : Act Nat := do
  let trail := (← get).trail
  let kept := trail.take (shared trail way)
  modify ({ · with trail := kept })
  for (_, number) in trail.drop kept.length do discard (tell (.close number))
  let mut last := (kept.getLast?.map (·.2)).getD top
  for name in way.drop kept.length do
    last ← opened "open" name (.openAt last name .directory)
    modify fun site => { site with trail := site.trail ++ [(name, last)] }
  return last

private def pour (file : Nat) (name : String) (bytes : Bytes) : Act Unit := do
  let mut rest := bytes
  repeat
    if rest.isEmpty then break
    let .wrote count ← ask "write" name (.write file rest) | throw s!"cannot write {name}"
    if count = 0 then throw s!"cannot write {name}: no byte goes out"
    rest := rest.extract count rest.size

/-- Removes an empty directory; the answer names it if it stays. -/
private def away (path : String) : IO String := do
  match ← (IO.FS.removeDir path).toBaseIO with
  | .ok _ => return ""
  | .error _ => return s!"; {path} stays"

private def last (way : List String) : String := way.getLast?.getD ""

private def make (top : Nat) (step : Step) : Act Unit := do
  let above ← enter top step.way.dropLast
  match step with
  | .directory way =>
    discard (ask "make" (last way) (.makeDirectory above (last way)))
    modify fun site => { site with directories := way :: site.directories }
  | .file way bytes =>
    let file ← opened "make" (last way) (.createFile above (last way))
    modify fun site => { site with files := way :: site.files }
    try pour file (last way) bytes finally discard (ask "close" (last way) (.close file))

/-- The new directory gets its name in one step, over nothing. A file system without that call (NFS:
errno 22): an empty directory of that name first, which fails where anything is, then the plain
rename, which takes the place of an empty directory alone. -/
private def settle (folder : Nat) (temporary name path : String) : Act Unit := do
  match ← tell (.renameNew folder temporary name) with
  | some (.errno 22) =>
    discard (ask "make" path (.makeDirectory folder name))
    try discard (ask "name" path (.replace folder temporary name))
    catch why => throw (why ++ (← away path))
  | reply => discard (judged "name" path reply)

/-- Takes away what this run has made, as far as it can; the answer names what stays: the outermost
directory goes last + only where all below it went, so the last word says all. -/
private def undo (folder : Nat) (parent : String) : StateT Site IO String := do
  for way in (← get).files do
    discard (do discard (tell (.unlink (← enter folder way.dropLast) (last way))) : Act Unit).run
  let mut stays := ""
  for way in (← get).directories do
    stays ← away ("/".intercalate (parent :: way))
  return stays

private def under (name : String) : Step → Step
  | .directory way => .directory (name :: way)
  | .file way bytes => .file (name :: way) bytes

/-- `path` becomes a directory with exactly these files, whole or not at all; else why not. -/
def run (content : Content) (path : String) : IO (Except String Unit) := do
  let .ok () := Archive.ruled content | return .error "these files make no archive"
  let some place := Files.RootPath.ofString? path
    | return .error s!"no new directory can have the path {path}"
  let act : Act Unit := do
    let folder ← opened "open" place.parent (.openParent place.parent)
    let .bytes mark ← ask "draw" "a name" (.random 8) | throw "cannot draw a name"
    let temporary := s!"fvapi-unpack-{Hash.hex mark}"
    try
      for step in .directory [temporary] :: (plan content).map (under temporary) do
        make folder step
      settle folder temporary place.name path
    catch why =>
      throw (why ++ (← undo folder place.parent))
  return (← act.run {}).1

end Fvapi.Bundle.Unpack
