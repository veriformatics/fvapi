import Fvapi.Store.Fixture
import Fvapi.Sys.Fixture
import Fvapi.Sys.Files.Types

/-! A store's directory as a fixture of the native test driver (V08, E-A67, E-A67b, E-A72): made
from an image before anything opens it, listed for an export. Outside the store's calls: paths, no
hook, no event, nothing synced; a failure throws and ends the run (V09). -/
namespace Fvapi.Store.NativeFixture

open Fvapi.Sys

private def pathOf (root : Files.RootPath) : System.FilePath :=
  System.FilePath.mk root.parent / root.name

/-- The root's name is taken, by a link that leads nowhere too. -/
def present (root : Files.RootPath) : IO Bool := do
  try
    let _ ← (pathOf root).symlinkMetadata
    return true
  catch
    | .noFileOrDirectory _ _ _ => return false
    | error => throw error

/-- A link Linux makes on no file system: a zero byte in its target, or more than 4,095 bytes. -/
private def impossible (node : FixtureNode) : Bool :=
  node.kind = .symlink && (4095 < node.bytes.size || node.bytes.toList.contains 0)

/-- `nodes` in a new root, each directory before what it holds. `false`: the host cannot hold a
link's target, known before anything is made or told by a file system with a lower limit. -/
def make (root : Files.RootPath) (nodes : List FixtureNode) : IO Bool := do
  if nodes.any impossible then return false
  let root := pathOf root
  IO.FS.createDir root
  for node in nodes do
    let path := root / node.path
    match node.kind with
    | .directory => IO.FS.createDir path
    | .regular => IO.FS.writeBinFile path node.bytes
    | .symlink =>
      let some target := String.fromUTF8? node.bytes | throw (IO.userError "link target")
      match ← Fixture.symlink target path.toString with
      | 0 => pure ()
      | 36 => return false -- ENAMETOOLONG
      | errno => throw (IO.userError s!"link: errno {errno}")
  return true

/-- The nodes under `parent`, siblings by name, a directory before what it holds; the bytes of a
regular file are left out. A name no fixture can have is passed over, as `imageFixture` does. The
state = the paths V08a has no node for, each with the diagnostic that ends an export of it. -/
private partial def below (root : System.FilePath) (parent : String) :
    StateT (List (String × String)) IO (List FixtureNode) := do
  let names := ((← (root / parent).readDir).map (·.fileName)).qsort (· < ·)
  let found ← names.toList.mapM fun name => do
    let path := if parent = "" then name else parent ++ "/" ++ name
    if ¬ fixturePath path then return []
    match (← (root / path).symlinkMetadata).type with
    | .file => return [⟨path, .regular, .empty⟩]
    | .symlink =>
      let target ← Fixture.readlink (root / path).toString
      if target.validateUTF8 then return [⟨path, .symlink, target⟩]
      modify ((path, "fixture_unrepresentable") :: ·)
      return []
    | .dir => return ⟨path, .directory, .empty⟩ :: (← below root path)
    | .other =>
      modify ((path, "diagnostic_transfer_failed") :: ·)
      return []
  return found.flatten

def list (root : Files.RootPath) : IO (List FixtureNode × List (String × String)) :=
  (below (pathOf root) "").run []

end Fvapi.Store.NativeFixture
