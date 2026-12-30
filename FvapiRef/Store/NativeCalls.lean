import Fvapi.Sys.Files.Types
import FvapiSpec.StoreNative

/-! The store's libc calls + answers in the words of the reviewed kernel text. -/
namespace FvapiRef.Store.NativeCalls

open Fvapi.Sys FvapiSpec.Store FvapiSpec.StoreNative

def kindOf : Files.Kind → NodeKind
  | .regular => .regular | .directory => .directory | .other => .symlink

def modeOf : Files.OpenMode → OpenMode
  | .directory => .directory | .read => .read | .lock => .lock

def callOf : Files.Call → Call
  | .openParent _ => .openParent
  | .openAt directory name mode => .openAt directory name (modeOf mode)
  | .createFile directory name => .createFile directory name
  | .makeDirectory directory name => .makeDirectory directory name
  | .stat file => .stat file
  | .read file count => .read file count
  | .write file bytes => .write file bytes.data.toList
  | .sync file => .sync file
  | .close file => .close file
  | .renameNew directory source target => .renameNew directory source target
  | .link directory source target => .link directory source target
  | .unlink directory name => .unlink directory name
  | .replace directory source target => .replace directory source target
  | .lock file => .lock file
  | .random count => .random count

def replyOf : Files.Reply → Reply
  | .done => .done
  | .opened file => .opened file
  | .facts facts => .facts ⟨kindOf facts.kind, facts.device, facts.size⟩
  | .wrote count => .wrote count
  | .bytes bytes => .bytes bytes.data.toList
  | .errno code => .errno code

end FvapiRef.Store.NativeCalls
