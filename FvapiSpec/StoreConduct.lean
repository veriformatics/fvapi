import FvapiSpec.StoreNative

/-! How the store goes about its files (contract `docs/contracts/U4B-native.md` § 4, N4, O5, O8):
what holds as it issues a call, whatever the call answers. Beside `Legal` (what the kernel text
speaks about) this is the store's own discipline: which names it touches, when it holds its lock,
what a file has behind it before it gets a name that stays. -/
namespace FvapiSpec.StoreNative

open FvapiSpec.Store

/-- Names of files that are not finished; every other name is there to stay. -/
def Temporary (name : String) : Prop := ∃ id, name = ".fvapi-tmp-" ++ id

/-- The descriptor of the trusted directory that the store lies in. -/
def Beside (k : Kernel) (directory : Nat) : Prop :=
  ∃ folder, k.folder directory = some folder ∧ folder.id = k.disk.parent

/-- The descriptor of the store's own directory. -/
def Top (k : Kernel) (directory : Nat) : Prop :=
  ∃ folder, k.folder directory = some folder ∧ folder.id = k.disk.root ∧ folder.id ≠ k.disk.parent

/-- The descriptor of a directory other than the trusted parent, on the store's device: its own or
one below it, since `openParent` + `openAt` alone give descriptors of directories + the store opens
no name of the parent but its own (`Proper`). -/
def Inner (k : Kernel) (directory : Nat) : Prop :=
  ∃ folder top, k.folder directory = some folder ∧ k.disk.live.inode k.disk.root = some top ∧
    folder.id ≠ k.disk.parent ∧ folder.device = top.device

/-- The descriptor of the file that the store's directory names LOCK. -/
def Latch (k : Kernel) (file : Nat) : Prop :=
  ∃ node, k.node file = some node ∧ k.disk.live.binding k.disk.root "LOCK" = some node.id

/-- The store's lock is held. -/
def Guarded (k : Kernel) : Prop := ∃ file, k.locked = some file ∧ Latch k file

/-- The file under this name is written + closed; while no barrier has failed, no power loss changes
it any more. -/
def Finished (k : Kernel) (directory : Nat) (name : String) : Prop :=
  ∀ folder inode, k.folder directory = some folder →
    k.disk.live.binding folder.id name = some inode →
      (∀ held ∈ k.held, held.inode ≠ inode) ∧
        (k.honest = true → ∃ node, k.disk.live.inode inode = some node ∧
          ⟨inode, some node, []⟩ ∈ k.disk.files)

/-- What holds as the store issues a call; `name` = its own in the trusted parent. -/
def Proper (name : String) (k : Kernel) : Call → Prop
  -- The parent is opened by its path while nothing else is open.
  | .openParent => k.held = []
  -- In the parent the store opens + makes its own directory, no other name.
  | .openAt directory child .directory => Inner k directory ∨ Beside k directory ∧ child = name
  | .openAt directory child .lock => Top k directory ∧ child = "LOCK"
  -- A file that is not finished has its writer's descriptor alone: that one brings its bytes to the
  -- disk (S07, S08).
  | .openAt directory child .read => Inner k directory ∧ Guarded k ∧ ¬ Temporary child
  -- Before an init holds the lock it makes these two + sees to it that the lock's file is there.
  | .makeDirectory directory child =>
      Beside k directory ∧ child = name ∧ k.locked = none ∨
        Inner k directory ∧ Guarded k ∧ ¬ Temporary child ∧ child ≠ "CURRENT"
  | .createFile directory child =>
      Top k directory ∧ child = "LOCK" ∧ k.locked = none ∨
        Inner k directory ∧ Guarded k ∧ Temporary child
  | .sync file => Guarded k ∨ Latch k file
  | .lock file => Latch k file
  | .stat _ | .random _ => True
  | .read file _ => Guarded k ∧ ∃ node top, k.node file = some node ∧
      k.disk.live.inode k.disk.root = some top ∧ node.device = top.device
  -- Bytes go to a file that has no name to stay, names to stay to a file that is finished.
  | .write file _ => Guarded k ∧ ∀ node directory child, k.node file = some node →
      k.disk.live.binding directory child = some node.id → Temporary child
  | .renameNew directory source target | .link directory source target => Inner k directory ∧
      Guarded k ∧ Temporary source ∧ ¬ Temporary target ∧ Finished k directory source
  | .replace directory source target => Top k directory ∧ Guarded k ∧ Temporary source ∧
      target = "CURRENT" ∧ Finished k directory source
  -- No other name ever goes.
  | .unlink directory child => Inner k directory ∧ Guarded k ∧ Temporary child
  -- The lock goes last.
  | .close file => k.locked = some file → ∀ held ∈ k.held, held.file = file

/-- The files that a process writes to, those that it renames + those whose names it takes away are
its own: none of what it `found` as it started. -/
def Mine (found : Image) (k : Kernel) : Call → Prop
  | .write file _ => ∀ node, k.node file = some node → found.inode node.id = none
  | .renameNew directory name _ | .link directory name _ | .replace directory name _
  | .unlink directory name => ∀ folder inode, k.folder directory = some folder →
      k.disk.live.binding folder.id name = some inode → found.inode inode = none
  | _ => True

/-- The call gives a file the name CURRENT: from it on a power loss may leave what that one selects.
-/
def selects : Call → Bool
  | .renameNew _ _ target | .link _ _ target | .replace _ _ target => target == "CURRENT"
  | _ => false

/-- The call changes a name or a byte. -/
def changes : Call → Bool
  | .makeDirectory _ _ | .createFile _ _ | .write _ _ | .renameNew _ _ _ | .link _ _ _
  | .unlink _ _ | .replace _ _ _ => true
  | _ => false

/-- An answer that no run survives: an error that asking again does not mend (`EINTR`, where the
store does ask again) + that is no name taken by another file (`EEXIST`); a write that takes
nothing. A draw that fails is the evaluation's own to judge. -/
def fatal : Call → Reply → Bool
  | .random _, _ => false
  | .write _ _, .wrote count => count == 0
  | .makeDirectory _ _, .errno code | .renameNew _ _ _, .errno code | .link _ _ _, .errno code =>
    code != 17
  | .createFile _ _, .errno code => code != 4 && code != 17
  | .unlink _ _, .errno _ | .replace _ _ _, .errno _ | .close _, .errno _ => true
  | _, .errno code => code != 4
  | _, _ => false

/-- The answer says that the call has done what it was issued for. Facts + bytes say what is there:
whether the store can go on with that is its own judgment. -/
def served : Reply → Bool
  | .done | .opened _ => true
  | .wrote count => count != 0
  | .facts _ | .bytes _ | .errno _ => false

end FvapiSpec.StoreNative
