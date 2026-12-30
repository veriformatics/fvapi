import FvapiSpec.Store.Persistence

/-! The kernel beside the native store: what one libc call may answer + what it leaves on the disk
(tables Syscalls-v1 S00–S16, Crash-v1 K01–K04 + K11; contract `docs/contracts/U4B-native.md` § 4).

Trusted text: no theorem compares it with Linux. `tests/store/native/Conform.lean` steps every call
+ answer of a driver on a real directory through `after` and holds every call to `Legal`. The text
is wider than a healthy machine: an errno may come at any time, and a call that changes names or
bytes may have changed them although it answers one. It leaves out what the filesystem profile
excludes (K03): other writers of the store (they obey the lock), lying hardware, a directory that
folds names (here two names are one if their bytes are).

The disk = the reviewed `Persistence`: live inodes + names, and for each file and each directory the
versions a power loss may leave (`CrashImage`). Every change below = steps of the reviewed
`PersistenceStep` (claim `Effects`), one thing apart: `mkdir` decides here which inode is the
store's root (E-A75), there no step does. Its selector window stays unused: a power
loss picks one version per name, and every version since the first CURRENT binds it, so CURRENT is
old or new, never missing (K04's qualified assumption lies in that pick). -/
namespace FvapiSpec.StoreNative

open FvapiSpec.Store

inductive OpenMode where
  | directory | read | lock
  deriving Repr, DecidableEq

/-- One libc call. `directory`, `file` = open descriptors, names = one component each. `openParent`
alone goes by a path: the trusted parent of the store's root. -/
inductive Call where
  | openParent
  | openAt (directory : Nat) (name : String) (mode : OpenMode)
  | createFile (directory : Nat) (name : String)
  | makeDirectory (directory : Nat) (name : String)
  | stat (file : Nat)
  | read (file count : Nat)
  | write (file : Nat) (bytes : Bytes)
  | sync (file : Nat)
  | close (file : Nat)
  | renameNew (directory : Nat) (source target : String)
  | link (directory : Nat) (source target : String)
  | unlink (directory : Nat) (name : String)
  | replace (directory : Nat) (source target : String)
  | lock (file : Nat)
  | random (count : Nat)
  deriving Repr, DecidableEq

/-- What `fstat` tells; `size` means something for a regular file alone. `symlink` stands for every
node that is neither a regular file nor a directory. -/
structure Facts where
  kind : NodeKind
  device : Nat
  size : Nat
  deriving Repr, DecidableEq

inductive Reply where
  | done
  | opened (file : Nat)
  | facts (facts : Facts)
  | wrote (count : Nat)
  | bytes (bytes : Bytes)
  | errno (code : Nat)
  deriving Repr, DecidableEq

structure Descriptor where
  file : Nat
  inode : Nat
  position : Nat
  deriving Repr, DecidableEq

structure Kernel where
  disk : Persistence
  /-- This process's open descriptors. -/
  held : List Descriptor
  /-- The one that holds the store's lock. -/
  locked : Option Nat
  /-- No inode has had this number or a larger one, no name leads to one. -/
  next : Nat
  /-- No barrier has failed yet: after one, a later success proves nothing (S08). -/
  honest : Bool
  deriving Repr, DecidableEq

def Kernel.descriptor (k : Kernel) (file : Nat) : Option Descriptor :=
  k.held.find? fun held => held.file == file

/-- The live inode behind a descriptor. -/
def Kernel.node (k : Kernel) (file : Nat) : Option Inode :=
  (k.descriptor file).bind fun held => k.disk.live.inode held.inode

/-- The directory behind a descriptor. -/
def Kernel.folder (k : Kernel) (file : Nat) : Option Inode :=
  (k.node file).filter fun node => node.kind == .directory

def Kernel.kind (k : Kernel) (file : Nat) : Option NodeKind := (k.node file).map Inode.kind

/-- One path component: no separator, no step up or in place, no end of string. -/
def Component (name : String) : Prop :=
  name ≠ "" ∧ name ≠ "." ∧ name ≠ ".." ∧ '/' ∉ name.toList ∧ '\x00' ∉ name.toList

instance (name : String) : Decidable (Component name) := by
  unfold Component; infer_instance

/-! What a call leaves on the disk. -/

/-- One name bound or freed: live at once, on the disk one more version of its directory. -/
def bound (p : Persistence) (directory : Nat) (name : String) (inode : Option Nat) : Persistence :=
  let live := replaceBinding p.live directory name inode
  { p with
    live
    directories := p.directories.filter (fun window => window.directory != directory) ++
      (p.directories.filter fun window => window.directory == directory).map fun window =>
        { window with pending := window.pending ++
          [live.bindings.filter fun binding => binding.parent == directory] } }

/-- `source` becomes `target`. A power loss may leave both names, the old target or the new one. -/
def moved (p : Persistence) (directory : Nat) (source target : String) (inode : Nat) :
    Persistence :=
  bound (bound p directory target (some inode)) directory source none

/-- A new inode: nothing of it is safe yet. -/
def created (p : Persistence) (node : Inode) : Persistence :=
  { p with
    live := replaceInode p.live node
    files := p.files ++ [⟨node.id, none, [node]⟩]
    directories := p.directories ++
      if node.kind = .directory then [⟨node.id, [], []⟩] else [] }

def rewritten (p : Persistence) (node : Inode) : Persistence :=
  { p with
    live := replaceInode p.live node
    files := p.files.filter (fun window => window.inode != node.id) ++
      (p.files.filter fun window => window.inode == node.id).map fun window =>
        { window with pending := window.pending ++ [node] } }

/-- A barrier that succeeded covers a file's bytes, or a directory's names (+ that the directories
among them are directories, K01), never the bytes of the files it names. -/
def barrier (p : Persistence) (node : Inode) : Persistence :=
  if node.kind = .directory then { p with
    files := stabilizedDirectories p node.id
    directories := p.directories.filter (fun window => window.directory != node.id) ++
      [⟨node.id, p.live.bindings.filter (fun binding => binding.parent == node.id), []⟩] }
  else { p with
    files := p.files.filter (fun window => window.inode != node.id) ++ [⟨node.id, some node, []⟩] }

/-! The calls. -/

/-- A directory or an empty file with a new inode under `name`; a directory made in the root's
parent is the store's root. -/
def made (k : Kernel) (directory : Inode) (name : String) (kind : NodeKind) : Kernel :=
  let node : Inode := ⟨k.next, directory.device, kind, []⟩
  let disk := bound (created k.disk node) directory.id name (some node.id)
  { k with
    disk := if directory.id = k.disk.parent then { disk with root := node.id } else disk
    next := k.next + 1 }

/-- A new descriptor has a number no open one has. -/
def opened (k : Kernel) (file inode : Nat) : List Kernel :=
  if (k.descriptor file).isSome then [] else
  [{ k with held := k.held ++ [⟨file, inode, 0⟩] }]

def advanced (k : Kernel) (file count : Nat) : Kernel :=
  { k with held := k.held.map fun held =>
      if held.file = file then { held with position := held.position + count } else held }

/-- `bytes` in a regular file, from the descriptor's position on. -/
def put (k : Kernel) (file : Nat) (bytes : Bytes) : Option Kernel := do
  let held ← k.descriptor file
  let node ← k.node file
  if node.kind ≠ .regular then none else
  some { k with disk := rewritten k.disk { node with
    bytes := node.bytes.take held.position ++ bytes ++
      node.bytes.drop (held.position + bytes.length) } }

/-- `O_DIRECTORY` takes a directory alone, `O_RDWR` none; `O_NOFOLLOW` refuses a real symlink, other
special files may open: `fstat` tells. -/
def opens : OpenMode → NodeKind → Bool
  | .directory, kind => kind == .directory
  | .read, _ => true
  | .lock, kind => kind != .directory

/-- The change of a call that changes names, where its operands allow one. -/
def renamed (k : Kernel) : Call → Option Kernel
  | .makeDirectory directory name => do
    let folder ← k.folder directory
    if (k.disk.live.binding folder.id name).isSome then none else
    some (made k folder name .directory)
  | .createFile directory name => do
    let folder ← k.folder directory
    if (k.disk.live.binding folder.id name).isSome then none else
    some (made k folder name .regular)
  | .renameNew directory source target => do
    let folder ← k.folder directory
    let inode ← k.disk.live.binding folder.id source
    if (k.disk.live.binding folder.id target).isSome then none else
    some { k with disk := moved k.disk folder.id source target inode }
  | .link directory source target => do
    let folder ← k.folder directory
    let inode ← k.disk.live.binding folder.id source
    if (k.disk.live.binding folder.id target).isSome then none else
    some { k with disk := bound k.disk folder.id target (some inode) }
  | .unlink directory name => do
    let folder ← k.folder directory
    let _ ← k.disk.live.binding folder.id name
    some { k with disk := bound k.disk folder.id name none }
  -- Two names of one inode: `renameat` answers 0 + does nothing.
  | .replace directory source target => do
    let folder ← k.folder directory
    let inode ← k.disk.live.binding folder.id source
    if k.disk.live.binding folder.id target = some inode then some k else
    some { k with disk := moved k.disk folder.id source target inode }
  | _ => none

/-- Where the kernel + the disk may stand once `call` has answered `answer`. Empty = no kernel
answers that. -/
def after (k : Kernel) (call : Call) (answer : Reply) : List Kernel :=
  match call, answer with
  -- No error has the number 0.
  | _, .errno 0 => []
  -- A close gives the descriptor back whatever it answers, and the lock with it.
  | .close file, .done | .close file, .errno _ =>
    if (k.descriptor file).isNone then [] else
    [{ k with
      held := k.held.filter fun held => held.file != file
      locked := k.locked.filter fun holder => holder != file }]
  -- A failed barrier covers nothing; interrupted, it may still be asked again.
  | .sync _, .errno code => [{ k with honest := k.honest && code == 4 }]
  -- On a synchronous mount or ZFS `sync=always` a write ends in a barrier: that one may fail with
  -- bytes in the file already. The position moves with a count alone.
  | .write file bytes, .errno code => k :: (List.range bytes.length).filterMap fun count =>
    put { k with honest := k.honest && code == 4 } file (bytes.take (count + 1))
  | _, .errno _ => k :: (renamed k call).toList
  | .openParent, .opened file => opened k file k.disk.parent
  | .openAt directory name mode, .opened file =>
    match (k.folder directory).bind fun folder =>
        (k.disk.live.binding folder.id name).bind k.disk.live.inode with
    | some node => if opens mode node.kind then opened k file node.id else []
    | none => []
  | .createFile _ _, .opened file =>
    match renamed k call with
    | some next => opened next file k.next
    | none => []
  | .makeDirectory _ _, .done | .renameNew _ _ _, .done | .link _ _ _, .done
  | .unlink _ _, .done | .replace _ _ _, .done => (renamed k call).toList
  | .stat file, .facts facts =>
    match k.node file with
    | some node => if facts.kind = node.kind ∧ facts.device = node.device ∧
        (node.kind = .regular → facts.size = node.bytes.length) then [k] else []
    | none => []
  -- An end (no byte) may be told early; the bytes told are the file's next ones.
  | .read file count, .bytes bytes =>
    match k.descriptor file, k.node file with
    | some held, some node =>
      if node.kind = .regular ∧ bytes.length ≤ count ∧
          bytes = (node.bytes.drop held.position).take bytes.length then
        [advanced k file bytes.length] else []
    | _, _ => []
  | .write file bytes, .wrote count =>
    if k.kind file ≠ some .regular ∨ bytes.length < count then [] else
    if count = 0 then [k] else
    ((put k file (bytes.take count)).map fun k => advanced k file count).toList
  | .sync file, .done =>
    match k.node file with
    | some node => [if k.honest then { k with disk := barrier k.disk node } else k]
    | none => []
  | .lock file, .done =>
    if (k.descriptor file).isNone ∨ k.locked.any (fun holder => holder != file) then [] else
    [{ k with locked := some file }]
  | .random count, .bytes bytes => if bytes.length ≤ count then [k] else []
  | _, _ => []

/-- The reviewed persistence steps, any number, one after the other. -/
inductive Steps : Persistence → Persistence → Prop
  | refl {p : Persistence} : Steps p p
  | step {p q r : Persistence} : Steps p q → PersistenceStep q r → Steps p r

/-- They lead from one disk to the other, but for the inode that counts as the store's root. -/
def Did (p q : Persistence) : Prop := ∃ disk, Steps p disk ∧ q = { disk with root := q.root }

/-- The operands this text speaks about: bytes of regular files alone, one lock at a time. Outside
them a kernel may answer what `after` refuses, so a claim about every answer comes with the claim
that each call issued is one of these. -/
def Legal (k : Kernel) : Call → Prop
  | .openParent => True
  | .openAt directory name _ | .createFile directory name | .makeDirectory directory name
  | .unlink directory name => (k.folder directory).isSome ∧ Component name
  | .renameNew directory source target | .link directory source target
  | .replace directory source target => (k.folder directory).isSome ∧ Component source ∧
      Component target ∧ source ≠ target
  | .stat file | .close file => (k.kind file).isSome
  | .sync file => k.kind file = some .regular ∨ k.kind file = some .directory
  | .lock file => k.kind file = some .regular ∧ (k.locked = none ∨ k.locked = some file)
  | .read file count => k.kind file = some .regular ∧ 0 < count ∧ count ≤ 1073741824
  | .write file bytes => k.kind file = some .regular ∧ 0 < bytes.length ∧ bytes.length ≤ 1073741824
  | .random count => 0 < count ∧ count ≤ 16

/-- Of the answers `after` admits, those of a machine with working storage + room, its lock free:
every refusal is the image's, every read, write + draw moves on. -/
def Healthy (k : Kernel) : Call → Reply → Prop
  | .openAt directory name mode, .errno code =>
    match (k.folder directory).bind fun folder =>
        (k.disk.live.binding folder.id name).bind k.disk.live.inode with
    | none => code = 2
    | some node => match mode with
      | .directory => node.kind ≠ .directory ∧ (code = 20 ∨ code = 40)
      | .read => node.kind = .symlink
      | .lock => node.kind = .symlink ∨ node.kind = .directory ∧ code = 21
  | .createFile directory name, .errno code | .makeDirectory directory name, .errno code
  | .renameNew directory _ name, .errno code | .link directory _ name, .errno code =>
    code = 17 ∧ ∃ folder, k.folder directory = some folder ∧
      (k.disk.live.binding folder.id name).isSome
  | _, .errno _ => False
  | .read file _, .bytes bytes => bytes ≠ [] ∨ ∃ held node, k.descriptor file = some held ∧
      k.node file = some node ∧ node.bytes.length ≤ held.position
  | .write _ _, .wrote count => 0 < count
  | .random _, .bytes bytes => bytes ≠ []
  | _, _ => True

/-! Between runs. -/

/-- The process ends, killed or not: descriptors + lock go, the kernel keeps what it was told. -/
def ended (k : Kernel) : Kernel := { k with held := [], locked := none }

/-- A machine that starts with `image` on its disk: what it reads there is safe. `next` = past every
number the image mentions, a dangling name's included. -/
def started (parent root next : Nat) (image : Image) : Kernel where
  disk := {
    live := image
    files := image.inodes.map fun node => ⟨node.id, some node, []⟩
    directories := (image.inodes.filter fun node => node.kind == .directory).map fun node =>
      ⟨node.id, image.bindings.filter (fun binding => binding.parent == node.id), []⟩
    selector := ⟨false, none, none, false, false⟩
    root
    parent
    lock := 0 }
  held := []
  locked := none
  next
  honest := true

/-- A list is a disk if each number + each name in a directory is there once. -/
def Distinct (image : Image) : Prop :=
  (image.inodes.map Inode.id).Nodup ∧
    (image.bindings.map fun binding => (binding.parent, binding.name)).Nodup

/-- A power loss at `k`, then a start with one of the images the disk may hold. A lost inode's
number never comes back, since a name may still lead to it; a barrier that failed stays failed,
since no restart shows that the medium is well again (K08). -/
def PowerLoss (k next : Kernel) : Prop :=
  ∃ image, CrashImage k.disk image ∧ Distinct image ∧
    next = { started k.disk.parent k.disk.root k.next image with honest := k.honest }

/-! What a recovery owes: the reviewed `AllowedRecoveredState` over the record of all that was told.
An epoch of it starts at an acknowledged init or at a successful open, never at a failed one (E-A69,
E-A71). -/

/-- What the epochs before acknowledged stays; the state that the init or the open selected follows.
-/
def adoptedAt (a : Acknowledgments) (base : State) : Acknowledgments :=
  ⟨true, a.acknowledged ++ [base], some base, none⟩

/-- A batch's publication begins. A failed one stays: its CURRENT may be on the disk. -/
def begun (a : Acknowledgments) (next : State) : Acknowledgments := { a with inFlight := some next }

/-- Its root barrier has succeeded. -/
def durable (a : Acknowledgments) : Acknowledgments :=
  { a with lastDurableBarrier := a.inFlight.or a.lastDurableBarrier }

/-- The first success released for any member, a command without a ticket included, acknowledges the
whole batch. -/
def acknowledged (a : Acknowledgments) : Acknowledgments := match a.inFlight with
  | some next => { a with acknowledged := a.acknowledged ++ [next], inFlight := none }
  | none => a

end FvapiSpec.StoreNative
