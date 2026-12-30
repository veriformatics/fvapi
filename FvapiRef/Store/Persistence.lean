import Fvapi.Store.Persistence

namespace Fvapi.Store

def replaceInode (i : Image) (node : Inode) : Image :=
  { i with inodes := i.inodes.filter (fun old => old.id != node.id) ++ [node] }

def replaceBinding (i : Image) (parent : Nat) (name : String) (inode : Option Nat) : Image :=
  { i with bindings := i.bindings.filter (fun old => !(old.parent == parent && old.name == name)) ++
      inode.toList.map (fun id => ⟨parent, name, id⟩) }

/-- Unsynced whole/partial/zero-filled bytes, including enlarged final-size torn files. -/
def Torn (images : List Inode) (node : Inode) : Prop :=
  ∃ shape ∈ images, node.id = shape.id ∧ node.device = shape.device ∧ node.kind = shape.kind ∧
    node.bytes.size ≤ shape.bytes.size ∧
    ∀ (index : Nat) (byte : UInt8), byteAt? node.bytes index = some byte →
      byte = 0 ∨ ∃ source ∈ images, byteAt? source.bytes index = some byte

def FileCrashChoice (window : FileWindow) (node : Option Inode) : Prop :=
  if window.pending = [] then node = window.stable
  else (window.stable = none ∧ node = none) ∨
    ∃ selected, node = some selected ∧ Torn window.Values selected

/-- Directory persistence is per binding, not a recursive payload barrier. -/
def DirectoryCrashChoice (window : DirectoryWindow) (image : Image) : Prop :=
  let versions := window.stable :: window.pending
  ∀ name : String,
    ∃ version ∈ versions,
      image.binding window.directory name =
        (version.find? (fun b => b.name == name)).map Binding.inode

def SelectorCrashChoice (window : SelectorWindow) (root : Nat) (image : Image) : Prop :=
  if window.initialized = false then True
  else if window.rootBarrier = true then
    ∃ selected, (window.replacement.or window.durable) = some selected ∧
      image.binding root "CURRENT" = some selected.inode
  else if window.renamed = true then
    (∃ old, window.durable = some old ∧ image.binding root "CURRENT" = some old.inode) ∨
    (∃ new, window.replacement = some new ∧ image.binding root "CURRENT" = some new.inode)
  else ∃ selected, window.durable = some selected ∧
    image.binding root "CURRENT" = some selected.inode

/-- Every possible crash image is quantified; recovery refusal is not a persistence choice. -/
def CrashImage (p : Persistence) (image : Image) : Prop :=
  (∀ window ∈ p.files, FileCrashChoice window (image.inode window.inode)) ∧
  (∀ node ∈ image.inodes, ∃ window ∈ p.files, window.inode = node.id) ∧
  (∀ window ∈ p.directories, DirectoryCrashChoice window image) ∧
  (∀ binding ∈ image.bindings, ∃ window ∈ p.directories,
    window.directory = binding.parent) ∧
  SelectorCrashChoice p.selector p.root image

/-- A directory barrier preserves named directory inode identity/type, not child file data. -/
def stabilizedDirectories (p : Persistence) (directory : Nat) : List FileWindow :=
  p.files.map fun window =>
    match p.live.inode window.inode with
    | some node =>
        if node.kind == .directory && (node.id == directory ||
          p.live.bindings.any (fun binding =>
            binding.parent == directory && binding.inode == node.id)) then
          ⟨node.id, some node, []⟩
        else window
    | none => window

private def directoryWindow (p : Persistence) (directory : Nat) : Option DirectoryWindow :=
  p.directories.find? fun window => window.directory == directory

private def sealedDirectory (p : Persistence) (directory : Nat) : Bool :=
  (directoryWindow p directory).any fun window => window.pending.isEmpty

/-- Independent persistence machine: a completed barrier seals only that resource's window. -/
def step (p : Persistence) (op : PersistenceOp) : Except Error Persistence := do
  match op with
  | .mutate node =>
    let old ← require (p.files.find? fun window => window.inode == node.id)
    return { p with
      live := replaceInode p.live node
      files := p.files.filter (fun window => window.inode != node.id) ++
        [{ old with pending := old.pending ++ [node] }] }
  | .create node =>
    if (p.live.inode node.id).isSome ∨ p.files.any (fun window => window.inode == node.id) then
      throw .invalid
    return { p with
      live := replaceInode p.live node
      files := p.files ++ [⟨node.id, none, [node]⟩] }
  | .syncFile inode =>
    let node ← require (p.live.inode inode)
    if ¬ p.files.any (fun window => window.inode == inode) then throw .invalid
    return { p with files := p.files.filter (fun window => window.inode != inode) ++
      [⟨inode, some node, []⟩] }
  | .namespace parent name inode =>
    let window ← require (directoryWindow p parent)
    if parent = p.root ∧ name = "CURRENT" ∧ p.selector.initialized = true then throw .invalid
    let live := replaceBinding p.live parent name inode
    return { p with
      live := live
      directories := p.directories.filter (fun window => window.directory != parent) ++
        [{ window with pending := window.pending ++
          [live.bindings.filter fun binding => binding.parent == parent] }] }
  | .syncDirectory directory =>
    let _ ← require (directoryWindow p directory)
    return { p with
      files := stabilizedDirectories p directory
      directories := p.directories.filter (fun window => window.directory != directory) ++
        [⟨directory, p.live.bindings.filter (fun binding => binding.parent == directory), []⟩] }
  | .createDirectory directory =>
    if p.directories.any (fun window => window.directory == directory) then throw .invalid
    return { p with directories := p.directories ++ [⟨directory, [], []⟩] }
  | .replaceCurrent selected temporary =>
    if p.selector.initialized ≠ true ∨ p.selector.replacement.isSome ∨ temporary = "CURRENT" ∨
        p.live.binding p.root temporary ≠ some selected.inode then throw .invalid
    let window ← require (directoryWindow p p.root)
    let live := replaceBinding (replaceBinding p.live p.root temporary none)
      p.root "CURRENT" (some selected.inode)
    return { p with
      live := live
      directories := p.directories.filter (fun window => window.directory != p.root) ++
        [{ window with pending := window.pending ++
          [live.bindings.filter fun binding => binding.parent == p.root] }]
      selector := { p.selector with
        replacement := some selected
        renamed := true
        rootBarrier := false } }
  | .sealRoot =>
    if ¬ sealedDirectory p p.root then throw .invalid
    return { p with selector := ⟨p.selector.initialized,
      p.selector.replacement.or p.selector.durable, none, false, true⟩ }
  | .initialize selected =>
    if p.selector.initialized ≠ false ∨ p.live.binding p.root "CURRENT" ≠ some selected.inode ∨
        ¬ sealedDirectory p p.root ∨ ¬ sealedDirectory p p.parent then throw .invalid
    return { p with selector := ⟨true, some selected, none, false, true⟩ }
  | .adopt selected =>
    if p.selector.initialized ≠ true ∨ p.live.binding p.root "CURRENT" ≠ some selected.inode ∨
        ¬ sealedDirectory p p.root then throw .invalid
    return { p with selector := ⟨true, some selected, none, false, true⟩ }

end Fvapi.Store
