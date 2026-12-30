import Fvapi.Store.Graph
import Fvapi.Store.Snapshot

/-! Crash-v1: independent inode bytes + directory bindings, successful-barrier scopes,
old-or-new CURRENT assumption, acknowledgments + positive recovery requirement. -/
namespace Fvapi.Store

inductive NodeKind where
  | regular | directory | symlink
  deriving Repr, DecidableEq

structure Inode where
  id : Nat
  device : Nat
  kind : NodeKind
  bytes : Bytes
  deriving Repr, DecidableEq

structure Binding where
  parent : Nat
  name : String
  inode : Nat
  deriving Repr, DecidableEq

structure Image where
  inodes : List Inode
  bindings : List Binding
  deriving Repr, DecidableEq

def Image.inode (i : Image) (id : Nat) : Option Inode := i.inodes.find? (fun n => n.id == id)
def Image.binding (i : Image) (parent : Nat) (name : String) : Option Nat :=
  (i.bindings.find? fun b => b.parent == parent && b.name == name).map Binding.inode

structure FileWindow where
  inode : Nat
  stable : Option Inode
  pending : List Inode
  deriving Repr, DecidableEq

structure DirectoryWindow where
  directory : Nat
  stable : List Binding
  pending : List (List Binding)
  deriving Repr, DecidableEq

structure Selector where
  inode : Nat
  generation : RecordRef .generation
  number : Nat
  deriving Repr, DecidableEq

/-- The selector window is a qualified atomic-replacement assumption, not live rename safety. -/
structure SelectorWindow where
  initialized : Bool
  durable : Option Selector
  replacement : Option Selector
  renamed : Bool
  rootBarrier : Bool
  deriving Repr, DecidableEq

structure Persistence where
  live : Image
  files : List FileWindow
  directories : List DirectoryWindow
  selector : SelectorWindow
  root : Nat
  parent : Nat
  lock : Nat
  deriving Repr, DecidableEq

def FileWindow.Values (w : FileWindow) : List Inode := w.stable.toList ++ w.pending

inductive PersistenceOp where
  | mutate (node : Inode)
  | create (node : Inode)
  | syncFile (inode : Nat)
  | namespace (parent : Nat) (name : String) (inode : Option Nat)
  | syncDirectory (directory : Nat)
  | createDirectory (directory : Nat)
  | replaceCurrent (selector : Selector) (temporary : String)
  | sealRoot
  | initialize (selected : Selector)
  | adopt (selected : Selector)
  deriving Repr, DecidableEq

def torn (images : List Inode) (node : Inode) : Bool :=
  images.any fun shape => node.id == shape.id && node.device == shape.device &&
    node.kind == shape.kind && node.bytes.size ≤ shape.bytes.size &&
    decide (∀ index, ∀ h : index < node.bytes.size, node.bytes[index] = 0 ∨
      images.any (fun source => byteAt? source.bytes index == some node.bytes[index]) = true)

def fileCrashChoice (window : FileWindow) (node : Option Inode) : Bool :=
  if window.pending.isEmpty then decide (node = window.stable)
  else match node with
  | none => window.stable.isNone
  | some selected => torn window.Values selected

def directoryCrashChoice (window : DirectoryWindow) (image : Image) : Bool :=
  let versions := window.stable :: window.pending
  let names := ((image.bindings.filter fun binding => binding.parent == window.directory).map
      Binding.name ++ (versions.flatten.map Binding.name)).eraseDups
  names.all fun name => versions.any fun version =>
    image.binding window.directory name == (version.find? (fun binding => binding.name == name)).map
      Binding.inode

def selectorCrashChoice (window : SelectorWindow) (root : Nat) (image : Image) : Bool :=
  if window.initialized = false then true
  else if window.rootBarrier = true then
    (window.replacement.or window.durable).any fun selected =>
      image.binding root "CURRENT" == some selected.inode
  else if window.renamed = true then
    window.durable.any (fun old => image.binding root "CURRENT" == some old.inode) ||
      window.replacement.any (fun next => image.binding root "CURRENT" == some next.inode)
  else window.durable.any fun selected => image.binding root "CURRENT" == some selected.inode

/-- Validate without mutation; install the complete image after every check passes. -/
def crashImage (p : Persistence) (image : Image) : Bool :=
  p.files.all (fun window => fileCrashChoice window (image.inode window.inode)) &&
  image.inodes.all (fun node => p.files.any (fun window => window.inode == node.id)) &&
  p.directories.all (fun window => directoryCrashChoice window image) &&
  image.bindings.all (fun binding =>
    p.directories.any (fun window => window.directory == binding.parent)) &&
  selectorCrashChoice p.selector p.root image

end Fvapi.Store
