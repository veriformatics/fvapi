import Std
import Fvapi.Json.Ascii

/-! The store's libc calls as data (tables Syscalls-v1 S00–S16). What each may answer, and what it
leaves on the disk: `FvapiSpec/StoreNative.lean`; performed one at a time by
`Fvapi/Sys/Files.lean`. -/
namespace Fvapi.Sys.Files

/-- One path component: no separator, no step up or in place, no end of string. -/
def Component (name : String) : Prop :=
  name ≠ "" ∧ name ≠ "." ∧ name ≠ ".." ∧ '/' ∉ name.toList ∧ '\x00' ∉ name.toList

instance componentDecidable (name : String) : Decidable (Component name) := by
  unfold Component; infer_instance

/-- Over the name's bytes: it is asked for each file that is opened. -/
def componentBytesDecidable (name : String) : Decidable (Component name) :=
  decidable_of_iff (name ≠ "" ∧ name ≠ "." ∧ name ≠ ".." ∧
      Fvapi.Json.without '/'.toUInt8 '\x00'.toUInt8 name = true) (by
    rw [show Fvapi.Json.without '/'.toUInt8 '\x00'.toUInt8 name = true ↔ _ from
      Fvapi.Json.without_eq '/' '\x00' (by decide) (by decide) name]
    rfl)

@[csimp] theorem componentDecidable_eq_bytes :
    @componentDecidable = @componentBytesDecidable := by
  funext name
  exact Subsingleton.elim _ _

/-- A store's root: a parent that whoever runs the store vouches for + one name in it. -/
structure RootPath where
  parent : String
  name : String
  deriving Repr, DecidableEq

/-- `none` = no root can have this path. -/
def RootPath.ofString? (path : String) : Option RootPath :=
  let parts := path.splitOn "/"
  let name := parts.getLast?.getD ""
  let parent := match parts.dropLast with
    | [] => "."
    | [""] => "/"
    | front => String.intercalate "/" front
  if '\x00' ∉ path.toList ∧ Component name then some ⟨parent, name⟩ else none

inductive OpenMode where
  | directory | read | lock
  deriving Repr, DecidableEq

/-- One libc call. Numbers = open descriptors, names = one component each, looked up in an open
directory. The root's parent alone is opened by a path. -/
inductive Call where
  | openParent (path : String)
  | openAt (directory : Nat) (name : String) (mode : OpenMode)
  | createFile (directory : Nat) (name : String)
  | makeDirectory (directory : Nat) (name : String)
  | stat (file : Nat)
  | read (file count : Nat)
  | write (file : Nat) (bytes : ByteArray)
  | sync (file : Nat)
  | close (file : Nat)
  | renameNew (directory : Nat) (source target : String)
  | link (directory : Nat) (source target : String)
  | unlink (directory : Nat) (name : String)
  | replace (directory : Nat) (source target : String)
  | lock (file : Nat)
  | random (count : Nat)

/-- `other` = neither a regular file nor a directory. -/
inductive Kind where
  | regular | directory | other
  deriving Repr, DecidableEq

/-- What `fstat` tells. -/
structure Facts where
  kind : Kind
  device : Nat
  inode : Nat
  size : Nat
  deriving Repr, DecidableEq

inductive Reply where
  | done
  | opened (file : Nat)
  | facts (facts : Facts)
  | wrote (count : Nat)
  | bytes (bytes : ByteArray)
  | errno (code : Nat)

end Fvapi.Sys.Files
