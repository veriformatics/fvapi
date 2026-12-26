import Fvapi.Sys.Files.Types

/-! The store's libc calls, performed (`c/fvapi_store.c`): one call each, no retry, no path rule, no
bound of its own. -/
namespace Fvapi.Sys.Files

private opaque NativeImpl : NonemptyType.{0}
/-- An owned descriptor: closed once, by its call or when nothing holds it any more. -/
private abbrev Native := NativeImpl.type

/-- An errno, or the value of a call that succeeded. -/
private abbrev Answer (α : Type) := IO (Except Nat α)

@[extern "fvapi_files_open_parent"]
private opaque openParent (path : @& String) : Answer (Nat × Native)

@[extern "fvapi_files_open_directory"]
private opaque openDirectory (directory : @& Native) (name : @& String) : Answer (Nat × Native)

@[extern "fvapi_files_open_read"]
private opaque openRead (directory : @& Native) (name : @& String) : Answer (Nat × Native)

@[extern "fvapi_files_open_lock"]
private opaque openLock (directory : @& Native) (name : @& String) : Answer (Nat × Native)

@[extern "fvapi_files_create"]
private opaque create (directory : @& Native) (name : @& String) : Answer (Nat × Native)

@[extern "fvapi_files_make_directory"]
private opaque makeDirectory (directory : @& Native) (name : @& String) : Answer Nat

/-- Mode, device, inode, size. -/
@[extern "fvapi_files_stat"]
private opaque stat (file : @& Native) : Answer (Nat × Nat × Nat × Nat)

@[extern "fvapi_files_read"]
private opaque read (file : @& Native) (count : USize) : Answer ByteArray

@[extern "fvapi_files_write"]
private opaque write (file : @& Native) (bytes : @& ByteArray) : Answer Nat

@[extern "fvapi_files_sync"]
private opaque sync (file : @& Native) : Answer Nat

@[extern "fvapi_files_close"]
private opaque close (file : @& Native) : Answer Nat

@[extern "fvapi_files_rename_new"]
private opaque renameNew (directory : @& Native) (source target : @& String) : Answer Nat

@[extern "fvapi_files_link"]
private opaque link (directory : @& Native) (source target : @& String) : Answer Nat

@[extern "fvapi_files_unlink"]
private opaque unlink (directory : @& Native) (name : @& String) : Answer Nat

@[extern "fvapi_files_replace"]
private opaque replace (directory : @& Native) (source target : @& String) : Answer Nat

@[extern "fvapi_files_lock"]
private opaque lock (file : @& Native) : Answer Nat

@[extern "fvapi_files_random"]
private opaque random (count : USize) : Answer ByteArray

/-- The descriptors this process holds for the store, by number. -/
structure Table where private mk ::
  private held : Std.HashMap Nat Native

instance : EmptyCollection Table := ⟨⟨{}⟩⟩

private def kindOf (mode : Nat) : Kind :=
  match mode &&& 0o170000 with
  | 0o100000 => .regular
  | 0o040000 => .directory
  | _ => .other

/-- Performs `call`. `none` = the boundary is broken: a descriptor the table does not hold (nothing
was called), or a number given out twice. -/
def perform (table : Table) (call : Call) : IO (Option Reply × Table) := do
  let done (answer : Answer Nat) : IO (Option Reply × Table) := do
    match ← answer with
    | .error code => return (some (.errno code), table)
    | .ok _ => return (some .done, table)
  let opened (answer : Answer (Nat × Native)) : IO (Option Reply × Table) := do
    match ← answer with
    | .error code => return (some (.errno code), table)
    | .ok (number, file) =>
      if table.held.contains number then return (none, table)
      return (some (.opened number), ⟨table.held.insert number file⟩)
  let filled (answer : Answer ByteArray) : IO (Option Reply × Table) := do
    match ← answer with
    | .error code => return (some (.errno code), table)
    | .ok bytes => return (some (.bytes bytes), table)
  match call with
  | .openParent path => opened (openParent path)
  | .random count => filled (random count.toUSize)
  | .openAt directory name mode =>
    let some directory := table.held[directory]? | return (none, table)
    opened <| match mode with
      | .directory => openDirectory directory name
      | .read => openRead directory name
      | .lock => openLock directory name
  | .createFile directory name =>
    let some directory := table.held[directory]? | return (none, table)
    opened (create directory name)
  | .makeDirectory directory name =>
    let some directory := table.held[directory]? | return (none, table)
    done (makeDirectory directory name)
  | .stat number =>
    let some file := table.held[number]? | return (none, table)
    match ← stat file with
    | .error code => return (some (.errno code), table)
    | .ok (mode, device, inode, size) =>
      return (some (.facts ⟨kindOf mode, device, inode, size⟩), table)
  | .read number count =>
    let some file := table.held[number]? | return (none, table)
    filled (read file count.toUSize)
  | .write number bytes =>
    let some file := table.held[number]? | return (none, table)
    match ← write file bytes with
    | .error code => return (some (.errno code), table)
    | .ok count => return (some (.wrote count), table)
  | .sync number =>
    let some file := table.held[number]? | return (none, table)
    done (sync file)
  | .close number =>
    let some file := table.held[number]? | return (none, table)
    let answer := match ← close file with
      | .error code => Reply.errno code
      | .ok _ => .done
    return (some answer, ⟨table.held.erase number⟩)
  | .renameNew directory source target =>
    let some directory := table.held[directory]? | return (none, table)
    done (renameNew directory source target)
  | .link directory source target =>
    let some directory := table.held[directory]? | return (none, table)
    done (link directory source target)
  | .unlink directory name =>
    let some directory := table.held[directory]? | return (none, table)
    done (unlink directory name)
  | .replace directory source target =>
    let some directory := table.held[directory]? | return (none, table)
    done (replace directory source target)
  | .lock number =>
    let some file := table.held[number]? | return (none, table)
    done (lock file)

end Fvapi.Sys.Files
