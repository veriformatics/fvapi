import Fvapi.Store.ModelTables

namespace Fvapi.Store.ModelTables

open Std

namespace Core

/-- `files.length + directories.length` of the frozen value: every entry counts (the reference
the SW-N24 caches equal; `Tables.windowCount` reads the caches). -/
def windowCount (t : Core) : Nat :=
  keyedTotal (fun _ (l : List (FileSlot × Nat)) => l.length) t.files +
    keyedTotal (fun _ (l : List (DirSlot × Nat)) => l.length) t.directories

/-- `(live.inodes.map (·.bytes.size)).sum` of the frozen value (the reference the SW-N24 cache
equals; `Tables.liveBytes` reads the cache). -/
def liveBytes (t : Core) : Nat := keyedTotal (fun _ l => bucketBytes l) t.inodes

end Core

end Fvapi.Store.ModelTables

namespace Fvapi.Store.ModelTables

open Std

namespace Tables

@[inline] def parent (t : Tables) : Nat := t.core.parent
@[inline] def lock (t : Tables) : Nat := t.core.lock

end Tables

end Fvapi.Store.ModelTables
