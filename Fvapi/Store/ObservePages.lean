import Fvapi.Store.ObserveWindow
import Fvapi.Store.ModelObserve
import Fvapi.Store.DevTransfer

/-! Store walks SW-N26b: the observation sections' page windows read from the keyed tables (the
frozen source), each = a slice of the frozen eager sections (`FvapiProof.Store.N26Pages`). -/

namespace Fvapi.Store.ObservePages

open Fvapi.Json

/-- The frozen capture's image item at file ordinal `n` (`ModelCapture.image`). -/
def imageValue (n : Nat) (inode : Inode) : Value :=
  .object [("inode", .int inode.id), ("device", .int inode.device),
    ("type", .str (ModelObserve.kindName inode.kind)), ("file", .str (DevTransfer.hex32 n))]

/-- Image items from file ordinal `n`. -/
def imageValues : Nat → List Inode → List Value
  | _, [] => []
  | n, a :: l => imageValue n a :: imageValues (n + 1) l

/-- `inodes` items `[p, p + k)` of the live table (file ordinals p + 1 …). -/
def inodesWindow (t : ModelTables.Core) (p k : Nat) : List Value :=
  imageValues (p + 1) ((ObserveWindow.window t.inodes (fun u _ => u) () p k).2.map (·.2))

/-- File-window items from stable-image ordinal `n` (a stable image takes the next ordinal). -/
def windowValues : Nat → List FileWindow → List Value
  | _, [] => []
  | n, w :: ws =>
    match w.stable with
    | none =>
      .object [("inode", .int w.inode), ("pending", .int w.pending.length)] :: windowValues n ws
    | some inode => .object [("stable", imageValue n inode), ("inode", .int w.inode),
        ("pending", .int w.pending.length)] :: windowValues (n + 1) ws

/-- `file_windows` items `[p, p + k)` (`live` = the live inode count: stable ordinals start after
it). -/
def fileWindowsWindow (t : ModelTables.Core) (live p k : Nat) : List Value :=
  let w := ObserveWindow.window t.files (fun c (slot : ModelTables.FileSlot) =>
    if slot.stable.isSome then c + 1 else c) 0 p k
  windowValues (live + 1 + w.1) (w.2.map fun r => ModelTables.Core.fileValue ((r.1, r.2), 0))

/-- A history's chronological items `[a, b)` (`a ≤ b ≤ size`): one walk to the older tail, then a
reversed copy of the slice alone (a counted reseek, never the whole reverse). -/
def histSlice {α : Type} (h : Hist α) (a b : Nat) : List α :=
  ((h.newest.drop (h.size - b)).take (b - a)).reverse

/-- `file_pending` items of window `w`: file ordinals from `n`, positions from `j`. -/
def pendValues (w : Nat) : Nat → Nat → List Inode → List Value
  | _, _, [] => []
  | n, j, img :: l => .object [("inode", .int w), ("position", .int j), ("image", imageValue n img)]
      :: pendValues w (n + 1) (j + 1) l

/-- A file bucket's pending image count (its first slot: `RuntimeInv` keeps one per key). -/
def pendingSize (bucket : List (ModelTables.FileSlot × Nat)) : Nat :=
  match bucket with
  | (slot, _) :: _ => slot.pending.size
  | [] => 0

/-- A file bucket's `file_pending` items `[a, b)`; `s` = its first item's index in the section. -/
def pendingPart (base key : Nat) (bucket : List (ModelTables.FileSlot × Nat)) (s a b : Nat) :
    List Value :=
  match bucket with
  | (slot, _) :: _ => pendValues key (base + s + a) a (histSlice slot.pending a b)
  | [] => []

/-- `file_pending` items `[p, p + k)`: each file window's pending images in chronological order;
an item's file ordinal = `base` + its index in the section (`base` = live + stable images + 1). -/
def filePendingWindow (t : ModelTables.Core) (base p k : Nat) : List Value :=
  ObserveWindow.flat t.files (fun _ bucket => pendingSize bucket) (pendingPart base) p k

/-- A name root's binding count (its entries; one fold, no list built). -/
def nameCount (m : ModelTables.NameMap) : Nat := m.foldl (fun c _ l => c + l.length) 0

/-- A `directory_windows` item: the directory, its stable binding count, its pending versions. -/
def dirWinItem (d : Nat) (e : ModelTables.DirSlot × Nat) (_ : Nat) : Value :=
  .object [("directory", .int d), ("stable", .int (nameCount e.1.stable)),
    ("pending", .int e.1.pending.size)]

/-- `directory_windows` items `[p, p + k)`: one per directory window. -/
def directoryWindowsWindow (t : ModelTables.Core) (p k : Nat) : List Value :=
  ObserveWindow.flat t.directories ObserveWindow.entryCount (ObserveWindow.entryPart dirWinItem)
    p k

/-- A directory bucket's stable version (its first slot: `RuntimeInv` keeps one per key). -/
def stableRoot (bucket : List (ModelTables.DirSlot × Nat)) : ModelTables.NameMap :=
  match bucket with
  | (slot, _) :: _ => slot.stable
  | [] => {}

/-- A `directory_stable` item: directory `d`'s binding `name → inode` at position `j`. -/
def stableItem (d : Nat) (name : String) (e : Nat × Nat) (j : Nat) : Value :=
  .object [("directory", .int d), ("position", .int j),
    ("binding", ModelObserve.bindingValue ⟨d, name, e.1⟩)]

/-- A directory bucket's `directory_stable` items `[a, b)` (position = index in its version). -/
def stablePart (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (_ a b : Nat) :
    List Value :=
  ObserveWindow.flat (stableRoot bucket) ObserveWindow.entryCount
    (ObserveWindow.entryPart (stableItem d)) a (b - a)

/-- `directory_stable` items `[p, p + k)`. -/
def directoryStableWindow (t : ModelTables.Core) (p k : Nat) : List Value :=
  ObserveWindow.flat t.directories (fun _ bucket => nameCount (stableRoot bucket)) stablePart p k

/-- A `bindings` item: the live binding `parent / name → inode`. -/
def bindItem (parent : Nat) (name : String) (e : Nat × Nat) (_ : Nat) : Value :=
  ModelObserve.bindingValue ⟨parent, name, e.1⟩

/-- One parent's `bindings` items `[a, b)`. -/
def bindPart (parent : Nat) (m : ModelTables.NameMap) (_ a b : Nat) : List Value :=
  ObserveWindow.flat m ObserveWindow.entryCount (ObserveWindow.entryPart (bindItem parent)) a
    (b - a)

/-- `bindings` items `[p, p + k)`: the live bindings in (parent, name) order. -/
def bindingsWindow (t : ModelTables.Core) (p k : Nat) : List Value :=
  ObserveWindow.flat t.names (fun _ m => nameCount m) bindPart p k

/-- A directory bucket's pending versions (its first slot). -/
def pendingHist (bucket : List (ModelTables.DirSlot × Nat)) : Hist ModelTables.NameMap :=
  match bucket with
  | (slot, _) :: _ => slot.pending
  | [] => Hist.empty

/-- A `directory_pending` item: directory `d`'s pending version `j` + its binding count. -/
def versionItem (d j : Nat) (v : ModelTables.NameMap) : Value :=
  .object [("directory", .int d), ("version", .int j), ("count", .int (nameCount v))]

/-- A directory bucket's `directory_pending` items `[a, b)`. -/
def versionsPart (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (_ a b : Nat) :
    List Value :=
  ObserveWindow.idxValues (versionItem d) a (histSlice (pendingHist bucket) a b)

/-- `directory_pending` items `[p, p + k)`. -/
def directoryPendingWindow (t : ModelTables.Core) (p k : Nat) : List Value :=
  ObserveWindow.flat t.directories (fun _ bucket => (pendingHist bucket).size) versionsPart p k

/-- A history's chronological items with their indices (one counted reverse). -/
def histIndexed {α : Type} (h : Hist α) : List (Nat × α) := (h.map id).zipIdx.map Prod.swap

/-- A `directory_pending_bindings` item: directory `d`, pending version `j`, binding position
`i`. -/
def pendingBindingItem (d j : Nat) (name : String) (e : Nat × Nat) (i : Nat) : Value :=
  .object [("directory", .int d), ("version", .int j), ("position", .int i),
    ("binding", ModelObserve.bindingValue ⟨d, name, e.1⟩)]

/-- One pending version's `directory_pending_bindings` items `[a, b)`. -/
def versionBindingsPart (d j : Nat) (v : ModelTables.NameMap) (_ a b : Nat) : List Value :=
  ObserveWindow.flat v ObserveWindow.entryCount
    (ObserveWindow.entryPart (pendingBindingItem d j)) a (b - a)

/-- A directory bucket's `directory_pending_bindings` count: its pending versions' bindings. -/
def pendingBindingsSize (bucket : List (ModelTables.DirSlot × Nat)) : Nat :=
  (pendingHist bucket).newest.foldl (fun c v => c + nameCount v) 0

/-- A directory bucket's `directory_pending_bindings` items `[a, b)`. -/
def pendingBindingsPart (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (_ a b : Nat) :
    List Value :=
  ObserveWindow.flatL (histIndexed (pendingHist bucket)) (fun _ v => nameCount v)
    (versionBindingsPart d) a (b - a)

/-- `directory_pending_bindings` items `[p, p + k)`. -/
def directoryPendingBindingsWindow (t : ModelTables.Core) (p k : Nat) : List Value :=
  ObserveWindow.flat t.directories (fun _ bucket => pendingBindingsSize bucket)
    pendingBindingsPart p k

/-- The `model` item: root, parent, lock, selector (`ModelObserve.selectorValue` reads the
selector alone). -/
def modelItem (t : ModelTables.Core) : Value :=
  .object [("root", .int t.root), ("parent", .int t.parent), ("lock", .int t.lock),
    ("selector", ModelObserve.selectorValue ⟨⟨[], []⟩, [], [], t.selector, t.root, t.parent,
      t.lock⟩)]

/-- `model` items `[p, p + k)` (one item). -/
def modelWindow (t : ModelTables.Core) (p k : Nat) : List Value := ([modelItem t].drop p).take k

/-- `counts` items `[p, p + k)` (the counters: one per native call + role, a bounded list). -/
def countsWindow (counts : List ModelIO.Count) (p k : Nat) : List Value :=
  (((ModelObserve.sortCounts counts).drop p).take k).map ModelObserve.countValue

/-- `events` items `[p, p + k)`: the retained buffer's own values (borrowed). -/
def eventsWindow (events : Array Value) (p k : Nat) : List Value :=
  (events.extract p (p + k)).toList

/-- An `acknowledgments` item. -/
def ackItem (ack : Acknowledgment) : Value :=
  .object [("ticket", .str ack.ticket), ("generation", .int ack.generation)]

/-- `acknowledgments` items `[p, p + k)`, chronological (a counted reseek of the history). -/
def acksWindow (acks : Hist Acknowledgment) (p k : Nat) : List Value :=
  (histSlice acks p (min (p + k) acks.size)).map ackItem

/-- An `accepted` item: the paused operation's accepted ticket at position `j`. -/
def acceptedItem (j : Nat) (ticket : String) : Value :=
  .object [("position", .int j), ("ticket", .str ticket)]

/-- `accepted` items `[p, p + k)`. -/
def acceptedWindow (accepted : List String) (p k : Nat) : List Value :=
  ObserveWindow.idxValues acceptedItem p ((accepted.drop p).take k)

/-- A `files` item: file ordinal `n`'s id, length and SHA-256. -/
def fileItem (n : Nat) (inode : Inode) : Value :=
  .object [("id", .str (DevTransfer.hex32 n)), ("bytes", .int inode.bytes.size),
    ("sha256", .str (Fvapi.Store.sha256 inode.bytes).hex)]

/-- A live inode entry's `files` item (file ordinal = 1 + its index). -/
def liveFileItem (_ : Nat) (e : Inode × Nat) (j : Nat) : Value := fileItem (1 + j) e.1

/-- A file bucket's stable image (its first slot), as a list of at most one. -/
def stableImage (bucket : List (ModelTables.FileSlot × Nat)) : List Inode :=
  match bucket with
  | (slot, _) :: _ => slot.stable.toList
  | [] => []

/-- A file bucket's stable `files` items `[a, b)`, ordinals from `base`. -/
def stableFilePart (base _ : Nat) (bucket : List (ModelTables.FileSlot × Nat)) (s a b : Nat) :
    List Value :=
  ObserveWindow.idxValues (fun j inode => fileItem (base + j) inode) (s + a)
    (((stableImage bucket).drop a).take (b - a))

/-- A file bucket's pending `files` items `[a, b)`, ordinals from `base`. -/
def pendingFilePart (base _ : Nat) (bucket : List (ModelTables.FileSlot × Nat)) (s a b : Nat) :
    List Value :=
  match bucket with
  | (slot, _) :: _ =>
    ObserveWindow.idxValues (fun j inode => fileItem (base + j) inode) (s + a)
      (histSlice slot.pending a b)
  | [] => []

/-- `files` items `[p, p + k)`: the live images (ordinals 1…), then the stable images (after
the `live` live ones), then the pending images (after the `stable` stable ones). -/
def filesWindow (t : ModelTables.Core) (live stable p k : Nat) : List Value :=
  let a := ObserveWindow.flat t.inodes ObserveWindow.entryCount
    (ObserveWindow.entryPart liveFileItem) p k
  let b := ObserveWindow.flat t.files (fun _ bucket => (stableImage bucket).length)
    (stableFilePart (live + 1)) (p - live) (k - a.length)
  let c := ObserveWindow.flat t.files (fun _ bucket => pendingSize bucket)
    (pendingFilePart (live + stable + 1)) (p - live - stable) (k - a.length - b.length)
  a ++ b ++ c

/-- A file's part count at chunk size `size` (a zero-length file = one zero-byte part). -/
def chunkCount (length size : Nat) : Nat :=
  if length = 0 ∨ size = 0 then 1 else (length + size - 1) / size

/-- A `data` item: file `id`'s part at `offset`, part ordinal `n`. -/
def dataItem (id : String) (offset n : Nat) : Value :=
  .object [("file", .str id), ("offset", .int offset), ("data", .str (DevTransfer.hex32 n))]

/-- Chunks `j, j + 1, …` (`count` of them) of a file of `length` bytes, from the bytes of chunk
`j` on; part ordinals `n + j + 1, …`. -/
def chunkRun (id : String) (length size n : Nat) :
    Tail → Nat → Nat → List (Value × DevTransfer.Part)
  | _, _, 0 => []
  | rest, j, count + 1 =>
    (dataItem id (j * size) (n + j + 1), (rest, min size (length - j * size))) ::
      chunkRun id length size n (rest.drop size) (j + 1) count

/-- File `inode`'s data items + parts for its chunks `[a, b)` (id = hex32 `ord`, part ordinals
from `n + 1`): chunk `a` by its offset, then a step per chunk; no byte copied. -/
def chunkItems (ord : Nat) (inode : Inode) (size n a b : Nat) :
    List (Value × DevTransfer.Part) :=
  if inode.bytes.size = 0 ∨ size = 0 then
    if a = 0 ∧ 0 < b then
      [(dataItem (DevTransfer.hex32 ord) 0 (n + 1), (⟨inode.bytes, 0⟩, inode.bytes.size))]
    else []
  else
    chunkRun (DevTransfer.hex32 ord) inode.bytes.size size n ⟨inode.bytes, a * size⟩ a
      (b - a)

/-- A file list's parts at chunk size `size`. -/
def sumChunks (size : Nat) (files : List Inode) : Nat :=
  files.foldl (fun t f => t + chunkCount f.bytes.size size) 0

/-- A bucket's files' data items + parts `[a, b)` (`s` = the parts before the bucket in its read,
`c` = the files before it): file ordinals `fbase + c + i`, part ordinals from `pbase + s + 1`. -/
def filesChunks (size fbase pbase : Nat) (files : List Inode) (s c a b : Nat) :
    List (Value × DevTransfer.Part) :=
  ObserveWindow.flatCL (files.map fun f => ((), f)) (fun _ f => chunkCount f.bytes.size size)
    (fun _ _ => 1)
    (fun _ f s' c' a' b' => chunkItems (fbase + c + c') f size (pbase + s + s') a' b') a (b - a)

/-- A live inode bucket's files (its entries' images). -/
def liveFiles (bucket : List (Inode × Nat)) : List Inode := bucket.map (·.1)

/-- A file bucket's pending images, chronological (its first slot; a counted reverse of the
overlapping window's history alone). -/
def pendingImages (bucket : List (ModelTables.FileSlot × Nat)) : List Inode :=
  match bucket with
  | (slot, _) :: _ => slot.pending.map id
  | [] => []

/-- A file bucket's pending images' parts (a fold over the history: no list built). -/
def pendingChunks (size : Nat) (bucket : List (ModelTables.FileSlot × Nat)) : Nat :=
  match bucket with
  | (slot, _) :: _ => slot.pending.newest.foldl (fun t f => t + chunkCount f.bytes.size size) 0
  | [] => 0

/-- `data` items + parts `[p, p + k)`: the live images' chunks, then the stable images' (file
ordinals after the `live` live images, part ordinals after their `liveParts` parts), then the
pending images' (after the `stable` stable images + their `stableParts` parts). -/
def dataWindow (t : ModelTables.Core) (size live stable liveParts stableParts p k : Nat) :
    List (Value × DevTransfer.Part) :=
  let a := ObserveWindow.flatC t.inodes (fun _ bucket => sumChunks size (liveFiles bucket))
    (fun _ bucket => (liveFiles bucket).length)
    (fun _ bucket => filesChunks size 1 0 (liveFiles bucket)) p k
  let b := ObserveWindow.flatC t.files (fun _ bucket => sumChunks size (stableImage bucket))
    (fun _ bucket => (stableImage bucket).length)
    (fun _ bucket => filesChunks size (live + 1) liveParts (stableImage bucket))
    (p - liveParts) (k - a.length)
  let c := ObserveWindow.flatC t.files (fun _ bucket => pendingChunks size bucket)
    (fun _ bucket => pendingSize bucket)
    (fun _ bucket => filesChunks size (live + stable + 1) (liveParts + stableParts)
      (pendingImages bucket))
    (p - liveParts - stableParts) (k - a.length - b.length)
  a ++ b ++ c

/-- The start's region counts the files + data windows need: live + stable images, and their
parts at the transfer's chunk size (the count pass). -/
structure Regions where
  live : Nat
  stable : Nat
  liveParts : Nat
  stableParts : Nat

/-- The region counts of a table: two folds of each, its files' + their parts'. -/
def regionsOf (t : ModelTables.Core) (size : Nat) : Regions where
  live := ObserveWindow.tableTotal t.inodes ObserveWindow.entryCount
  stable := ObserveWindow.tableTotal t.files fun _ bucket => (stableImage bucket).length
  liveParts := ObserveWindow.tableTotal t.inodes fun _ bucket => sumChunks size (liveFiles bucket)
  stableParts :=
    ObserveWindow.tableTotal t.files fun _ bucket => sumChunks size (stableImage bucket)

/-- Section `name`'s items `[p, p + k)` from the frozen source: the model's tables (`none` = the
pure backend: acknowledgments + accepted alone), the acknowledgment log, the paused operation's
accepted list; `size` = the chunk size, `r` = the start's region counts. -/
def sectionWindow (m : Option ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : Regions) (name : String) (p k : Nat) :
    List Value :=
  match name with
  | "acknowledgments" => acksWindow acks p k
  | "accepted" => acceptedWindow accepted p k
  | _ =>
    match m with
    | none => []
    | some m =>
      let t := m.persistence.core
      match name with
      | "model" => modelWindow t p k
      | "counts" => countsWindow m.counts p k
      | "events" => eventsWindow m.events p k
      | "inodes" => inodesWindow t p k
      | "bindings" => bindingsWindow t p k
      | "file_windows" => fileWindowsWindow t r.live p k
      | "file_pending" => filePendingWindow t (r.live + r.stable + 1) p k
      | "directory_windows" => directoryWindowsWindow t p k
      | "directory_stable" => directoryStableWindow t p k
      | "directory_pending" => directoryPendingWindow t p k
      | "directory_pending_bindings" => directoryPendingBindingsWindow t p k
      | "files" => filesWindow t r.live r.stable p k
      | "data" =>
        (dataWindow t size r.live r.stable r.liveParts r.stableParts p k).map (·.1)
      | _ => []

/-- The data section's parts `[p, p + k)` (aligned with its items). -/
def dataParts (m : Option ModelIO.Machine) (size : Nat) (r : Regions) (p k : Nat) :
    List DevTransfer.Part :=
  match m with
  | none => []
  | some m =>
    (dataWindow m.persistence.core size r.live r.stable r.liveParts r.stableParts p k).map (·.2)

/-- Section `name`'s item count from the source (one fold per table; the descriptor's totals). -/
def sectionTotal (m : Option ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : Regions) (name : String) : Nat :=
  match name with
  | "acknowledgments" => acks.size
  | "accepted" => accepted.length
  | _ =>
    match m with
    | none => 0
    | some m =>
      let t := m.persistence.core
      match name with
      | "model" => 1
      | "counts" => m.counts.length
      | "events" => m.events.size
      | "inodes" => r.live
      | "bindings" => ObserveWindow.tableTotal t.names fun _ n => nameCount n
      | "file_windows" => ObserveWindow.tableTotal t.files ObserveWindow.entryCount
      | "file_pending" => ObserveWindow.tableTotal t.files fun _ bucket => pendingSize bucket
      | "directory_windows" => ObserveWindow.tableTotal t.directories ObserveWindow.entryCount
      | "directory_stable" =>
        ObserveWindow.tableTotal t.directories fun _ bucket => nameCount (stableRoot bucket)
      | "directory_pending" =>
        ObserveWindow.tableTotal t.directories fun _ bucket => (pendingHist bucket).size
      | "directory_pending_bindings" =>
        ObserveWindow.tableTotal t.directories fun _ bucket => pendingBindingsSize bucket
      | "files" =>
        r.live + r.stable + ObserveWindow.tableTotal t.files fun _ bucket => pendingSize bucket
      | "data" => r.liveParts + r.stableParts +
        ObserveWindow.tableTotal t.files fun _ bucket => pendingChunks size bucket
      | _ => 0

end Fvapi.Store.ObservePages
