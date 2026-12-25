import Fvapi.Store.ObservePages

/-! Store walks SW-N26s c2: an observation page's items as rows — borrowed references into the
frozen source + the scalars each item value needs, one constructor per section shape. A row's item
value is built when it is counted or printed, one at a time; the row windows mirror the frozen
windows (`FvapiProof.Store.N26Rows`: `(sectionRows …).map Row.build = sectionWindow …`). A
`files` row's width is closed-form for a file of at most `maxNumber` bytes (a 64-hex digest,
E-A28): no such body is hashed before the page's decision (a longer one keeps the frozen item:
contract v2.3 files). SW-N26s c2b: `directory_pending_bindings` + the pending `data` region read the
versions / images their window reaches off the newest-first history spine
(`ObserveWindow.spineMeet`: no history copy; the c2a readers stay as their oracles). -/

namespace Fvapi.Store.ObserveRows

open Fvapi.Json Fvapi.Store.ObservePages

/-- A page item read from the frozen source (one constructor per section shape). -/
inductive Row where
  | model (t : ModelTables.Core)
  | count (c : ModelIO.Count)
  | event (v : Value)
  | image (n : Nat) (inode : Inode)
  | window (n key : Nat) (slot : ModelTables.FileSlot)
  | pending (w n j : Nat) (img : Inode)
  | dirWindow (d : Nat) (slot : ModelTables.DirSlot)
  | dirStable (d : Nat) (name : String) (inode j : Nat)
  | version (d j : Nat) (v : ModelTables.NameMap)
  | dirBinding (d j : Nat) (name : String) (inode i : Nat)
  | binding (parent : Nat) (name : String) (inode : Nat)
  | ack (a : Acknowledgment)
  | accepted (j : Nat) (ticket : String)
  | file (n : Nat) (inode : Inode)
  | data (ord offset n : Nat) (part : DevTransfer.Part)

/-- A `file_windows` item: the window's key, its stable image (ordinal `n`) if any, its pending
count (the history's cached size: no list built). -/
def windowItem (n key : Nat) (slot : ModelTables.FileSlot) : Value :=
  match slot.stable with
  | none => .object [("inode", .int key), ("pending", .int slot.pending.size)]
  | some inode => .object [("stable", imageValue n inode), ("inode", .int key),
      ("pending", .int slot.pending.size)]

/-- The row's item value (the frozen window's item). -/
def Row.build : Row → Value
  | .model t => modelItem t
  | .count c => ModelObserve.countValue c
  | .event v => v
  | .image n inode => imageValue n inode
  | .window n key slot => windowItem n key slot
  | .pending w n j img =>
    .object [("inode", .int w), ("position", .int j), ("image", imageValue n img)]
  | .dirWindow d slot => dirWinItem d (slot, 0) 0
  | .dirStable d name inode j => stableItem d name (inode, 0) j
  | .version d j v => versionItem d j v
  | .dirBinding d j name inode i => pendingBindingItem d j name (inode, 0) i
  | .binding parent name inode => bindItem parent name (inode, 0) 0
  | .ack a => ackItem a
  | .accepted j ticket => acceptedItem j ticket
  | .file n inode => fileItem n inode
  | .data ord offset n _ => dataItem (DevTransfer.hex32 ord) offset n

/-- The row's attachment part (`data` rows alone). -/
def Row.part? : Row → Option DevTransfer.Part
  | .data _ _ _ part => some part
  | _ => none

/-- The digest-free size template for a `files` item. For `len ≤ maxNumber`, E-A28 makes
the template's size equal to the frozen item's printed size. Above that bound, `Row.width`
measures the frozen item itself. -/
def fileWidth (n len : Nat) : Nat :=
  printSize (.object [("id", .str (DevTransfer.hex32 n)), ("bytes", .int len),
    ("sha256", .str (String.ofList (List.replicate 64 '0')))])

/-- The row's item's printed size: a `files` row's closed form (no digest), else its item value
built, measured and dropped. E-A28 covers lengths in the wire's number domain alone (≤
`maxNumber`); a longer byte list (no store holds 2^53 bytes) keeps the frozen item's own size, so
no premise bounds file lengths. -/
def Row.width : Row → Nat
  | .file n inode =>
    let len := inode.bytes.length
    if len ≤ maxNumber then fileWidth n len else printSize (fileItem n inode)
  | r => printSize r.build

/-- Image rows from file ordinal `n`. -/
def imageRows : Nat → List Inode → List Row
  | _, [] => []
  | n, a :: l => .image n a :: imageRows (n + 1) l

/-- `inodes` rows `[p, p + k)` (`inodesWindow`). -/
def inodesRows (t : ModelTables.Core) (p k : Nat) : List Row :=
  imageRows (p + 1) ((ObserveWindow.window t.inodes (fun u _ => u) () p k).2.map (·.2))

/-- File-window rows from stable-image ordinal `n` (a stable image takes the next ordinal). -/
def windowRows : Nat → List (Nat × ModelTables.FileSlot) → List Row
  | _, [] => []
  | n, (key, slot) :: ws =>
    match slot.stable with
    | none => .window n key slot :: windowRows n ws
    | some _ => .window n key slot :: windowRows (n + 1) ws

/-- `file_windows` rows `[p, p + k)` (`fileWindowsWindow`). -/
def fileWindowsRows (t : ModelTables.Core) (live p k : Nat) : List Row :=
  let w := ObserveWindow.window t.files (fun c (slot : ModelTables.FileSlot) =>
    if slot.stable.isSome then c + 1 else c) 0 p k
  windowRows (live + 1 + w.1) w.2

/-- `file_pending` rows of window `w`: file ordinals from `n`, positions from `j`. -/
def pendRows (w : Nat) : Nat → Nat → List Inode → List Row
  | _, _, [] => []
  | n, j, img :: l => .pending w n j img :: pendRows w (n + 1) (j + 1) l

/-- A file bucket's `file_pending` rows `[a, b)` (`pendingPart`). -/
def pendingPartR (base key : Nat) (bucket : List (ModelTables.FileSlot × Nat)) (s a b : Nat) :
    List Row :=
  match bucket with
  | (slot, _) :: _ => pendRows key (base + s + a) a (histSlice slot.pending a b)
  | [] => []

/-- `file_pending` rows `[p, p + k)` (`filePendingWindow`). -/
def filePendingRows (t : ModelTables.Core) (base p k : Nat) : List Row :=
  ObserveWindow.flat t.files (fun _ bucket => pendingSize bucket) (pendingPartR base) p k

/-- A `directory_windows` row. -/
def dirWinRow (d : Nat) (e : ModelTables.DirSlot × Nat) (_ : Nat) : Row := .dirWindow d e.1

/-- `directory_windows` rows `[p, p + k)` (`directoryWindowsWindow`). -/
def directoryWindowsRows (t : ModelTables.Core) (p k : Nat) : List Row :=
  ObserveWindow.flat t.directories ObserveWindow.entryCount (ObserveWindow.entryPart dirWinRow)
    p k

/-- A `directory_stable` row. -/
def stableRow (d : Nat) (name : String) (e : Nat × Nat) (j : Nat) : Row := .dirStable d name e.1 j

/-- A directory bucket's `directory_stable` rows `[a, b)` (`stablePart`). -/
def stablePartR (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (_ a b : Nat) :
    List Row :=
  ObserveWindow.flat (stableRoot bucket) ObserveWindow.entryCount
    (ObserveWindow.entryPart (stableRow d)) a (b - a)

/-- `directory_stable` rows `[p, p + k)` (`directoryStableWindow`). -/
def directoryStableRows (t : ModelTables.Core) (p k : Nat) : List Row :=
  ObserveWindow.flat t.directories (fun _ bucket => nameCount (stableRoot bucket)) stablePartR p k

/-- A directory bucket's `directory_pending` rows `[a, b)` (`versionsPart`). -/
def versionsPartR (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (_ a b : Nat) :
    List Row :=
  ObserveWindow.idxValues (Row.version d) a (histSlice (pendingHist bucket) a b)

/-- `directory_pending` rows `[p, p + k)` (`directoryPendingWindow`). -/
def directoryPendingRows (t : ModelTables.Core) (p k : Nat) : List Row :=
  ObserveWindow.flat t.directories (fun _ bucket => (pendingHist bucket).size) versionsPartR p k

/-- A `directory_pending_bindings` row. -/
def pendingBindingRow (d j : Nat) (name : String) (e : Nat × Nat) (i : Nat) : Row :=
  .dirBinding d j name e.1 i

/-- One pending version's `directory_pending_bindings` rows `[a, b)` (`versionBindingsPart`). -/
def versionBindingsPartR (d j : Nat) (v : ModelTables.NameMap) (_ a b : Nat) : List Row :=
  ObserveWindow.flat v ObserveWindow.entryCount
    (ObserveWindow.entryPart (pendingBindingRow d j)) a (b - a)

/-- A directory bucket's `directory_pending_bindings` rows `[a, b)` (`pendingBindingsPart`). -/
def pendingBindingsPartR (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (_ a b : Nat) :
    List Row :=
  ObserveWindow.flatL (histIndexed (pendingHist bucket)) (fun _ v => nameCount v)
    (versionBindingsPartR d) a (b - a)

/-- SW-N26s c2b: one reached version's `directory_pending_bindings` rows (`flatL`'s append arm at
the version's first item `t.2.1`; window `[a, e)`). -/
def versionAt (d a e : Nat) (t : Nat × Nat × ModelTables.NameMap) : List Row :=
  versionBindingsPartR d t.1 t.2.2 t.2.1 (a - t.2.1) (min (nameCount t.2.2) (e - t.2.1))

/-- SW-N26s c2b: `pendingBindingsPartR` without the history copy: the versions its window reaches,
read off the newest-first spine with remaining counts (`ObserveWindow.spineMeet`), each as
`flatL`'s append arm reads it (`FvapiProof.Store.N26Rows.pendingBindingsPartB_eq`). -/
def pendingBindingsPartB (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (_ a b : Nat) :
    List Row :=
  let h := pendingHist bucket
  (ObserveWindow.spineMeet nameCount a (a + (b - a)) h.newest h.size
    (pendingBindingsSize bucket) []).flatMap (versionAt d a (a + (b - a)))

/-- `directory_pending_bindings` rows `[p, p + k)` (`directoryPendingBindingsWindow`). -/
def directoryPendingBindingsRows (t : ModelTables.Core) (p k : Nat) : List Row :=
  ObserveWindow.flat t.directories (fun _ bucket => pendingBindingsSize bucket)
    pendingBindingsPartB p k

/-- A `bindings` row. -/
def bindRow (parent : Nat) (name : String) (e : Nat × Nat) (_ : Nat) : Row :=
  .binding parent name e.1

/-- One parent's `bindings` rows `[a, b)` (`bindPart`). -/
def bindPartR (parent : Nat) (m : ModelTables.NameMap) (_ a b : Nat) : List Row :=
  ObserveWindow.flat m ObserveWindow.entryCount (ObserveWindow.entryPart (bindRow parent)) a
    (b - a)

/-- `bindings` rows `[p, p + k)` (`bindingsWindow`). -/
def bindingsRows (t : ModelTables.Core) (p k : Nat) : List Row :=
  ObserveWindow.flat t.names (fun _ m => nameCount m) bindPartR p k

/-- `model` rows `[p, p + k)` (one row). -/
def modelRows (t : ModelTables.Core) (p k : Nat) : List Row := ([Row.model t].drop p).take k

/-- `counts` rows `[p, p + k)`. -/
def countsRows (counts : List ModelIO.Count) (p k : Nat) : List Row :=
  (((ModelObserve.sortCounts counts).drop p).take k).map Row.count

/-- `events` rows `[p, p + k)`: the retained buffer's own values (borrowed). -/
def eventsRows (events : Array Value) (p k : Nat) : List Row :=
  (events.extract p (p + k)).toList.map Row.event

/-- `acknowledgments` rows `[p, p + k)`, chronological. -/
def acksRows (acks : Hist Acknowledgment) (p k : Nat) : List Row :=
  (histSlice acks p (min (p + k) acks.size)).map Row.ack

/-- `accepted` rows `[p, p + k)`. -/
def acceptedRows (accepted : List String) (p k : Nat) : List Row :=
  ObserveWindow.idxValues Row.accepted p ((accepted.drop p).take k)

/-- A live inode entry's `files` row (file ordinal = 1 + its index). -/
def liveFileRow (_ : Nat) (e : Inode × Nat) (j : Nat) : Row := .file (1 + j) e.1

/-- A file row at ordinal `base + j`. -/
def fileRowAt (base j : Nat) (inode : Inode) : Row := .file (base + j) inode

/-- A file bucket's stable `files` rows `[a, b)`, ordinals from `base`. -/
def stableFilePartR (base _ : Nat) (bucket : List (ModelTables.FileSlot × Nat)) (s a b : Nat) :
    List Row :=
  ObserveWindow.idxValues (fileRowAt base) (s + a) (((stableImage bucket).drop a).take (b - a))

/-- A file bucket's pending `files` rows `[a, b)`, ordinals from `base`. -/
def pendingFilePartR (base _ : Nat) (bucket : List (ModelTables.FileSlot × Nat)) (s a b : Nat) :
    List Row :=
  match bucket with
  | (slot, _) :: _ => ObserveWindow.idxValues (fileRowAt base) (s + a) (histSlice slot.pending a b)
  | [] => []

/-- `files` rows `[p, p + k)` (`filesWindow`). -/
def filesRows (t : ModelTables.Core) (live stable p k : Nat) : List Row :=
  let a := ObserveWindow.flat t.inodes ObserveWindow.entryCount
    (ObserveWindow.entryPart liveFileRow) p k
  let b := ObserveWindow.flat t.files (fun _ bucket => (stableImage bucket).length)
    (stableFilePartR (live + 1)) (p - live) (k - a.length)
  let c := ObserveWindow.flat t.files (fun _ bucket => pendingSize bucket)
    (pendingFilePartR (live + stable + 1)) (p - live - stable) (k - a.length - b.length)
  a ++ b ++ c

/-- Data rows for chunks `j, j + 1, …` (`count` of them) of file ordinal `ord` (`chunkRun`). -/
def chunkRunR (ord length size n : Nat) : List UInt8 → Nat → Nat → List Row
  | _, _, 0 => []
  | rest, j, count + 1 =>
    .data ord (j * size) (n + j + 1) (rest, min size (length - j * size)) ::
      chunkRunR ord length size n (rest.drop size) (j + 1) count

/-- File `inode`'s data rows for its chunks `[a, b)` (`chunkItems`). -/
def chunkRowsR (ord : Nat) (inode : Inode) (size n a b : Nat) : List Row :=
  if inode.bytes.length = 0 ∨ size = 0 then
    if a = 0 ∧ 0 < b then [.data ord 0 (n + 1) (inode.bytes, inode.bytes.length)] else []
  else
    chunkRunR ord inode.bytes.length size n (inode.bytes.drop (a * size)) a (b - a)

/-- A bucket's files' data rows `[a, b)` (`filesChunks`). -/
def filesChunksR (size fbase pbase : Nat) (files : List Inode) (s c a b : Nat) : List Row :=
  ObserveWindow.flatCL (files.map fun f => ((), f)) (fun _ f => chunkCount f.bytes.length size)
    (fun _ _ => 1)
    (fun _ f s' c' a' b' => chunkRowsR (fbase + c + c') f size (pbase + s + s') a' b') a (b - a)

/-- SW-N26s c2b: one reached pending image's `data` rows (`flatCL`'s append arm: file ordinal
`fbase + c + t.1`, part ordinals from `pbase + s + t.2.1`; window `[a, e)`). -/
def imageAt (size fbase pbase s c a e : Nat) (t : Nat × Nat × Inode) : List Row :=
  chunkRowsR (fbase + c + t.1) t.2.2 size (pbase + s + t.2.1) (a - t.2.1)
    (min (chunkCount t.2.2.bytes.length size) (e - t.2.1))

/-- SW-N26s c2b: a file bucket's pending images' `data` rows `[a, b)` without the history copy
(`filesChunksR … (pendingImages bucket)`'s twin: `FvapiProof.Store.N26Rows.pendingChunksB_eq`). -/
def pendingChunksB (size fbase pbase : Nat) (bucket : List (ModelTables.FileSlot × Nat))
    (s c a b : Nat) : List Row :=
  match bucket with
  | (slot, _) :: _ =>
    (ObserveWindow.spineMeet (fun f => chunkCount f.bytes.length size) a (a + (b - a))
      slot.pending.newest slot.pending.size (pendingChunks size bucket) []).flatMap
      (imageAt size fbase pbase s c a (a + (b - a)))
  | [] => []

/-- `data` rows `[p, p + k)` (`dataWindow`): live, stable, then pending images' chunks. -/
def dataRows (t : ModelTables.Core) (size live stable liveParts stableParts p k : Nat) :
    List Row :=
  let a := ObserveWindow.flatC t.inodes (fun _ bucket => sumChunks size (liveFiles bucket))
    (fun _ bucket => (liveFiles bucket).length)
    (fun _ bucket => filesChunksR size 1 0 (liveFiles bucket)) p k
  let b := ObserveWindow.flatC t.files (fun _ bucket => sumChunks size (stableImage bucket))
    (fun _ bucket => (stableImage bucket).length)
    (fun _ bucket => filesChunksR size (live + 1) liveParts (stableImage bucket))
    (p - liveParts) (k - a.length)
  let c := ObserveWindow.flatC t.files (fun _ bucket => pendingChunks size bucket)
    (fun _ bucket => pendingSize bucket)
    (fun _ bucket => pendingChunksB size (live + stable + 1) (liveParts + stableParts) bucket)
    (p - liveParts - stableParts) (k - a.length - b.length)
  a ++ b ++ c

/-- Section `name`'s rows `[p, p + k)` from the frozen source (`sectionWindow`'s twin). -/
def sectionRows (m : Option ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : Regions) (name : String) (p k : Nat) :
    List Row :=
  match name with
  | "acknowledgments" => acksRows acks p k
  | "accepted" => acceptedRows accepted p k
  | _ =>
    match m with
    | none => []
    | some m =>
      let t := m.persistence.core
      match name with
      | "model" => modelRows t p k
      | "counts" => countsRows m.counts p k
      | "events" => eventsRows m.events p k
      | "inodes" => inodesRows t p k
      | "bindings" => bindingsRows t p k
      | "file_windows" => fileWindowsRows t r.live p k
      | "file_pending" => filePendingRows t (r.live + r.stable + 1) p k
      | "directory_windows" => directoryWindowsRows t p k
      | "directory_stable" => directoryStableRows t p k
      | "directory_pending" => directoryPendingRows t p k
      | "directory_pending_bindings" => directoryPendingBindingsRows t p k
      | "files" => filesRows t r.live r.stable p k
      | "data" => dataRows t size r.live r.stable r.liveParts r.stableParts p k
      | _ => []

/-- The first `n` rows' widths, summed (no list built). -/
def widthSum : Nat → List Row → Nat
  | 0, _ => 0
  | _, [] => 0
  | n + 1, r :: rs => r.width + widthSum n rs

end Fvapi.Store.ObserveRows
