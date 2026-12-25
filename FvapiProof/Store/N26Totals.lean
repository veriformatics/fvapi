import FvapiProof.Store.N26Data

/-! Store walks SW-N26b (b2h): each observation section's item count from the tables (one fold
per table, no item built) = the frozen section's length — the totals the descriptor advertises
and the pages bound. -/

namespace FvapiProof.Store.N26Totals

open Fvapi.Store Fvapi.Store.ModelTables Fvapi.Store.ObservePages
open Fvapi.Store.ObserveWindow (tableTotal flat flatC entryCount entryPart idxValues)
open FvapiProof.Store.N26Window FvapiProof.Store.N26Pages
open FvapiProof.Store.N26Sections (fileEntries stables pendingImgs pendingItemsFrom windowItems
  imageItems)
open FvapiProof.Store.N22Unique (Singletons)
open FvapiProof.Store.N26Size (sortedLive sortedFiles sortedDirs liveSeq)

theorem entries_length {κ β : Type} {cmp : κ → κ → Ordering}
    (m : Std.TreeMap κ (List (β × Nat)) cmp) :
    (ModelTables.entries m).length = tableTotal m entryCount := by
  rw [tableTotal_eq, entries_eq_map, List.length_map, List.length_flatMap]
  simp only [List.length_map, entryCount]

theorem imageItems_length : ∀ (n : Nat) (l : List Inode), (imageItems n l).length = l.length
  | _, [] => rfl
  | n, _ :: l => by simp only [imageItems, List.length_cons, imageItems_length (n + 1) l]

theorem windowItems_length : ∀ (n : Nat) (ws : List FileWindow),
    (windowItems n ws).length = ws.length
  | _, [] => rfl
  | n, w :: ws => by
    cases hs : w.stable with
    | none => simp only [windowItems, hs, List.length_cons, windowItems_length n ws]
    | some inode => simp only [windowItems, hs, List.length_cons, windowItems_length (n + 1) ws]

/-- The live image count. -/
theorem live_total {t : Core} (wf : t.WF) (s : Singletons t) :
    tableTotal t.inodes entryCount = (sortedLive t.project).length := by
  rw [FvapiProof.Store.N26Build.sortedLive_eq wf s, liveSeq, List.length_map, entries_length]

/-- `inodes`. -/
theorem inodes_total {t : Core} (wf : t.WF) (s : Singletons t) :
    tableTotal t.inodes entryCount = (imageItems 1 (sortedLive t.project)).length := by
  rw [imageItems_length, live_total wf s]

/-- `file_windows`. -/
theorem fileWindows_total {t : Core} (s : Singletons t) (n : Nat) :
    tableTotal t.files entryCount = (windowItems n (sortedFiles t.project)).length := by
  rw [windowItems_length, FvapiProof.Store.N26Build.sortedFiles_eq s, List.length_map,
    entries_length]

/-- `directory_windows`. -/
theorem dirWindows_total {t : Core} (s : Singletons t) :
    tableTotal t.directories entryCount = ((sortedDirs t.project).map fun a =>
      Fvapi.Json.Value.object [("directory", .int a.directory), ("stable", .int a.stable.length),
        ("pending", .int a.pending.length)]).length :=
  total_of_window (directoryWindowsWindow t) _ _ (directoryWindowsWindow_eq s) (fun k => by
    rw [directoryWindowsWindow, flat_length (entrySlices dirWinItem), Nat.sub_zero])

/-- `directory_stable`. -/
theorem dirStable_total {t : Core} (s : Singletons t) :
    tableTotal t.directories (fun _ bucket => nameCount (stableRoot bucket)) =
      ((sortedDirs t.project).flatMap fun a =>
        (ModelObserve.sortBindings a.stable).zipIdx.map fun b =>
          Fvapi.Json.Value.object [("directory", .int a.directory), ("position", .int b.snd),
            ("binding", ModelObserve.bindingValue b.fst)]).length :=
  total_of_window (directoryStableWindow t) _ _ (directoryStableWindow_eq s) (fun k => by
    rw [directoryStableWindow, flat_length stableSlices, Nat.sub_zero])

theorem versionsSlices : Slices (fun (_ : Nat) bucket => (pendingHist bucket).size) versionsPart :=
  { length := fun d bucket s' => by
      simp only [versionsPart, idxValues_length, histSlice_eq _ 0 _ (Nat.le_refl _),
        List.drop_zero, Nat.sub_zero, List.length_take, Hist.toList_def, List.length_reverse,
        ← (pendingHist bucket).size_eq, Nat.min_self]
    slice := fun d bucket s' a b hab hb => by
      simp only [versionsPart, histSlice_all, idxValues_drop, idxValues_take,
        histSlice_eq _ a b hb, Nat.zero_add] }

/-- `directory_pending`. -/
theorem dirPending_total {t : Core} (s : Singletons t) :
    tableTotal t.directories (fun _ bucket => (pendingHist bucket).size) =
      ((sortedDirs t.project).flatMap fun a =>
        a.pending.zipIdx.map fun v => Fvapi.Json.Value.object [("directory", .int a.directory),
          ("version", .int v.snd), ("count", .int v.fst.length)]).length :=
  total_of_window (directoryPendingWindow t) _ _ (directoryPendingWindow_eq s) (fun k => by
    rw [directoryPendingWindow, flat_length versionsSlices, Nat.sub_zero])

/-- `directory_pending_bindings`. -/
theorem dirPendingBindings_total {t : Core} (s : Singletons t) :
    tableTotal t.directories (fun _ bucket => pendingBindingsSize bucket) =
      ((sortedDirs t.project).flatMap fun a =>
        a.pending.zipIdx.flatMap fun v => (ModelObserve.sortBindings v.fst).zipIdx.map fun b =>
          Fvapi.Json.Value.object [("directory", .int a.directory), ("version", .int v.snd),
            ("position", .int b.snd), ("binding", ModelObserve.bindingValue b.fst)]).length :=
  total_of_window (directoryPendingBindingsWindow t) _ _ (directoryPendingBindingsWindow_eq s)
    (fun k => by
      rw [directoryPendingBindingsWindow, flat_length pendingBindingsSlices, Nat.sub_zero])

/-- The stable image count. -/
theorem stable_total {t : Core} (s : Singletons t) :
    tableTotal t.files (fun _ bucket => (stableImage bucket).length) =
      (stables (sortedFiles t.project)).length := by
  have law : Slices (fun (_ : Nat) bucket => (stableImage bucket).length) (stableFilePart 0) :=
    listSlices (fun _ bucket => stableImage bucket) (fun j inode => fileItem (0 + j) inode)
  have h := total_of_window (fun p k => flat t.files (fun _ bucket => (stableImage bucket).length)
    (stableFilePart 0) p k) _ _ (stableFiles_eq s 0) (fun k => by
      rw [flat_length law, Nat.sub_zero])
  rw [h, idxValues_length]

/-- The pending image count. -/
theorem pending_total {t : Core} (s : Singletons t) :
    tableTotal t.files (fun _ bucket => pendingSize bucket) =
      (pendingImgs (sortedFiles t.project)).length := by
  have h := total_of_window (fun p k => flat t.files (fun _ bucket => pendingSize bucket)
    (pendingFilePart 0) p k) _ _ (pendingFiles_eq s 0) (fun k => by
      rw [flat_length (pendingFileSlices 0), Nat.sub_zero])
  rw [h, idxValues_length]

/-- `bindings`. -/
theorem bindings_total {t : Core} (s : Singletons t) :
    tableTotal t.names (fun _ m => nameCount m) =
      ((ModelObserve.sortBindings t.project.live.bindings).map ModelObserve.bindingValue).length :=
  total_of_window (bindingsWindow t) _ _ (bindingsWindow_eq s) (fun k => by
    rw [bindingsWindow, flat_length bindSlices, Nat.sub_zero])

/-- `file_pending`. -/
theorem filePending_total {t : Core} (s : Singletons t) (base : Nat) :
    tableTotal t.files (fun _ bucket => pendingSize bucket) =
      (pendingItemsFrom base (sortedFiles t.project)).length :=
  total_of_window (filePendingWindow t base) _ _ (filePendingWindow_eq s base) (fun k => by
    rw [filePendingWindow, flat_length (pendingSlices base), Nat.sub_zero])

open FvapiProof.Store.N26Data (dataTriples pairF chunkSlices sumChunks_eq pendingChunks_eq)

/-- The live images' parts at chunk size `size`. -/
theorem liveParts_total {t : Core} (wf : t.WF) (s : Singletons t) (size : Nat) :
    tableTotal t.inodes (fun _ bucket => sumChunks size (liveFiles bucket)) =
      (dataTriples (fileEntries 1 (sortedLive t.project)) size).length := by
  have law : SlicesC (fun (_ : Nat) bucket => sumChunks size (liveFiles bucket))
      (fun _ bucket => filesChunks size 1 0 (liveFiles bucket)) :=
    nestedC_slices (fun _ bucket => (liveFiles bucket).map fun f => ((), f))
      (fun _ _ s c => chunkSlices size 1 0 s c)
      (fun _ bucket => by rw [sumChunks_eq, List.map_map]; rfl)
  have h := total_of_window (fun p k => flatC t.inodes
    (fun _ bucket => sumChunks size (liveFiles bucket))
    (fun _ bucket => (liveFiles bucket).length)
    (fun _ bucket => filesChunks size 1 0 (liveFiles bucket)) p k) _ _
    (FvapiProof.Store.N26Data.liveData_eq wf s size) (fun k => by
      rw [flatC_length law, Nat.sub_zero])
  rw [h, idxValues_length]

/-- The stable images' parts. -/
theorem stableParts_total {t : Core} (s : Singletons t) (size : Nat) :
    tableTotal t.files (fun _ bucket => sumChunks size (stableImage bucket)) =
      (dataTriples (fileEntries 1 (stables (sortedFiles t.project))) size).length := by
  have law : SlicesC (fun (_ : Nat) bucket => sumChunks size (stableImage bucket))
      (fun _ bucket => filesChunks size 1 0 (stableImage bucket)) :=
    nestedC_slices (fun _ bucket => (stableImage bucket).map fun f => ((), f))
      (fun _ _ s c => chunkSlices size 1 0 s c)
      (fun _ bucket => by rw [sumChunks_eq, List.map_map]; rfl)
  have h := total_of_window (fun p k => flatC t.files
    (fun _ bucket => sumChunks size (stableImage bucket))
    (fun _ bucket => (stableImage bucket).length)
    (fun _ bucket => filesChunks size 1 0 (stableImage bucket)) p k) _ _
    (FvapiProof.Store.N26Data.stableData_eq s size 1 0) (fun k => by
      rw [flatC_length law, Nat.sub_zero])
  rw [h, idxValues_length]

/-- The pending images' parts. -/
theorem pendingParts_total {t : Core} (s : Singletons t) (size : Nat) :
    tableTotal t.files (fun _ bucket => pendingChunks size bucket) =
      (dataTriples (fileEntries 1 (pendingImgs (sortedFiles t.project))) size).length := by
  have law : SlicesC (fun (_ : Nat) bucket => pendingChunks size bucket)
      (fun _ bucket => filesChunks size 1 0 (pendingImages bucket)) :=
    nestedC_slices (fun _ bucket => (pendingImages bucket).map fun f => ((), f))
      (fun _ _ s c => chunkSlices size 1 0 s c)
      (fun _ bucket => by rw [pendingChunks_eq, List.map_map]; rfl)
  have h := total_of_window (fun p k => flatC t.files (fun _ bucket => pendingChunks size bucket)
    (fun _ bucket => pendingSize bucket)
    (fun _ bucket => filesChunks size 1 0 (pendingImages bucket)) p k) _ _
    (FvapiProof.Store.N26Data.pendingData_eq s size 1 0) (fun k => by
      rw [flatC_length law, Nat.sub_zero])
  rw [h, idxValues_length]

/-- A file list's part count does not depend on its first ordinal. -/
theorem dataTriples_length (size n m : Nat) (files : List Inode) :
    (dataTriples (fileEntries n files) size).length =
      (dataTriples (fileEntries m files) size).length := by
  rw [FvapiProof.Store.N26Data.dataTriples_entries_length,
    FvapiProof.Store.N26Data.dataTriples_entries_length]

end FvapiProof.Store.N26Totals
