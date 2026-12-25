import FvapiProof.Store.N26Window
import FvapiProof.Store.N26Sections
import Fvapi.Store.ObservePages

/-! Store walks SW-N26b (b2b): each page window read from the keyed tables = the slice of the
frozen eager sections (`N26Sections.sectionsR` over the projection) under the runtime identity
invariant. -/

namespace FvapiProof.Store.N26Pages

open Fvapi.Store Fvapi.Store.ModelTables Fvapi.Store.ObservePages
open FvapiProof.Store.N26Sections FvapiProof.Store.N26Window
open FvapiProof.Store.N22Unique (Singletons)
open FvapiProof.Store.N26Size (sortedLive sortedFiles sortedDirs liveSeq)
open Fvapi.Store.ObserveWindow (idxValues entryCount entryPart flat flatL)
open Fvapi.Json (Value)
open FvapiProof.Store.N22Unique (Single)

theorem imageValues_eq : ∀ (n : Nat) (l : List Inode), imageValues n l = imageItems n l
  | _, [] => rfl
  | n, a :: l => by
    simp only [imageValues, imageItems, imageValues_eq (n + 1) l]
    rfl

theorem imageItems_drop : ∀ (n p : Nat) (l : List Inode),
    (imageItems n l).drop p = imageItems (n + p) (l.drop p)
  | n, 0, l => by simp
  | n, p + 1, [] => by simp [imageItems]
  | n, p + 1, a :: l => by
    simp only [imageItems, List.drop_succ_cons]
    rw [imageItems_drop (n + 1) p l, Nat.add_right_comm, Nat.add_assoc]

theorem imageItems_take : ∀ (n k : Nat) (l : List Inode),
    (imageItems n l).take k = imageItems n (l.take k)
  | n, 0, l => by simp [imageItems]
  | n, k + 1, [] => by simp [imageItems]
  | n, k + 1, a :: l => by
    simp only [imageItems, List.take_succ_cons]
    rw [imageItems_take (n + 1) k l]

theorem rows_snd {β : Type} (m : Std.TreeMap Nat (List (β × Nat)) compare) :
    (rows m).map (·.2) = (entries m).map (·.1.2) := by
  simp only [rows, entries, List.map_flatMap, List.map_map, Function.comp_def]

/-- SW-N26b, `inodes`: the page window over the live table = the frozen section's slice. -/
theorem inodesWindow_eq {t : Core} (wf : t.WF) (s : Singletons t) (p k : Nat) :
    inodesWindow t p k = ((imageItems 1 (sortedLive t.project)).drop p).take k := by
  unfold inodesWindow
  rw [window_eq, imageValues_eq, imageItems_drop, imageItems_take,
    FvapiProof.Store.N26Build.sortedLive_eq wf s]
  simp only [liveSeq, ← rows_snd, List.map_drop, List.map_take]
  rw [Nat.add_comm 1 p]

theorem imageValue_eq (n : Nat) (inode : Inode) : imageValue n inode = imageItem n inode := rfl

theorem windowValues_eq : ∀ (n : Nat) (ws : List FileWindow), windowValues n ws = windowItems n ws
  | _, [] => rfl
  | n, w :: ws => by
    cases hs : w.stable with
    | none => simp only [windowValues, windowItems, hs, windowValues_eq n ws]
    | some inode =>
      simp only [windowValues, windowItems, hs, windowValues_eq (n + 1) ws, imageValue_eq]

theorem windowItems_take : ∀ (n k : Nat) (ws : List FileWindow),
    (windowItems n ws).take k = windowItems n (ws.take k)
  | n, 0, ws => by simp [windowItems]
  | n, k + 1, [] => by simp [windowItems]
  | n, k + 1, w :: ws => by
    cases hs : w.stable with
    | none => simp only [windowItems, hs, List.take_succ_cons, windowItems_take n k ws]
    | some inode => simp only [windowItems, hs, List.take_succ_cons, windowItems_take (n + 1) k ws]

theorem windowItems_drop : ∀ (n p : Nat) (ws : List FileWindow),
    (windowItems n ws).drop p = windowItems (n + (stables (ws.take p)).length) (ws.drop p)
  | n, 0, ws => by simp [stables]
  | n, p + 1, [] => by simp [windowItems, stables]
  | n, p + 1, w :: ws => by
    cases hs : w.stable with
    | none =>
      simp only [windowItems, hs, List.drop_succ_cons, List.take_succ_cons, windowItems_drop n p ws]
      simp [stables, hs]
    | some inode =>
      simp only [windowItems, hs, List.drop_succ_cons, List.take_succ_cons,
        windowItems_drop (n + 1) p ws]
      simp [stables, hs, Nat.add_assoc, Nat.add_comm 1]

theorem foldl_count {α β : Type} (f : α → Option β) : ∀ (l : List α) (c : Nat),
    l.foldl (fun c r => if (f r).isSome then c + 1 else c) c = c + (l.filterMap f).length
  | [], c => by simp
  | a :: l, c => by
    rw [List.foldl_cons, foldl_count f l]
    cases h : f a <;> simp [h, Nat.add_assoc, Nat.add_comm 1]

theorem rows_fileValue (m : Std.TreeMap Nat (List (FileSlot × Nat)) compare) :
    (rows m).map (fun r => Core.fileValue ((r.1, r.2), 0)) = (entries m).map Core.fileValue := by
  simp only [rows, entries, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

/-- SW-N26b, `file_windows`: the page window over the file table = the frozen section's slice. -/
theorem fileWindowsWindow_eq {t : Core} (s : Singletons t) (p k : Nat) :
    fileWindowsWindow t (sortedLive t.project).length p k =
      ((windowItems ((sortedLive t.project).length + 1) (sortedFiles t.project)).drop p).take k :=
    by
  unfold fileWindowsWindow
  rw [window_eq, windowItems_drop, windowItems_take, windowValues_eq,
    FvapiProof.Store.N26Build.sortedFiles_eq s, ← rows_fileValue]
  simp only [List.map_drop, List.map_take]
  congr 2
  rw [foldl_count (fun (r : Nat × FileSlot) => r.2.stable), Nat.zero_add, stables, ← List.map_take,
    List.filterMap_map]
  rfl

theorem reverse_take {α : Type} (X : List α) (n : Nat) :
    (X.take n).reverse = X.reverse.drop (X.length - n) := by
  conv => rhs; rw [← List.take_append_drop n X]
  rw [List.reverse_append, List.drop_left' (by simp)]

theorem histSlice_eq {α : Type} (h : Hist α) (a b : Nat) (hb : b ≤ h.size) :
    histSlice h a b = (h.toList.drop a).take (b - a) := by
  unfold histSlice
  have hl : (h.newest.drop (h.size - b)).length = b := by
    rw [List.length_drop, ← h.size_eq]
    omega
  have e : (h.newest.drop (h.size - b)).reverse = h.toList.take b := by
    rw [← Hist.take_eq]
    rfl
  rw [reverse_take, hl, e]
  by_cases hab : a ≤ b
  · have e2 : b - (b - a) = a := by omega
    rw [e2, List.drop_take]
  · have e2 : b - a = 0 := by omega
    simp [e2]

theorem histSlice_all {α : Type} (h : Hist α) : histSlice h 0 h.size = h.toList := by
  rw [histSlice_eq h 0 h.size (Nat.le_refl _), List.drop_zero, Nat.sub_zero, List.take_of_length_le]
  rw [Hist.toList_def, List.length_reverse, h.size_eq]
  exact Nat.le_refl _

theorem pendValues_length (w : Nat) : ∀ (n j : Nat) (l : List Inode),
    (pendValues w n j l).length = l.length
  | _, _, [] => rfl
  | n, j, _ :: l => by
    simp only [pendValues, List.length_cons, pendValues_length w (n + 1) (j + 1) l]

theorem pendValues_drop (w : Nat) : ∀ (n j d : Nat) (l : List Inode),
    (pendValues w n j l).drop d = pendValues w (n + d) (j + d) (l.drop d)
  | n, j, 0, l => by simp
  | n, j, d + 1, [] => by simp [pendValues]
  | n, j, d + 1, a :: l => by
    simp only [pendValues, List.drop_succ_cons]
    rw [pendValues_drop w (n + 1) (j + 1) d l]
    simp only [Nat.add_right_comm, Nat.add_assoc]

theorem pendValues_take (w : Nat) : ∀ (n j m : Nat) (l : List Inode),
    (pendValues w n j l).take m = pendValues w n j (l.take m)
  | n, j, 0, l => by simp [pendValues]
  | n, j, m + 1, [] => by simp [pendValues]
  | n, j, m + 1, a :: l => by
    simp only [pendValues, List.take_succ_cons]
    rw [pendValues_take w (n + 1) (j + 1) m l]

theorem rowItems_zipIdx (w : Nat) : ∀ (n j : Nat) (l : List Inode),
    rowItems w n (l.zipIdx j) = pendValues w n j l
  | _, _, [] => rfl
  | n, j, a :: l => by
    simp only [List.zipIdx_cons, rowItems, pendValues, rowItems_zipIdx w (n + 1) (j + 1) l]
    rfl

/-- The `file_pending` read's entry sizes + slices. -/
theorem pendingSlices (base : Nat) :
    Slices (fun (_ : Nat) bucket => pendingSize bucket) (pendingPart base) where
  length key x s := by
    cases x with
    | nil => rfl
    | cons e l =>
      simp only [pendingSize, pendingPart, pendValues_length,
        histSlice_eq e.1.pending 0 e.1.pending.size (Nat.le_refl _), List.drop_zero, Nat.sub_zero,
        List.length_take, Hist.toList_def, List.length_reverse, ← e.1.pending.size_eq, Nat.min_self]
  slice key x s a b hab hb := by
    cases x with
    | nil =>
      have h1 : b = 0 := by simpa [pendingSize] using hb
      have h2 : a = 0 := by omega
      subst h1
      subst h2
      rfl
    | cons e l =>
      simp only [pendingSize, pendingPart] at hb ⊢
      rw [histSlice_all, pendValues_drop, pendValues_take, histSlice_eq e.1.pending a b hb]
      simp only [Nat.add_zero, Nat.zero_add]

theorem pendingSize_cons (e : FileSlot × Nat) (l : List (FileSlot × Nat)) :
    pendingSize (e :: l) = e.1.pending.size := rfl

theorem pendingPart_cons (base key : Nat) (e : FileSlot × Nat) (l : List (FileSlot × Nat))
    (s a b : Nat) :
    pendingPart base key (e :: l) s a b =
      pendValues key (base + s + a) a (histSlice e.1.pending a b) := rfl

theorem pendingSize_nil : pendingSize [] = 0 := rfl

theorem pendingPart_nil (base key s a b : Nat) : pendingPart base key [] s a b = [] := rfl

/-- The file table's read = the frozen `file_pending` items over its windows. -/
theorem pending_flatAll (base : Nat) : ∀ (l : List (Nat × List (FileSlot × Nat))) (s : Nat),
    (∀ kv ∈ l, kv.2.length ≤ 1) →
    flatAll (fun (_ : Nat) bucket => pendingSize bucket) (pendingPart base) s l =
      pendingItemsFrom (base + s)
        ((l.flatMap fun kv => kv.2.map fun e => ((kv.1, e.1), e.2)).map Core.fileValue)
  | [], _, _ => by simp [flatAll, pendingItemsFrom]
  | kv :: l, s, single => by
    have rest := pending_flatAll base l
    match kv, single kv (List.mem_cons_self) with
    | (key, []), _ =>
      simp only [flatAll, pendingSize_nil, pendingPart_nil, List.flatMap_cons, List.map_nil,
        List.nil_append, Nat.add_zero]
      exact rest s fun kv' h => single kv' (List.mem_cons_of_mem _ h)
    | (key, [e]), _ =>
      simp only [flatAll, pendingSize_cons, pendingPart_cons, List.flatMap_cons, List.map_cons,
        List.map_nil, List.cons_append, pendingItemsFrom, Core.fileValue, Hist.map_eq, List.map_id]
      rw [histSlice_all, rowItems_zipIdx, rest (s + e.1.pending.size)
        fun kv' h => single kv' (List.mem_cons_of_mem _ h)]
      simp only [Nat.add_zero, List.nil_append, List.length_zipIdx, Hist.toList_def,
        List.length_reverse, ← e.1.pending.size_eq, Nat.add_assoc]
    | (key, _ :: _ :: _), h => simp at h

/-- SW-N26b, `file_pending`: the page window over the file table = the frozen section's slice. -/
theorem filePendingWindow_eq {t : Core} (s : Singletons t) (base p k : Nat) :
    filePendingWindow t base p k =
      ((pendingItemsFrom base (sortedFiles t.project)).drop p).take k := by
  unfold filePendingWindow
  rw [flat_eq (pendingSlices base), FvapiProof.Store.N26Build.sortedFiles_eq s,
    pending_flatAll base t.files.toList 0 (fun kv h => s.files kv.1 kv.2
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h))]
  rfl

theorem nameCount_foldl : ∀ (l : List (String × List (Nat × Nat))) (c : Nat),
    l.foldl (fun c kv => c + kv.2.length) c =
      c + (l.flatMap fun kv => kv.2.map fun e => ((kv.1, e.1), e.2)).length
  | [], c => by simp
  | kv :: l, c => by
    rw [List.foldl_cons, nameCount_foldl l, List.flatMap_cons, List.length_append, List.length_map]
    omega

theorem nameCount_eq (m : NameMap) : nameCount m = (entries m).length := by
  unfold nameCount entries
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact (nameCount_foldl m.toList 0).trans (Nat.zero_add _)

theorem entries_eq_map {κ β : Type} {cmp : κ → κ → Ordering}
    (m : Std.TreeMap κ (List (β × Nat)) cmp) :
    entries m = (m.toList.flatMap fun kv => kv.2.map fun e => (kv.1, e)).map
      fun ke => ((ke.1, ke.2.1), ke.2.2) := by
  simp only [entries, List.map_flatMap, List.map_map, Function.comp_def]

theorem version_length (d : Nat) (m : NameMap) : (Core.version d m).length = nameCount m := by
  simp only [Core.version, sortE, List.length_map, List.length_mergeSort, nameCount_eq]

/-- A name root read one item per entry = its entries' items, indexed in order. -/
theorem entries_items {γ : Type} (m : NameMap) (g : String → Nat × Nat → Nat → γ) :
    flatAll entryCount (entryPart g) 0 m.toList =
      ((entries m).zipIdx).map fun xj => g xj.1.1.1 (xj.1.1.2, xj.1.2) xj.2 := by
  rw [entry_flatAll, idxValues_zipIdx, entries_eq_map, List.zipIdx_map, List.map_map]
  rfl

theorem nameCount_items {γ : Type} (m : NameMap) (g : String → Nat × Nat → Nat → γ) :
    nameCount m = (flatAll entryCount (entryPart g) 0 m.toList).length := by
  rw [entries_items, List.length_map, List.length_zipIdx, nameCount_eq]

theorem stableSlices : Slices (fun (_ : Nat) bucket => nameCount (stableRoot bucket)) stablePart :=
  nested_slices stableRoot (fun d => entrySlices (stableItem d))
    (fun _ _ => nameCount_items _ _)

theorem flat_empty {γ : Type} (g : String → Nat × Nat → Nat → γ) (a n : Nat) :
    flat ({} : NameMap) entryCount (entryPart g) a n = [] := by
  rfl

/-- SW-N26b, `directory_stable`: the page window over the directory table = the frozen section's
slice. -/
theorem directoryStableWindow_eq {t : Core} (s : Singletons t) (p k : Nat) :
    directoryStableWindow t p k = (((sortedDirs t.project).flatMap fun a =>
      (ModelObserve.sortBindings a.stable).zipIdx.map fun b =>
        Value.object [("directory", .int a.directory), ("position", .int b.snd),
          ("binding", ModelObserve.bindingValue b.fst)]).drop p).take k := by
  unfold directoryStableWindow
  rw [flat_eq stableSlices, FvapiProof.Store.N26Build.sortedDirs_eq s, List.flatMap_map]
  congr 2
  refine head_flatAll (fun _ e => Single e.1.stable) _ _ _ (fun d s' => flat_empty _ _ _)
    (fun d e s' single => ?_) t.directories.toList 0
    (fun kv h => s.directories kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h))
    (fun kv h e he => (s.versions kv.1 kv.2
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h) e he).1)
  show flat e.1.stable entryCount (entryPart (stableItem d)) 0 (nameCount e.1.stable - 0) = _
  rw [nested_full e.1.stable (entrySlices (stableItem d)) _ (nameCount_items _ _), entries_items,
    Core.directoryValue, FvapiProof.Store.N26Build.sortVersion_eq d e.1.stable single,
    List.zipIdx_map, List.map_map]
  rfl

/-- SW-N26b, `directory_windows`: the page window over the directory table = the frozen
section's slice. -/
theorem directoryWindowsWindow_eq {t : Core} (s : Singletons t) (p k : Nat) :
    directoryWindowsWindow t p k = (((sortedDirs t.project).map fun a =>
      Value.object [("directory", .int a.directory), ("stable", .int a.stable.length),
        ("pending", .int a.pending.length)]).drop p).take k := by
  unfold directoryWindowsWindow
  rw [flat_eq (entrySlices dirWinItem), FvapiProof.Store.N26Build.sortedDirs_eq s, entry_flatAll,
    idxValues_const (fun (j : Nat) (ke : Nat × (DirSlot × Nat)) => dirWinItem ke.1 ke.2 j)
      (fun ke => dirWinItem ke.1 ke.2 0) (fun _ _ => rfl), entries_eq_map,
    List.map_map, List.map_map]
  congr 2
  apply List.map_congr_left
  intro ke _
  simp only [Function.comp_def, Core.directoryValue, version_length, Hist.map_eq, List.length_map,
    Hist.toList_def, List.length_reverse, ← ke.2.1.pending.size_eq, dirWinItem]

/-- SW-N26b, `directory_pending`: the page window over the directory table = the frozen section's
slice. -/
theorem directoryPendingWindow_eq {t : Core} (s : Singletons t) (p k : Nat) :
    directoryPendingWindow t p k = (((sortedDirs t.project).flatMap fun a =>
      a.pending.zipIdx.map fun v => Value.object [("directory", .int a.directory),
        ("version", .int v.snd), ("count", .int v.fst.length)]).drop p).take k := by
  have law : Slices (fun (_ : Nat) bucket => (pendingHist bucket).size) versionsPart :=
    { length := fun d bucket s' => by
        simp only [versionsPart, idxValues_length, histSlice_eq _ 0 _ (Nat.le_refl _),
          List.drop_zero, Nat.sub_zero, List.length_take, Hist.toList_def, List.length_reverse,
          ← (pendingHist bucket).size_eq, Nat.min_self]
      slice := fun d bucket s' a b hab hb => by
        simp only [versionsPart, histSlice_all, idxValues_drop, idxValues_take,
          histSlice_eq _ a b hb, Nat.zero_add] }
  unfold directoryPendingWindow
  rw [flat_eq law, FvapiProof.Store.N26Build.sortedDirs_eq s, List.flatMap_map]
  congr 2
  refine head_flatAll (fun _ _ => True) _ _ _ (fun d s' => rfl) (fun d e s' _ => ?_)
    t.directories.toList 0
    (fun kv h => s.directories kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h))
    (fun _ _ _ _ => trivial)
  show idxValues (versionItem d) 0 (histSlice e.1.pending 0 e.1.pending.size) = _
  rw [histSlice_all, idxValues_zipIdx, Core.directoryValue, Hist.map_eq, List.zipIdx_map,
    List.map_map]
  apply List.map_congr_left
  intro vj _
  simp only [Function.comp_def, Prod.map, id, version_length, versionItem]

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr_mem l fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem mem_zipIdx_fst {α : Type} : ∀ {l : List α} {j : Nat} {x : α × Nat},
    x ∈ l.zipIdx j → x.1 ∈ l
  | [], _, _, h => by simp at h
  | a :: l, j, x, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zipIdx_fst h)

theorem foldl_sum {α : Type} (f : α → Nat) : ∀ (l : List α) (c : Nat),
    l.foldl (fun c v => c + f v) c = c + (l.map f).sum
  | [], c => by simp
  | a :: l, c => by
    rw [List.foldl_cons, foldl_sum f l, List.map_cons, List.sum_cons]
    omega

theorem bindSlices : Slices (fun (_ : Nat) (m : NameMap) => nameCount m) bindPart :=
  nested_slices (fun m : NameMap => m) (fun parent => entrySlices (bindItem parent))
    (fun _ _ => nameCount_items _ _)

/-- SW-N26b, `bindings`: the page window over the name table = the frozen section's slice. -/
theorem bindingsWindow_eq {t : Core} (s : Singletons t) (p k : Nat) :
    bindingsWindow t p k = (((ModelObserve.sortBindings t.project.live.bindings).map
      ModelObserve.bindingValue).drop p).take k := by
  unfold bindingsWindow
  rw [flat_eq bindSlices, FvapiProof.Store.N26Build.sortLive_eq s, List.map_map,
    flatAll_indep _ _ (fun _ _ _ => rfl)]
  congr 2
  unfold nameEntries
  rw [List.map_flatMap]
  congr 1
  funext kv
  show flat kv.2 entryCount (entryPart (bindItem kv.1)) 0 (nameCount kv.2 - 0) = _
  rw [nested_full kv.2 (entrySlices (bindItem kv.1)) _ (nameCount_items _ _), entry_flatAll,
    idxValues_const (fun (j : Nat) (ke : String × (Nat × Nat)) => bindItem kv.1 ke.1 ke.2 j)
      (fun ke => bindItem kv.1 ke.1 ke.2 0) (fun _ _ => rfl), entries_eq_map, List.map_map,
    List.map_map]
  rfl

theorem versionBindingsSlices (d : Nat) :
    Slices (fun (_ : Nat) (v : NameMap) => nameCount v) (versionBindingsPart d) :=
  nested_slices (fun v : NameMap => v) (fun j => entrySlices (pendingBindingItem d j))
    (fun _ _ => nameCount_items _ _)

theorem histIndexed_eq {α : Type} (h : Hist α) : histIndexed h = h.toList.zipIdx.map Prod.swap := by
  simp only [histIndexed, Hist.map_eq, List.map_id]

theorem zipIdx_map_fst {α β : Type} (f : α → β) : ∀ (l : List α) (j : Nat),
    (l.zipIdx j).map (fun e => f e.1) = l.map f
  | [], _ => rfl
  | a :: l, j => by rw [List.zipIdx_cons, List.map_cons, List.map_cons, zipIdx_map_fst f l (j + 1)]

theorem pendingBindingsSize_eq (d : Nat) (bucket : List (DirSlot × Nat)) :
    pendingBindingsSize bucket = (flatAll (fun (_ : Nat) (v : NameMap) => nameCount v)
      (versionBindingsPart d) 0 (histIndexed (pendingHist bucket))).length := by
  rw [flatAll_length (versionBindingsSlices d), histIndexed_eq]
  simp only [List.map_map, Function.comp_def, Prod.snd_swap]
  rw [zipIdx_map_fst nameCount]
  simp only [Hist.toList_def, List.map_reverse, List.sum_reverse]
  unfold pendingBindingsSize
  rw [foldl_sum, Nat.zero_add]

theorem pendingHist_cons (e : DirSlot × Nat) (l : List (DirSlot × Nat)) :
    pendingHist (e :: l) = e.1.pending := rfl

theorem pendingBindingsSlices :
    Slices (fun (_ : Nat) bucket => pendingBindingsSize bucket) pendingBindingsPart :=
  nestedL_slices (fun bucket => histIndexed (pendingHist bucket)) versionBindingsSlices
    pendingBindingsSize_eq

theorem version_items (d j : Nat) (v : NameMap) (single : Single v) :
    versionBindingsPart d j v 0 0 (nameCount v) =
      (ModelObserve.sortBindings (Core.version d v)).zipIdx.map fun b =>
        Value.object [("directory", .int d), ("version", .int j), ("position", .int b.snd),
          ("binding", ModelObserve.bindingValue b.fst)] := by
  show flat v entryCount (entryPart (pendingBindingItem d j)) 0 (nameCount v - 0) = _
  rw [nested_full v (entrySlices (pendingBindingItem d j)) _ (nameCount_items _ _), entries_items,
    FvapiProof.Store.N26Build.sortVersion_eq d v single, List.zipIdx_map, List.map_map]
  rfl

/-- SW-N26b, `directory_pending_bindings`: the page window over the directory table = the frozen
section's slice. -/
theorem directoryPendingBindingsWindow_eq {t : Core} (s : Singletons t) (p k : Nat) :
    directoryPendingBindingsWindow t p k = (((sortedDirs t.project).flatMap fun a =>
      a.pending.zipIdx.flatMap fun v => (ModelObserve.sortBindings v.fst).zipIdx.map fun b =>
        Value.object [("directory", .int a.directory), ("version", .int v.snd),
          ("position", .int b.snd), ("binding", ModelObserve.bindingValue b.fst)]).drop p).take
      k := by
  unfold directoryPendingBindingsWindow
  rw [flat_eq pendingBindingsSlices, FvapiProof.Store.N26Build.sortedDirs_eq s, List.flatMap_map]
  congr 2
  refine head_flatAll (fun _ e => ∀ v ∈ e.1.pending, Single v) _ _ _ (fun d s' => rfl)
    (fun d e s' single => ?_) t.directories.toList 0
    (fun kv h => s.directories kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h))
    (fun kv h e he => (s.versions kv.1 kv.2
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h) e he).2)
  show flatL (histIndexed (pendingHist [e])) (fun _ v => nameCount v) (versionBindingsPart d) 0
    (pendingBindingsSize [e] - 0) = _
  rw [nestedL_full _ (versionBindingsSlices d) _ (pendingBindingsSize_eq d [e]),
    flatAll_indep _ _ (fun _ _ _ => rfl), pendingHist_cons, histIndexed_eq, List.flatMap_map,
    Core.directoryValue,
    Hist.map_eq, List.zipIdx_map, List.flatMap_map]
  apply flatMap_congr_mem
  intro x hx
  exact version_items d x.2 x.1 (single x.1 ((Hist.mem_toList x.1 e.1.pending).mp
    (mem_zipIdx_fst hx)))

/-- SW-N26b, `model`: the one item = the frozen section's (its selector read from the table). -/
theorem modelWindow_eq (t : Core) (p k : Nat) :
    modelWindow t p k = ([Value.object [("root", .int t.project.root),
      ("parent", .int t.project.parent), ("lock", .int t.project.lock),
      ("selector", ModelObserve.selectorValue t.project)]].drop p).take k := rfl

/-- SW-N26b, `counts`: the window = the frozen section's slice. -/
theorem countsWindow_eq (counts : List ModelIO.Count) (p k : Nat) :
    countsWindow counts p k =
      (((ModelObserve.sortCounts counts).map ModelObserve.countValue).drop p).take k := by
  simp only [countsWindow, List.map_take, List.map_drop]

/-- SW-N26b, `events`: the window = the retained buffer's slice. -/
theorem eventsWindow_eq (events : Array Value) (p k : Nat) :
    eventsWindow events p k = (events.toList.drop p).take k := by
  simp only [eventsWindow, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]

/-- SW-N26b, `acknowledgments`: the window = the frozen section's slice. -/
theorem acksWindow_eq (acks : Hist Acknowledgment) (p k : Nat) :
    acksWindow acks p k = (((acks.toList.map ackItem).drop p).take k) := by
  unfold acksWindow
  rw [histSlice_eq acks p _ (Nat.min_le_right _ _), List.map_take, List.map_drop]
  apply take_congr
  simp only [List.length_drop, List.length_map, Hist.toList_def, List.length_reverse,
    ← acks.size_eq]
  omega

theorem ackItems_toList (acks : Hist Acknowledgment) :
    (DevTransfer.acknowledgmentItems acks).toList = acks.toList.map ackItem := by
  simp only [DevTransfer.acknowledgmentItems, Hist.map_eq, List.toList_toArray]
  rfl

/-- SW-N26b, `accepted`: the window = the frozen section's slice. -/
theorem acceptedWindow_eq (accepted : List String) (p k : Nat) :
    acceptedWindow accepted p k = (((accepted.zipIdx.map fun x =>
      Value.object [("position", .int x.snd), ("ticket", .str x.fst)]).drop p).take k) := by
  have e : (accepted.zipIdx.map fun x =>
      Value.object [("position", .int x.snd), ("ticket", .str x.fst)]) =
      idxValues acceptedItem 0 accepted := by
    rw [idxValues_zipIdx]
    rfl
  rw [e, idxValues_drop, idxValues_take, Nat.zero_add]
  rfl

theorem fileItems_entries (n : Nat) (l : List Inode) :
    (DevTransfer.fileItems (fileEntries n l).toArray).toList = idxValues fileItem n l := by
  simp only [DevTransfer.fileItems, Array.toList_map]
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    simp only [fileEntries, List.map_cons, idxValues, ih (n + 1), fileEntry, fileItem]

/-- The live region of `files`: the inode table's window = the frozen items' slice. -/
theorem liveFiles_eq {t : Core} (wf : t.WF) (s : Singletons t) (p k : Nat) :
    flat t.inodes entryCount (entryPart liveFileItem) p k =
      ((idxValues fileItem 1 (sortedLive t.project)).drop p).take k := by
  rw [flat_eq (entrySlices liveFileItem), entry_flatAll,
    FvapiProof.Store.N26Build.sortedLive_eq wf s]
  congr 2
  refine Eq.trans (idxValues_shift fileItem (fun (ke : Nat × (Inode × Nat)) => ke.2.1) 1 0 _) ?_
  simp only [Nat.add_zero, liveSeq, entries_eq_map, List.map_map]
  rfl

theorem stableImage_cons (e : FileSlot × Nat) (l : List (FileSlot × Nat)) :
    stableImage (e :: l) = e.1.stable.toList := rfl

theorem stableImages_list : ∀ (l : List (Nat × List (FileSlot × Nat))),
    (∀ kv ∈ l, kv.2.length ≤ 1) →
    (l.flatMap fun kv => stableImage kv.2) =
      stables ((l.flatMap fun kv => kv.2.map fun e => ((kv.1, e.1), e.2)).map Core.fileValue)
  | [], _ => rfl
  | kv :: l, single => by
    have rest := stableImages_list l fun kv' h => single kv' (List.mem_cons_of_mem _ h)
    match kv, single kv List.mem_cons_self with
    | (key, []), _ => simpa [stableImage] using rest
    | (key, [e]), _ =>
      simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append] at rest ⊢
      unfold stables at rest ⊢
      rw [stableImage_cons, rest]
      cases h : e.1.stable <;> simp [Core.fileValue, h]
    | (key, _ :: _ :: _), h => simp at h

/-- The stable region of `files`: the file table's window = the frozen items' slice. -/
theorem stableFiles_eq {t : Core} (s : Singletons t) (base p k : Nat) :
    flat t.files (fun _ bucket => (stableImage bucket).length) (stableFilePart base) p k =
      ((idxValues fileItem base (stables (sortedFiles t.project))).drop p).take k := by
  have law : Slices (fun (_ : Nat) bucket => (stableImage bucket).length) (stableFilePart base) :=
    listSlices (fun _ bucket => stableImage bucket) (fun j inode => fileItem (base + j) inode)
  rw [flat_eq law, FvapiProof.Store.N26Build.sortedFiles_eq s]
  congr 2
  refine Eq.trans (list_flatAll (fun (_ : Nat) bucket => stableImage bucket)
    (fun j inode => fileItem (base + j) inode) 0 t.files.toList) ?_
  rw [idxValues_offset, Nat.add_zero]
  congr 1
  exact stableImages_list t.files.toList fun kv h =>
    s.files kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h)

theorem pendingFilePart_cons (base key : Nat) (e : FileSlot × Nat) (l : List (FileSlot × Nat))
    (s a b : Nat) : pendingFilePart base key (e :: l) s a b =
      idxValues (fun j inode => fileItem (base + j) inode) (s + a) (histSlice e.1.pending a b) :=
  rfl

theorem pendingFilePart_nil (base key s a b : Nat) : pendingFilePart base key [] s a b = [] := rfl

theorem pendingFileSlices (base : Nat) :
    Slices (fun (_ : Nat) bucket => pendingSize bucket) (pendingFilePart base) where
  length key x s := by
    cases x with
    | nil => rfl
    | cons e l =>
      rw [pendingFilePart_cons, pendingSize_cons, idxValues_length, histSlice_all]
      simp only [Hist.toList_def, List.length_reverse, ← e.1.pending.size_eq]
  slice key x s a b hab hb := by
    cases x with
    | nil =>
      have h1 : b = 0 := by simpa [pendingSize] using hb
      have h2 : a = 0 := by omega
      subst h1
      subst h2
      rfl
    | cons e l =>
      rw [pendingSize_cons] at hb
      rw [pendingFilePart_cons, pendingFilePart_cons, pendingSize_cons, histSlice_all,
        idxValues_drop, idxValues_take, histSlice_eq e.1.pending a b hb]
      simp only [Nat.add_zero]

theorem pendingFiles_flatAll (base : Nat) : ∀ (l : List (Nat × List (FileSlot × Nat))) (s : Nat),
    (∀ kv ∈ l, kv.2.length ≤ 1) →
    flatAll (fun (_ : Nat) bucket => pendingSize bucket) (pendingFilePart base) s l =
      idxValues fileItem (base + s)
        ((l.flatMap fun kv => kv.2.map fun e => ((kv.1, e.1), e.2)).flatMap fun x =>
          x.1.2.pending.toList)
  | [], _, _ => rfl
  | kv :: l, s, single => by
    have rest := pendingFiles_flatAll base l
    match kv, single kv List.mem_cons_self with
    | (key, []), _ =>
      simp only [flatAll, pendingSize_nil, pendingFilePart_nil, List.flatMap_cons, List.map_nil,
        List.nil_append, Nat.add_zero]
      exact rest s fun kv' h => single kv' (List.mem_cons_of_mem _ h)
    | (key, [e]), _ =>
      simp only [flatAll, pendingSize_cons, pendingFilePart_cons, List.flatMap_cons, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      rw [histSlice_all, rest (s + e.1.pending.size)
        fun kv' h => single kv' (List.mem_cons_of_mem _ h), idxValues_append, idxValues_offset]
      simp only [Nat.add_zero, Hist.toList_def, List.length_reverse, ← e.1.pending.size_eq,
        Nat.add_assoc]
    | (key, _ :: _ :: _), h => simp at h

/-- The pending region of `files`: the file table's window = the frozen items' slice. -/
theorem pendingFiles_eq {t : Core} (s : Singletons t) (base p k : Nat) :
    flat t.files (fun _ bucket => pendingSize bucket) (pendingFilePart base) p k =
      ((idxValues fileItem base (pendingImgs (sortedFiles t.project))).drop p).take k := by
  rw [flat_eq (pendingFileSlices base), pendingFiles_flatAll base t.files.toList 0
    (fun kv h => s.files kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h)),
    FvapiProof.Store.N26Build.sortedFiles_eq s, Nat.add_zero]
  congr 3
  unfold pendingImgs entries
  rw [List.flatMap_map]
  congr 1
  funext x
  simp only [Core.fileValue, Hist.map_eq, List.map_id]
  exact ((zipIdx_map_fst id _ 0).trans (List.map_id _)).symm

/-- SW-N26b, `files`: the window over the live, stable and pending regions = the frozen section's
slice. -/
theorem filesWindow_eq {t : Core} (wf : t.WF) (s : Singletons t) (p k : Nat) :
    filesWindow t (sortedLive t.project).length (stables (sortedFiles t.project)).length p k =
      ((DevTransfer.fileItems ((fileEntries 1 (sortedLive t.project)).toArray ++
        (fileEntries ((sortedLive t.project).length + 1)
          (stables (sortedFiles t.project))).toArray ++
        (fileEntries ((sortedLive t.project).length + (stables (sortedFiles t.project)).length + 1)
          (pendingImgs (sortedFiles t.project))).toArray)).toList.drop p).take k := by
  unfold filesWindow
  have fa : ∀ (a b : Array (String × List UInt8 × Nat)),
      (DevTransfer.fileItems (a ++ b)).toList =
        (DevTransfer.fileItems a).toList ++ (DevTransfer.fileItems b).toList := fun a b => by
    simp only [DevTransfer.fileItems, Array.map_append, Array.toList_append]
  rw [fa, fa, fileItems_entries, fileItems_entries, fileItems_entries, List.append_assoc,
    window_append, window_append, liveFiles_eq wf s, stableFiles_eq s, pendingFiles_eq s]
  simp only [idxValues_length, Nat.sub_sub, List.append_assoc, List.length_append]


end FvapiProof.Store.N26Pages
