import FvapiProof.Store.N26Pages

/-! Store walks SW-N26b (b2g): the `data` section — the frozen chunking (`DevTransfer.chunks`) and
the frozen data section (`DevTransfer.dataSection`) in closed form. -/

namespace FvapiProof.Store.N26Data

open Fvapi.Store Fvapi.Store.DevTransfer Fvapi.Store.ModelTables
open FvapiProof.Store.N22Unique (Singletons)
open Fvapi.Json (Value)
open Fvapi.Store.ObserveWindow (idxValues)
open FvapiProof.Store.N26Window
open FvapiProof.Store.N26Sections (fileEntries fileEntry stables pendingImgs)

/-- Chunk `j` of a file of `length` bytes at chunk size `size`: its offset + part. -/
def chunkAt (bytes : List UInt8) (length size j : Nat) : Nat × Part :=
  (j * size, (bytes.drop (j * size), min size (length - j * size)))

theorem chunks_loop (bytes : List UInt8) (length size : Nat) :
    ∀ (n i : Nat) (out : Array (Nat × Part)),
    (List.range' i n).foldl (fun b index => (b.1.push (index * size,
      (b.2, min size (length - index * size))), b.2.drop size)) (out, bytes.drop (i * size)) =
      (out ++ ((List.range' i n).map (chunkAt bytes length size)).toArray,
        bytes.drop ((i + n) * size)) := by
  intro n
  induction n with
  | zero => intro i out; simp
  | succ n ih =>
    intro i out
    rw [List.range'_succ, List.foldl_cons]
    dsimp only
    have e : (bytes.drop (i * size)).drop size = bytes.drop ((i + 1) * size) := by
      rw [List.drop_drop, Nat.add_one_mul]
    have c : (i * size, (bytes.drop (i * size), min size (length - i * size))) =
        chunkAt bytes length size i := rfl
    rw [e, c, ih (i + 1), List.map_cons, FvapiProof.Store.N26Sections.push_append]
    congr 3
    omega

theorem chunks_eq (bytes : List UInt8) (length size : Nat) :
    (chunks bytes length size).toList =
      if length = 0 ∨ size = 0 then [(0, (bytes, length))]
      else (List.range ((length + size - 1) / size)).map (chunkAt bytes length size) := by
  unfold chunks
  split
  · rfl
  · simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    have hs : ([:(length + size - 1) / size] : Std.Legacy.Range).size =
        (length + size - 1) / size := by
      simp [Std.Legacy.Range.size]
    have loop := chunks_loop bytes length size ((length + size - 1) / size) 0 #[]
    simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at loop
    rw [hs, loop]
    simp [List.range_eq_range']
    rfl

/-- A `data` item: file `id`'s part at `offset`, part ordinal `n` (the frozen item). -/
def dataValue (id : String) (offset n : Nat) : Value :=
  .object [("file", .str id), ("offset", .int offset), ("data", .str (hex32 n))]

/-- The data section's (file id, offset, part) triples, files order then chunk order. -/
def dataTriples (files : List (String × List UInt8 × Nat)) (size : Nat) :
    List (String × Nat × Part) :=
  files.flatMap fun f => (chunks f.2.1 f.2.2 size).toList.map fun c => (f.1, c.1, c.2)

theorem inner_fold (id : String) : ∀ (cs : List (Nat × Part)) (items : Array Value)
    (parts : Array Part),
    cs.foldl (fun b c => (b.1.push (Value.object [("file", .str id), ("offset", .int c.1),
      ("data", .str (hex32 (b.2.push c.2).size))]), b.2.push c.2)) (items, parts) =
      (items ++ (idxValues (fun j c => dataValue id c.1 (j + 1)) parts.size cs).toArray,
        parts ++ (cs.map fun c => c.2).toArray)
  | [], items, parts => by simp [idxValues]
  | c :: cs, items, parts => by
    rw [List.foldl_cons, inner_fold id cs, Array.size_push]
    simp only [idxValues, List.map_cons, FvapiProof.Store.N26Sections.push_append]
    rfl

theorem idxValues_map {α β γ : Type} (f : Nat → β → γ) (g : α → β) : ∀ (j : Nat) (l : List α),
    idxValues f j (l.map g) = idxValues (fun i x => f i (g x)) j l
  | _, [] => rfl
  | j, x :: l => by simp only [List.map_cons, idxValues, idxValues_map f g (j + 1) l]

theorem outer_fold (size : Nat) : ∀ (fs : List (String × List UInt8 × Nat)) (items : Array Value)
    (parts : Array Part),
    fs.foldl (fun b a => (chunks a.2.1 a.2.2 size).toList.foldl (fun b c =>
      (b.1.push (Value.object [("file", .str a.1), ("offset", .int c.1),
        ("data", .str (hex32 (b.2.push c.2).size))]), b.2.push c.2)) b) (items, parts) =
      (items ++ (idxValues (fun j t => dataValue t.1 t.2.1 (j + 1)) parts.size
        (dataTriples fs size)).toArray, parts ++ ((dataTriples fs size).map fun t => t.2.2).toArray)
  | [], items, parts => by simp [idxValues, dataTriples]
  | f :: fs, items, parts => by
    rw [List.foldl_cons, inner_fold, outer_fold size fs]
    simp only [dataTriples, List.flatMap_cons, idxValues_append, List.map_append, idxValues_map,
      Array.size_append, List.size_toArray, List.length_map, Array.append_assoc,
      List.append_toArray, List.map_map, Function.comp_def]

theorem dataSection_eq (files : Array (String × List UInt8 × Nat)) (size : Nat) :
    dataSection files size =
      ((idxValues (fun j t => dataValue t.1 t.2.1 (j + 1)) 0
        (dataTriples files.toList size)).toArray,
        ((dataTriples files.toList size).map fun t => t.2.2).toArray) := by
  unfold dataSection
  simp only [Id.run, Array.forIn_pure_yield_eq_foldl, pure_bind, Prod.eta, ← Array.foldl_toList]
  rw [outer_fold size files.toList #[] #[]]
  simp
  rfl

/-- A file's frozen (item, part) pairs, part ordinals from `n + 1`. -/
def filePairs (ord : Nat) (inode : Inode) (size n : Nat) : List (Value × Part) :=
  idxValues (fun j t => (dataValue t.1 t.2.1 (j + 1), t.2.2)) n
    ((chunks inode.bytes inode.bytes.length size).toList.map fun c => (hex32 ord, c.1, c.2))

theorem idxValues_range {α : Type} (f : Nat → Nat → α) : ∀ (N s j : Nat),
    idxValues f j (List.range' s N) = (List.range' s N).map fun i => f (j + (i - s)) i
  | 0, _, _ => rfl
  | N + 1, s, j => by
    rw [List.range'_succ, idxValues, List.map_cons, idxValues_range f N (s + 1) (j + 1)]
    simp only [Nat.sub_self, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range'_1] at hi
    congr 1
    omega

/-- Chunk `i`'s pair (non-degenerate chunking). -/
def chunkPair (id : String) (bytes : List UInt8) (length size n i : Nat) : Value × Part :=
  (ObservePages.dataItem id (i * size) (n + i + 1),
    (bytes.drop (i * size), min size (length - i * size)))

theorem chunkRun_eq (id : String) (bytes : List UInt8) (length size n : Nat) :
    ∀ (count j : Nat), ObservePages.chunkRun id length size n (bytes.drop (j * size)) j count =
      (List.range' j count).map (chunkPair id bytes length size n)
  | 0, j => rfl
  | count + 1, j => by
    rw [ObservePages.chunkRun, List.range'_succ, List.map_cons]
    have e : (bytes.drop (j * size)).drop size = bytes.drop ((j + 1) * size) := by
      rw [List.drop_drop, Nat.add_one_mul]
    rw [e, chunkRun_eq id bytes length size n count (j + 1)]
    rfl

theorem filePairs_eq (ord : Nat) (inode : Inode) (size n : Nat)
    (h : ¬(inode.bytes.length = 0 ∨ size = 0)) :
    filePairs ord inode size n =
      (List.range ((inode.bytes.length + size - 1) / size)).map
        (chunkPair (hex32 ord) inode.bytes inode.bytes.length size n) := by
  unfold filePairs
  rw [chunks_eq]
  simp only [h, ↓reduceIte, List.map_map, idxValues_map, List.range_eq_range', idxValues_range,
    Nat.sub_zero]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, chunkAt, chunkPair, dataValue, ObservePages.dataItem]

theorem filePairs_length (ord : Nat) (inode : Inode) (size n : Nat) :
    (filePairs ord inode size n).length = ObservePages.chunkCount inode.bytes.length size := by
  unfold filePairs ObservePages.chunkCount
  rw [idxValues_length, List.length_map, chunks_eq]
  split <;> simp

theorem chunkItems_slice (ord : Nat) (inode : Inode) (size n a b : Nat) (hab : a ≤ b)
    (hb : b ≤ ObservePages.chunkCount inode.bytes.length size) :
    ObservePages.chunkItems ord inode size n a b =
      ((filePairs ord inode size n).drop a).take (b - a) := by
  by_cases h : inode.bytes.length = 0 ∨ size = 0
  · have hc : ObservePages.chunkCount inode.bytes.length size = 1 := by
      unfold ObservePages.chunkCount
      simp only [h, ↓reduceIte]
    rw [hc] at hb
    have e : filePairs ord inode size n =
        [(ObservePages.dataItem (hex32 ord) 0 (n + 1), (inode.bytes, inode.bytes.length))] := by
      unfold filePairs
      rw [chunks_eq]
      simp only [h, ↓reduceIte, List.map_cons, List.map_nil, idxValues, dataValue,
        ObservePages.dataItem]
    have e2 : ObservePages.chunkItems ord inode size n a b =
        if a = 0 ∧ 0 < b then
          [(ObservePages.dataItem (hex32 ord) 0 (n + 1), (inode.bytes, inode.bytes.length))]
        else [] := by
      unfold ObservePages.chunkItems
      simp only [h, ↓reduceIte]
    rw [e, e2]
    rcases Nat.lt_or_ge a 1 with ha | ha
    · have ha0 : a = 0 := by omega
      subst ha0
      rcases Nat.lt_or_ge b 1 with hb1 | hb1
      · have hb0 : b = 0 := by omega
        subst hb0
        simp
      · have hb0 : b = 1 := by omega
        subst hb0
        simp
    · have ha1 : a = 1 := by omega
      subst ha1
      have hb0 : b = 1 := by omega
      subst hb0
      simp
  · rw [filePairs_eq ord inode size n h]
    have hc : ObservePages.chunkCount inode.bytes.length size =
        (inode.bytes.length + size - 1) / size := by
      unfold ObservePages.chunkCount
      simp only [h, ↓reduceIte]
    rw [hc] at hb
    have e2 : ObservePages.chunkItems ord inode size n a b =
        ObservePages.chunkRun (hex32 ord) inode.bytes.length size n (inode.bytes.drop (a * size)) a
          (b - a) := by
      unfold ObservePages.chunkItems
      simp only [h, ↓reduceIte]
    rw [e2, chunkRun_eq, ← List.map_drop, ← List.map_take, List.range_eq_range', List.drop_range',
      List.take_range'_of_length_ge (by omega)]
    simp

theorem chunkItems_full (ord : Nat) (inode : Inode) (size n : Nat) :
    ObservePages.chunkItems ord inode size n 0 (ObservePages.chunkCount inode.bytes.length size) =
      filePairs ord inode size n := by
  rw [chunkItems_slice ord inode size n 0 _ (Nat.zero_le _) (Nat.le_refl _), List.drop_zero,
    Nat.sub_zero, ← filePairs_length ord inode size n, List.take_length]

/-- The (item, part) pair of a data triple at part ordinal `j + 1`. -/
abbrev pairF : Nat → String × Nat × Part → Value × Part :=
  fun j t => (dataValue t.1 t.2.1 (j + 1), t.2.2)

theorem chunkSlices (size fbase pbase s c : Nat) :
    SlicesC (fun (_ : Unit) (f : Inode) => ObservePages.chunkCount f.bytes.length size)
      (fun _ f s' c' a' b' =>
        ObservePages.chunkItems (fbase + c + c') f size (pbase + s + s') a' b') where
  length _ f s' c' := by rw [chunkItems_full, filePairs_length]
  slice _ f s' c' a b hab hb := by rw [chunkItems_slice _ _ _ _ a b hab hb, chunkItems_full]

theorem sumChunks_eq (size : Nat) (files : List Inode) :
    ObservePages.sumChunks size files =
      (files.map fun f => ObservePages.chunkCount f.bytes.length size).sum := by
  unfold ObservePages.sumChunks
  rw [FvapiProof.Store.N26Pages.foldl_sum, Nat.zero_add]

theorem dataTriples_entries_length (size n : Nat) (files : List Inode) :
    (dataTriples (fileEntries n files) size).length =
      (files.map fun f => ObservePages.chunkCount f.bytes.length size).sum := by
  induction files generalizing n with
  | nil => rfl
  | cons f fs ih =>
    simp only [fileEntries, dataTriples, List.flatMap_cons, List.length_append, List.length_map,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih (n + 1)]
    congr 1
    have e := filePairs_length 0 f size 0
    unfold filePairs at e
    rw [idxValues_length, List.length_map] at e
    exact e

theorem inner_flatAllC (size fbase pbase s c : Nat) : ∀ (files : List Inode) (s' c' : Nat),
    flatAllC (fun (_ : Unit) (f : Inode) => ObservePages.chunkCount f.bytes.length size)
      (fun _ _ => 1)
      (fun _ f s' c' a' b' =>
        ObservePages.chunkItems (fbase + c + c') f size (pbase + s + s') a' b') s' c'
      (files.map fun f => ((), f)) =
      idxValues pairF (pbase + s + s') (dataTriples (fileEntries (fbase + c + c') files) size)
  | [], _, _ => rfl
  | f :: fs, s', c' => by
    simp only [List.map_cons, flatAllC]
    rw [chunkItems_full, inner_flatAllC size fbase pbase s c fs]
    simp only [fileEntries, fileEntry, dataTriples, List.flatMap_cons, idxValues_append]
    have hl : ((chunks f.bytes f.bytes.length size).toList.map fun x =>
        (hex32 (fbase + c + c'), x.1, x.2)).length =
          ObservePages.chunkCount f.bytes.length size := by
      have e := filePairs_length (fbase + c + c') f size 0
      unfold filePairs at e
      rwa [idxValues_length] at e
    rw [hl]
    simp only [Nat.add_assoc]
    rfl

theorem dataTriples_append (A B : List (String × List UInt8 × Nat)) (size : Nat) :
    dataTriples (A ++ B) size = dataTriples A size ++ dataTriples B size := by
  simp only [dataTriples, List.flatMap_append]

/-- A region's buckets read as files (`filesOf`), a bucket's size = its files' parts and its
count = its files: the counted read = the frozen pairs of the region's files. -/
theorem region_flatAllC {X : Type} (size fbase pbase : Nat) (filesOf : X → List Inode)
    (bsize bcount : X → Nat)
    (hs : ∀ x, bsize x =
      ((filesOf x).map fun f => ObservePages.chunkCount f.bytes.length size).sum)
    (hc : ∀ x, bcount x = (filesOf x).length) :
    ∀ (L : List (Nat × X)) (s c : Nat),
    flatAllC (fun _ x => bsize x) (fun _ x => bcount x)
      (fun _ x => ObservePages.filesChunks size fbase pbase (filesOf x)) s c L =
      idxValues pairF (pbase + s)
        (dataTriples (fileEntries (fbase + c) (L.flatMap fun kx => filesOf kx.2)) size)
  | [], _, _ => rfl
  | kx :: L, s, c => by
    simp only [flatAllC, List.flatMap_cons]
    have whole : ObservePages.filesChunks size fbase pbase (filesOf kx.2) s c 0 (bsize kx.2) =
        idxValues pairF (pbase + s)
          (dataTriples (fileEntries (fbase + c) (filesOf kx.2)) size) := by
      unfold ObservePages.filesChunks
      rw [nestedC_full _ (chunkSlices size fbase pbase s c) _
        (by rw [hs, List.map_map]; rfl)]
      have e := inner_flatAllC size fbase pbase s c (filesOf kx.2) 0 0
      simp only [Nat.add_zero] at e
      exact e
    rw [whole, region_flatAllC size fbase pbase filesOf bsize bcount hs hc L,
      FvapiProof.Store.N26Sections.fileEntries_append, dataTriples_append, idxValues_append,
      dataTriples_entries_length, hs, hc]
    simp only [Nat.add_assoc]

/-- The live region of `data`: the inode table's counted window = the frozen pairs' slice. -/
theorem liveData_eq {t : Core} (wf : t.WF) (s : Singletons t) (size p k : Nat) :
    ObserveWindow.flatC t.inodes
      (fun _ bucket => ObservePages.sumChunks size (ObservePages.liveFiles bucket))
      (fun _ bucket => (ObservePages.liveFiles bucket).length)
      (fun _ bucket => ObservePages.filesChunks size 1 0 (ObservePages.liveFiles bucket)) p k =
      ((idxValues pairF 0
        (dataTriples (fileEntries 1 (FvapiProof.Store.N26Size.sortedLive t.project)) size)).drop
          p).take k := by
  have law : SlicesC
      (fun (_ : Nat) bucket => ObservePages.sumChunks size (ObservePages.liveFiles bucket))
      (fun _ bucket => ObservePages.filesChunks size 1 0 (ObservePages.liveFiles bucket)) :=
    nestedC_slices (fun _ bucket => (ObservePages.liveFiles bucket).map fun f => ((), f))
      (fun _ _ s c => chunkSlices size 1 0 s c)
      (fun _ bucket => by rw [sumChunks_eq, List.map_map]; rfl)
  rw [flatC_eq law, region_flatAllC size 1 0 ObservePages.liveFiles _ _
    (fun x => sumChunks_eq size _) (fun _ => rfl), FvapiProof.Store.N26Build.sortedLive_eq wf s]
  congr 4
  simp only [FvapiProof.Store.N26Size.liveSeq, FvapiProof.Store.N26Pages.entries_eq_map,
    List.map_map, ObservePages.liveFiles, List.map_flatMap]
  rfl

/-- The stable region of `data`. -/
theorem stableData_eq {t : Core} (s : Singletons t) (size fbase pbase p k : Nat) :
    ObserveWindow.flatC t.files
      (fun _ bucket => ObservePages.sumChunks size (ObservePages.stableImage bucket))
      (fun _ bucket => (ObservePages.stableImage bucket).length)
      (fun _ bucket => ObservePages.filesChunks size fbase pbase (ObservePages.stableImage bucket))
      p k =
      ((idxValues pairF pbase (dataTriples (fileEntries fbase
        (stables (FvapiProof.Store.N26Size.sortedFiles t.project))) size)).drop p).take k := by
  have law : SlicesC
      (fun (_ : Nat) bucket => ObservePages.sumChunks size (ObservePages.stableImage bucket))
      (fun _ bucket =>
        ObservePages.filesChunks size fbase pbase (ObservePages.stableImage bucket)) :=
    nestedC_slices (fun _ bucket => (ObservePages.stableImage bucket).map fun f => ((), f))
      (fun _ _ s c => chunkSlices size fbase pbase s c)
      (fun _ bucket => by rw [sumChunks_eq, List.map_map]; rfl)
  rw [flatC_eq law, region_flatAllC size fbase pbase ObservePages.stableImage _ _
    (fun x => sumChunks_eq size _) (fun _ => rfl), Nat.add_zero, Nat.add_zero,
    FvapiProof.Store.N26Build.sortedFiles_eq s,
    FvapiProof.Store.N26Pages.stableImages_list t.files.toList (fun kv h =>
      s.files kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h))]
  rfl

theorem pendingChunks_eq (size : Nat) (bucket : List (FileSlot × Nat)) :
    ObservePages.pendingChunks size bucket = ((ObservePages.pendingImages bucket).map fun f =>
      ObservePages.chunkCount f.bytes.length size).sum := by
  cases bucket with
  | nil => rfl
  | cons e l =>
    simp only [ObservePages.pendingChunks, ObservePages.pendingImages, Hist.map_eq, List.map_id,
      Hist.toList_def, List.map_reverse, List.sum_reverse]
    rw [FvapiProof.Store.N26Pages.foldl_sum, Nat.zero_add]

theorem pendingSize_images (bucket : List (FileSlot × Nat)) :
    ObservePages.pendingSize bucket = (ObservePages.pendingImages bucket).length := by
  cases bucket with
  | nil => rfl
  | cons e l =>
    simp only [ObservePages.pendingSize, ObservePages.pendingImages, Hist.map_eq, List.map_id,
      Hist.toList_def, List.length_reverse, ← e.1.pending.size_eq]

theorem pendingImages_list : ∀ (l : List (Nat × List (FileSlot × Nat))),
    (∀ kv ∈ l, kv.2.length ≤ 1) →
    (l.flatMap fun kv => ObservePages.pendingImages kv.2) =
      pendingImgs ((l.flatMap fun kv => kv.2.map fun e => ((kv.1, e.1), e.2)).map Core.fileValue)
  | [], _ => rfl
  | kv :: l, single => by
    have rest := pendingImages_list l fun kv' h => single kv' (List.mem_cons_of_mem _ h)
    match kv, single kv List.mem_cons_self with
    | (key, []), _ => simpa [ObservePages.pendingImages] using rest
    | (key, [e]), _ =>
      simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append] at rest ⊢
      unfold pendingImgs at rest ⊢
      rw [List.flatMap_cons, ← rest]
      simp only [ObservePages.pendingImages, Core.fileValue, Hist.map_eq, List.map_id]
      congr 1
      exact ((FvapiProof.Store.N26Pages.zipIdx_map_fst id _ 0).trans (List.map_id _)).symm
    | (key, _ :: _ :: _), h => simp at h

/-- The pending region of `data`. -/
theorem pendingData_eq {t : Core} (s : Singletons t) (size fbase pbase p k : Nat) :
    ObserveWindow.flatC t.files (fun _ bucket => ObservePages.pendingChunks size bucket)
      (fun _ bucket => ObservePages.pendingSize bucket)
      (fun _ bucket =>
        ObservePages.filesChunks size fbase pbase (ObservePages.pendingImages bucket)) p k =
      ((idxValues pairF pbase (dataTriples (fileEntries fbase
        (pendingImgs (FvapiProof.Store.N26Size.sortedFiles t.project))) size)).drop p).take k := by
  have law : SlicesC (fun (_ : Nat) bucket => ObservePages.pendingChunks size bucket)
      (fun _ bucket =>
        ObservePages.filesChunks size fbase pbase (ObservePages.pendingImages bucket)) :=
    nestedC_slices (fun _ bucket => (ObservePages.pendingImages bucket).map fun f => ((), f))
      (fun _ _ s c => chunkSlices size fbase pbase s c)
      (fun _ bucket => by rw [pendingChunks_eq, List.map_map]; rfl)
  rw [flatC_eq law, region_flatAllC size fbase pbase ObservePages.pendingImages _ _
    (pendingChunks_eq size) pendingSize_images, Nat.add_zero, Nat.add_zero,
    FvapiProof.Store.N26Build.sortedFiles_eq s,
    pendingImages_list t.files.toList (fun kv h =>
      s.files kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h))]
  rfl

theorem zip_pairs (G : Nat → String × Nat × Part → Value) (h : String × Nat × Part → Part) :
    ∀ (j : Nat) (T : List (String × Nat × Part)),
    (idxValues G j T).zip (T.map h) = idxValues (fun j t => (G j t, h t)) j T
  | _, [] => rfl
  | j, t :: T => by
    simp only [idxValues, List.map_cons, List.zip_cons_cons, zip_pairs G h (j + 1) T]

/-- The frozen capture's files array: live, then stable, then pending images, in file-ordinal
order (`N26Sections.sectionsR`'s `files`). -/
def frozenFiles (t : Core) : Array (String × List UInt8 × Nat) :=
  let live := FvapiProof.Store.N26Size.sortedLive t.project
  let ws := FvapiProof.Store.N26Size.sortedFiles t.project
  (fileEntries 1 live).toArray ++ (fileEntries (live.length + 1) (stables ws)).toArray ++
    (fileEntries (live.length + (stables ws).length + 1) (pendingImgs ws)).toArray

/-- SW-N26b, `data`: the window over the live, stable and pending images' chunks = the frozen
data section's (item, part) slice `[p, p + k)`. -/
theorem dataWindow_eq {t : Core} (wf : t.WF) (s : Singletons t) (size p k : Nat) :
    ObservePages.dataWindow t size (FvapiProof.Store.N26Size.sortedLive t.project).length
      (stables (FvapiProof.Store.N26Size.sortedFiles t.project)).length
      (dataTriples (fileEntries 1 (FvapiProof.Store.N26Size.sortedLive t.project)) size).length
      (dataTriples (fileEntries ((FvapiProof.Store.N26Size.sortedLive t.project).length + 1)
        (stables (FvapiProof.Store.N26Size.sortedFiles t.project))) size).length p k =
      (((dataSection (frozenFiles t) size).1.toList.zip
        (dataSection (frozenFiles t) size).2.toList).drop p).take k := by
  unfold ObservePages.dataWindow frozenFiles
  rw [dataSection_eq]
  simp only [Array.toList_append]
  rw [zip_pairs, dataTriples_append, dataTriples_append, idxValues_append, idxValues_append,
    List.append_assoc, window_append, window_append, liveData_eq wf s, stableData_eq s,
    pendingData_eq s]
  simp only [Nat.zero_add, List.length_append, Nat.sub_sub, List.append_assoc, idxValues_length]

end FvapiProof.Store.N26Data
