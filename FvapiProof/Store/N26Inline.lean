import FvapiRef.Store.ObserveReply
import FvapiProof.Json.Emit
import FvapiProof.Store.N26Build
import FvapiProof.Store.N26Emit

/-! Store walks SW-N26s, the inline observation replies (`Fvapi.Store.ObserveReply`): the bytes a
reply's frame produces = the bytes the frozen `writeFrame` writes for the value it stands for
(`inlineBytes_eq`), and the stream writes of the IO writer itself are those bytes in order
(`write_inline`, for a counted header within 16 MiB: `N26Dispatch.observe_frame` + `stop_frame` hold
it at both shipped sites), under E-A58 premise S. The value (`Inline.denote`) is built by
`ObserveBuild.build`; `N26Build.build_eq` relates it to the frozen encoder. -/

namespace FvapiProof.Store.N26Inline

open Fvapi.Json Fvapi.Store Fvapi.Store.ModelTables Fvapi.Store.ObserveReply
open Fvapi.Store.ObserveEmit (Sourced metaOf line)
open FvapiProof.Json.Emit
open FvapiSpec.Json (canonical)
open FvapiProof.Store.N26Size (entries_fold liveSeq)
open FvapiProof.Store.N26Emit (StreamedSha PartOK frameBytes)
open FvapiProof.Bytes (listOf size_toList)

open private Fvapi.Store.DevProtocol.attachmentMeta from Fvapi.Store.DevProtocol

/-! ## Histories + tables as lists -/

theorem batches_flat {α : Type} (h : Hist α) : (batches h).flatMap (batch h) = h.toList := by
  have upto : ∀ n : Nat, (List.range n).flatMap (batch h) =
      h.toList.take (min (n * 1024) h.size) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, batch,
        FvapiProof.Store.N26Pages.histSlice_eq _ _ _ (Nat.min_le_right _ _), ← List.take_add]
      congr 1
      omega
  have all : min ((h.size / 1024 + 1) * 1024) h.size = h.size := by omega
  rw [batches, upto, all, List.take_of_length_le]
  rw [FvapiProof.Store.Hist.toList_def, List.length_reverse, h.size_eq]
  exact Nat.le_refl _

theorem lists_history {α : Type} {f : α → Items} {g : α → List Value} (h : Hist α)
    (each : ∀ x, Lists (f x) (g x)) : Lists (history f h) (h.toList.flatMap g) := by
  rw [← batches_flat h, List.flatMap_assoc]
  exact lists_list _ fun i _ => lists_list _ fun x _ => each x

/-- Rows that print one value each. -/
theorem lists_history_one {α : Type} {f : α → Emit} {g : α → Value} (h : Hist α)
    (each : ∀ x, Prints (f x) (g x)) : Lists (history (fun x => .one (f x)) h)
      (h.toList.map g) := by
  rw [List.map_eq_flatMap]
  exact lists_history h fun x => lists_one (each x)

theorem lists_rows {κ β : Type} {cmp : κ → κ → Ordering} {f : κ → β → Items}
    {g : κ → β → List Value} (m : Std.TreeMap κ (List (β × Nat)) cmp)
    (each : ∀ k v, Lists (f k v) (g k v)) :
    Lists (rows f m) ((entries m).flatMap fun x => g x.1.1 x.1.2) := by
  have h := lists_iter (f := fun kv : κ × List (β × Nat) => .list (fun e => f kv.1 e.1) kv.2)
    (g := fun kv => kv.2.flatMap fun e => g kv.1 e.1)
    (fun kv => lists_list kv.2 fun e _ => each kv.1 e.1) m.iter
  rw [Std.TreeMap.toList_iter] at h
  unfold rows entries
  rw [List.flatMap_assoc]
  simpa only [List.flatMap_map] using h

theorem lists_rows_one {κ β : Type} {cmp : κ → κ → Ordering} {f : κ → β → Emit}
    {g : κ → β → Value} (m : Std.TreeMap κ (List (β × Nat)) cmp)
    (each : ∀ k v, Prints (f k v) (g k v)) :
    Lists (rows (fun k v => .one (f k v)) m) ((entries m).map fun x => g x.1.1 x.1.2) := by
  rw [List.map_eq_flatMap]
  exact lists_rows m fun k v => lists_one (each k v)

/-! ## The bodies = the builder's arena -/

/-- The images in the builder's order: the live inodes, then each file window's stable image and its
pending images oldest first. -/
noncomputable def images (t : Core) : List Inode :=
  liveSeq t ++ (entries t.files).flatMap fun x => x.1.2.stable.toList ++ x.1.2.pending.toList

theorem slot_eq (b : Bodies) (s : FileSlot) :
    b.slot s = (s.stable.toList ++ s.pending.toList).foldl Bodies.add b := by
  unfold Bodies.slot
  rw [← batches_flat s.pending, List.foldl_append, List.foldl_flatMap]
  cases s.stable <;> rfl

theorem of_eq (t : Core) : Bodies.of t = (images t).foldl Bodies.add {} := by
  unfold Bodies.of images liveSeq
  rw [entries_fold (step := fun (b : Bodies) (_ : Nat) (i : Inode) => b.add i),
    entries_fold (step := fun (b : Bodies) (_ : Nat) (s : FileSlot) => b.slot s),
    List.foldl_append, List.foldl_map, List.foldl_flatMap]
  · simp only [slot_eq]
  · intro acc k l
    rfl
  · intro acc k l
    rfl

/-- The arena after interning the images `l`. -/
def grow (a : ObserveBuild.Arena) (l : List Inode) : ObserveBuild.Arena :=
  l.foldl (fun a i => (ObserveBuild.intern a i.bytes).1) a

theorem grow_append (a : ObserveBuild.Arena) (l l' : List Inode) :
    grow a (l ++ l') = grow (grow a l) l' := List.foldl_append

theorem imageStep_arena : ∀ (l : List Inode) (acc : ObserveBuild.Arena × Array Value),
    (l.foldl ObserveBuild.imageStep acc).1 = grow acc.1 l
  | [], _ => rfl
  | i :: l, acc => by
    rw [List.foldl_cons, imageStep_arena l]
    rfl

theorem fileWindow_arena (a : ObserveBuild.Arena) (inode : Nat) (s : FileSlot) :
    (ObserveBuild.fileWindow a inode s).1 = grow a (s.stable.toList ++ s.pending.toList) := by
  unfold ObserveBuild.fileWindow
  rw [grow_append, FvapiProof.Store.Hist.map_eq, List.map_id]
  dsimp only
  rw [imageStep_arena]
  cases s.stable <;> rfl

theorem windowStep_arena : ∀ (xs : List ((Nat × FileSlot) × Nat))
    (acc : ObserveBuild.Arena × Array Value),
    (xs.foldl (fun acc x => ObserveBuild.windowStep acc x.1.1 x.1.2) acc).1 =
      grow acc.1 (xs.flatMap fun x => x.1.2.stable.toList ++ x.1.2.pending.toList)
  | [], _ => rfl
  | x :: xs, acc => by
    rw [List.foldl_cons, windowStep_arena xs, List.flatMap_cons, grow_append]
    unfold ObserveBuild.windowStep
    dsimp only
    rw [fileWindow_arena]

/-- The builder's final arena. -/
noncomputable def arenaOf (t : Core) : ObserveBuild.Arena := grow {} (images t)

theorem liveImages_arena (t : Core) : (ObserveBuild.liveImages t).1 = grow {} (liveSeq t) := by
  rw [FvapiProof.Store.N26Build.liveImages_fold, imageStep_arena]

theorem fileWindows_arena (t : Core) :
    (ObserveBuild.fileWindows t (ObserveBuild.liveImages t).1).1 = arenaOf t := by
  rw [FvapiProof.Store.N26Build.fileWindows_fold, windowStep_arena, liveImages_arena, arenaOf,
    images, grow_append]

/-! ## Ids: the final index answers every image -/

/-- Every id the first arena knows, the second knows alike. -/
def Extends (a a' : ObserveBuild.Arena) : Prop :=
  ∀ (x : ByteArray) (id : String), a.index[x]? = some id → a'.index[x]? = some id

theorem extends_intern (a : ObserveBuild.Arena) (bytes : ByteArray) :
    Extends a (ObserveBuild.intern a bytes).1 := by
  intro x id known
  unfold ObserveBuild.intern
  cases found : a.index[bytes]? with
  | some _ => exact known
  | none =>
    simp only []
    rw [Std.HashMap.getElem?_insert]
    by_cases same : bytes = x
    · subst same
      rw [found] at known
      cases known
    · simpa [same] using known

theorem extends_grow : ∀ (l : List Inode) (a : ObserveBuild.Arena), Extends a (grow a l)
  | [], _ => fun _ _ known => known
  | i :: l, a => fun x id known => extends_grow l _ x id (extends_intern a i.bytes x id known)

theorem intern_known (a : ObserveBuild.Arena) (bytes : ByteArray) :
    (ObserveBuild.intern a bytes).1.index[bytes]? = some (ObserveBuild.intern a bytes).2 := by
  unfold ObserveBuild.intern
  cases found : a.index[bytes]? with
  | some id => exact found
  | none => simp

/-- An image item under a final arena's ids. -/
def imageV (a : ObserveBuild.Arena) (inode : Inode) : Value :=
  .object [("inode", .int inode.id), ("device", .int inode.device),
    ("type", .str (ModelObserve.kindName inode.kind)), ("data", .str (a.index.getD inode.bytes ""))]

theorem image_value {a a' : ObserveBuild.Arena} {inode : Inode}
    (h : Extends (ObserveBuild.intern a inode.bytes).1 a') :
    (ObserveBuild.image a inode).2 = imageV a' inode := by
  have e : a'.index.getD inode.bytes "" = (ObserveBuild.intern a inode.bytes).2 := by
    rw [Std.HashMap.getD_eq_getD_getElem?, h _ _ (intern_known a inode.bytes)]
    rfl
  unfold ObserveBuild.image imageV
  rw [e]

theorem images_values (a' : ObserveBuild.Arena) : ∀ (l : List Inode)
    (acc : ObserveBuild.Arena × Array Value), Extends (grow acc.1 l) a' →
    (l.foldl ObserveBuild.imageStep acc).2.toList = acc.2.toList ++ l.map (imageV a')
  | [], acc, _ => by simp
  | i :: l, acc, h => by
    have step : (ObserveBuild.imageStep acc i).1 = (ObserveBuild.intern acc.1 i.bytes).1 := rfl
    have value : (ObserveBuild.imageStep acc i).2 = acc.2.push (imageV a' i) := by
      unfold ObserveBuild.imageStep
      dsimp only
      rw [image_value (a' := a')]
      exact fun x id known => h x id (extends_grow l _ x id known)
    rw [List.foldl_cons, images_values a' l _ (by rw [step]; exact h), value]
    simp

/-- A file window under a final arena's ids. -/
noncomputable def windowV (a : ObserveBuild.Arena) (inode : Nat) (s : FileSlot) : Value :=
  .object ([("inode", .int inode), ("pending", .arr (s.pending.toList.map (imageV a)))] ++
    match s.stable with
    | none => []
    | some i => [("stable", imageV a i)])

theorem window_value {a a' : ObserveBuild.Arena} (inode : Nat) (s : FileSlot)
    (h : Extends (grow a (s.stable.toList ++ s.pending.toList)) a') :
    (ObserveBuild.fileWindow a inode s).2 = windowV a' inode s := by
  rcases s with ⟨stable, pending⟩
  unfold ObserveBuild.fileWindow windowV
  cases stable with
  | none =>
    dsimp only
    rw [images_values a' _ _ (by simpa [grow] using h), FvapiProof.Store.Hist.map_eq, List.map_id]
    simp
  | some i =>
    dsimp only
    have rest : Extends (grow (ObserveBuild.intern a i.bytes).1 pending.toList) a' := by
      simpa [grow] using h
    have rest' : Extends (grow (ObserveBuild.image a i).1 pending.toList) a' := rest
    rw [images_values a' _ _ (by simpa [FvapiProof.Store.Hist.map_eq] using rest'),
      image_value (a' := a') fun x id known => rest x id (extends_grow _ _ x id known),
      FvapiProof.Store.Hist.map_eq, List.map_id]
    simp

theorem windows_values (a' : ObserveBuild.Arena) : ∀ (xs : List ((Nat × FileSlot) × Nat))
    (acc : ObserveBuild.Arena × Array Value),
    Extends (grow acc.1 (xs.flatMap fun x => x.1.2.stable.toList ++ x.1.2.pending.toList)) a' →
    (xs.foldl (fun acc x => ObserveBuild.windowStep acc x.1.1 x.1.2) acc).2.toList =
      acc.2.toList ++ xs.map fun x => windowV a' x.1.1 x.1.2
  | [], acc, _ => by simp
  | x :: xs, acc, h => by
    rw [List.flatMap_cons, grow_append] at h
    have step : (ObserveBuild.windowStep acc x.1.1 x.1.2).1 =
        grow acc.1 (x.1.2.stable.toList ++ x.1.2.pending.toList) :=
      fileWindow_arena acc.1 x.1.1 x.1.2
    have value : (ObserveBuild.windowStep acc x.1.1 x.1.2).2 =
        acc.2.push (windowV a' x.1.1 x.1.2) := by
      unfold ObserveBuild.windowStep
      dsimp only
      rw [window_value (a' := a')]
      exact fun y id known => h y id (extends_grow _ _ y id known)
    rw [List.foldl_cons, windows_values a' xs _ (by rw [step]; exact h), value]
    simp

/-! ## The index the reply holds = the arena's -/

structure Sim (b : Bodies) (a : ObserveBuild.Arena) : Prop where
  index : ∀ x : ByteArray, b.index[x]? = a.index[x]?
  list : b.list.toList.map (fun e => e.1.attachment) = a.attachments.toList
  whole : ∀ e ∈ b.list.toList, e.2 = metaOf e.1 ∧ e.1.bytes.start = 0 ∧
    e.1.length = e.1.bytes.source.size

theorem partBytes_whole (b : ByteArray) : DevTransfer.partBytes (⟨b, 0⟩, b.size) = b :=
  FvapiProof.Bytes.toList_inj.mp (by
    rw [FvapiProof.Store.N26Emit.partBytes_data, FvapiProof.Bytes.listOf_whole,
      FvapiProof.Bytes.size_toList, List.take_length])

theorem sim_add {b : Bodies} {a : ObserveBuild.Arena} (sim : Sim b a) (inode : Inode) :
    Sim (b.add inode) (ObserveBuild.intern a inode.bytes).1 := by
  have size : b.list.size = a.attachments.size := by
    rw [← Array.length_toList, ← Array.length_toList, ← sim.list, List.length_map]
  have inside : b.index.contains inode.bytes = (a.index[inode.bytes]?).isSome := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, sim.index]
  unfold Bodies.add ObserveBuild.intern
  rw [inside]
  cases found : a.index[inode.bytes]? with
  | some id => simpa using sim
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, sim.index, size]
      rfl
    · rw [Array.toList_push, Array.toList_push, List.map_append, sim.list, size]
      simp only [List.map_cons, List.map_nil, Sourced.attachment, partBytes_whole]
      rfl
    · intro e he
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact sim.whole e he
      · exact ⟨rfl, rfl, rfl⟩

theorem sim_foldl : ∀ (l : List Inode) {b : Bodies} {a : ObserveBuild.Arena}, Sim b a →
    Sim (l.foldl Bodies.add b) (grow a l)
  | [], _, _, sim => sim
  | i :: l, _, _, sim => sim_foldl l (sim_add sim i)

theorem sim_of (t : Core) : Sim (Bodies.of t) (arenaOf t) := by
  rw [of_eq]
  exact sim_foldl _ ⟨fun _ => rfl, rfl, by simp⟩

/-- Each held body is some image's. -/
theorem bodies_mem : ∀ (l : List Inode) (b : Bodies), ∀ e ∈ (l.foldl Bodies.add b).list.toList,
    e ∈ b.list.toList ∨ ∃ i ∈ l, (⟨i.bytes, 0⟩ : Tail) = e.1.bytes
  | [], _, _, he => Or.inl he
  | i :: l, b, e, he => by
    rcases bodies_mem l _ e he with he | ⟨j, hj, same⟩
    · unfold Bodies.add at he
      split at he
      · exact Or.inl he
      · rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact Or.inl he
        · exact Or.inr ⟨i, List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, same⟩

theorem partOK_of_fits {machine : ModelIO.Machine} (fits : ObserveSize.fitsCut machine = true) :
    ∀ e ∈ (Bodies.of machine.persistence.core).list.toList, PartOK e.1 := by
  intro e he
  have whole := ((sim_of machine.persistence.core).whole e he).2
  rw [of_eq] at he
  rcases bodies_mem _ _ e he with none_ | ⟨i, hi, same⟩
  · simp at none_
  have size : (listOf e.1.bytes).length = e.1.bytes.source.size := by
    rw [listOf, whole.1, List.drop_zero, ← FvapiProof.Bytes.size_toList]
  refine ⟨Nat.le_of_eq (whole.2.trans size.symm), ?_⟩
  rw [whole.2, ← same]
  rw [FvapiProof.Store.N26Size.fitsCut_eq] at fits
  refine FvapiProof.Store.N26Size.small_of_fits machine fits _
    ((FvapiProof.Store.N26Size.bodiesOf_mem _ _ _).mpr (Or.inr ⟨i, ?_, rfl⟩))
  unfold images at hi
  rw [List.mem_append] at hi ⊢
  refine hi.imp id fun hi => ?_
  obtain ⟨x, hx, hi⟩ := List.mem_flatMap.mp hi
  refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
  unfold FvapiProof.Store.N26Size.slotSeq
  rw [List.mem_append] at hi ⊢
  exact hi.imp id fun hi => by
    rwa [FvapiProof.Store.Hist.toList_def, List.mem_reverse] at hi

/-! ## The observation -/

theorem image_eq {b : Bodies} {a : ObserveBuild.Arena} (sim : Sim b a) (i : Inode) :
    b.image i = imageV a i := by
  unfold Bodies.image imageV
  rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getD_eq_getD_getElem?, sim.index]

theorem prints_image {b : Bodies} {a : ObserveBuild.Arena} (sim : Sim b a) (i : Inode) :
    Prints (.val (b.image i)) (imageV a i) := by
  rw [← image_eq sim]
  exact prints_val _

theorem prints_entries (S : StreamedSha) {b : Bodies} {a : ObserveBuild.Arena} (sim : Sim b a)
    (ok : ∀ e ∈ b.list.toList, PartOK e.1) : Prints b.entries
      (.arr (a.attachments.toList.map Fvapi.Store.DevProtocol.attachmentMeta)) := by
  have h : Lists (.iter (fun e : Sourced × Value => .one (.val e.2)) b.list.iter)
      (b.list.toList.map Prod.snd) := by
    have h := lists_iter (fun e : Sourced × Value => lists_one (prints_val e.2)) b.list.iter
    rwa [Array.toList_iter, ← List.map_eq_flatMap] at h
  have same : b.list.toList.map Prod.snd =
      a.attachments.toList.map Fvapi.Store.DevProtocol.attachmentMeta := by
    rw [← sim.list, List.map_map]
    exact List.map_congr_left fun e he => by
      rw [(sim.whole e he).1, FvapiProof.Store.N26Emit.metaOf_eq S _ (ok e he)]
      rfl
  rw [← same]
  exact prints_array h

theorem prints_fileWindow {b : Bodies} {a : ObserveBuild.Arena} (sim : Sim b a) (inode : Nat)
    (s : FileSlot) : Prints (fileWindow b inode s) (windowV a inode s) := by
  have pending : Prints (.array (history (fun i => .one (.val (b.image i))) s.pending))
      (.arr (s.pending.toList.map (imageV a))) :=
    prints_array (lists_history_one s.pending (prints_image sim))
  unfold fileWindow windowV
  cases s.stable with
  | none => exact prints_object (.cons _ (prints_val _) (.cons _ pending .nil))
  | some i =>
    exact prints_object (.cons _ (prints_val _) (.cons _ pending
      (.cons _ (prints_image sim i) .nil)))

theorem prints_version (d : Nat) (names : NameMap) :
    Prints (.array (bindings d names)) (ObserveBuild.version d names) := by
  unfold ObserveBuild.version
  rw [FvapiProof.Store.N26Build.bindingItems_toList]
  exact prints_array (lists_rows_one names fun name inode => prints_val _)

theorem prints_directoryWindow (d : Nat) (s : DirSlot) :
    Prints (directoryWindow d s) (ObserveBuild.directoryWindow d s) := by
  unfold directoryWindow ObserveBuild.directoryWindow
  rw [FvapiProof.Store.Hist.map_eq]
  exact prints_object (.cons _ (prints_val _) (.cons _ (prints_version d s.stable)
    (.cons _ (prints_array (lists_history_one s.pending (prints_version d))) .nil)))

theorem directoryWindows_list (t : Core) : (ObserveBuild.directoryWindows t).toList =
    (entries t.directories).map fun x => ObserveBuild.directoryWindow x.1.1 x.1.2 := by
  unfold ObserveBuild.directoryWindows
  rw [entries_fold (step := fun (out : Array Value) (d : Nat) (s : DirSlot) =>
    out.push (ObserveBuild.directoryWindow d s))]
  · rw [FvapiProof.Store.N26Build.foldl_push (fun x : (Nat × DirSlot) × Nat =>
      ObserveBuild.directoryWindow x.1.1 x.1.2)]
    simp
  · intro acc k l
    rfl

theorem liveBindings_list (t : Core) : (ObserveBuild.liveBindings t).toList =
    t.names.toList.flatMap fun kv => (entries kv.2).map fun x =>
      ModelObserve.bindingValue ⟨kv.1, x.1.1, x.1.2⟩ := by
  unfold ObserveBuild.liveBindings
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize t.names.toList = kvs
  suffices ∀ out : Array Value, (kvs.foldl (fun out kv => ObserveBuild.bindingItems kv.1 kv.2 out)
      out).toList = out.toList ++ kvs.flatMap fun kv => (entries kv.2).map fun x =>
        ModelObserve.bindingValue ⟨kv.1, x.1.1, x.1.2⟩ by
    simpa using this #[]
  induction kvs with
  | nil => intro out; simp
  | cons kv rest ih =>
    intro out
    rw [List.foldl_cons, ih, FvapiProof.Store.N26Build.bindingItems_toList]
    simp

theorem liveImages_list (t : Core) : (ObserveBuild.liveImages t).2.toList =
    (entries t.inodes).map fun x => imageV (arenaOf t) x.1.2 := by
  rw [FvapiProof.Store.N26Build.liveImages_fold, images_values (arenaOf t)]
  · simp [liveSeq]
  · rw [arenaOf, images, grow_append]
    exact extends_grow _ _

theorem fileWindows_list (t : Core) :
    (ObserveBuild.fileWindows t (ObserveBuild.liveImages t).1).2.toList =
      (entries t.files).map fun x => windowV (arenaOf t) x.1.1 x.1.2 := by
  rw [FvapiProof.Store.N26Build.fileWindows_fold, windows_values (arenaOf t)]
  · simp
  · rw [liveImages_arena, ← grow_append]
    exact fun _ _ known => known

/-- The builder's observation is what the producer prints; its attachments are the arena's. -/
theorem prints_observation (S : StreamedSha) (machine : ModelIO.Machine)
    (ok : ∀ e ∈ (Bodies.of machine.persistence.core).list.toList, PartOK e.1) :
    ∃ v, ObserveBuild.build machine =
        .ok (v, (arenaOf machine.persistence.core).attachments.toList) ∧
      Prints (observation machine (Bodies.of machine.persistence.core)) v := by
  have sim := sim_of machine.persistence.core
  have events : Lists (.iter (fun event => .one (.val event)) machine.events.iter)
      machine.events.toList := by
    have h := lists_iter (fun event : Value => lists_one (prints_val event)) machine.events.iter
    rwa [Array.toList_iter, ← List.map_eq_flatMap, List.map_id'] at h
  have names : Lists (.iter (fun kv : Nat × NameMap => bindings kv.1 kv.2)
      machine.persistence.core.names.iter)
      (ObserveBuild.liveBindings machine.persistence.core).toList := by
    rw [liveBindings_list, ← Std.TreeMap.toList_iter]
    exact lists_iter
      (fun kv : Nat × NameMap => lists_rows_one kv.2 fun name inode => prints_val _) _
  have inodes := lists_rows_one machine.persistence.core.inodes fun (_ : Nat) i =>
    prints_image sim i
  have files := lists_rows_one machine.persistence.core.files fun inode s =>
    prints_fileWindow sim inode s
  have directories := lists_rows_one machine.persistence.core.directories fun d s =>
    prints_directoryWindow d s
  rw [← liveImages_list] at inodes
  rw [← fileWindows_list] at files
  rw [← directoryWindows_list] at directories
  unfold ObserveBuild.build
  simp only [FvapiProof.Store.N26Size.completeHeader_eq, bind, Except.bind,
    FvapiProof.Store.N26Size.field_blobs, fileWindows_arena, pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  exact prints_object (.cons _ (prints_val _) (.cons _ (prints_val _)
    (.cons _ (prints_array events) (.cons _
      (prints_object (.cons _ (prints_val _) (.cons _ (prints_val _) (.cons _ (prints_val _)
        (.cons _ (prints_object (.cons _ (prints_array inodes) (.cons _ (prints_array names) .nil)))
          (.cons _ (prints_array files) (.cons _ (prints_array directories)
            (.cons _ (prints_val _) .nil))))))))
      (.cons _ (prints_entries S sim ok) .nil)))))

/-! ## The complete header -/

/-- Two member lists that differ in order alone make one object, given distinct keys. -/
theorem object_perm {l l' : List (String × Value)} (perm : l.Perm l')
    (keys : (l.map (·.1)).Nodup) : Value.object l = Value.object l' := by
  have distinct : ∀ {xs : List (String × Value)}, (xs.map (·.1)).Nodup →
      ∀ a ∈ xs, ∀ b ∈ xs, a.1 = b.1 → a = b := by
    intro xs
    induction xs with
    | nil => intro _ a ha; cases ha
    | cons x xs ih =>
      intro nodup a ha b hb same
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
      · rw [ea, eb]
      · exact absurd (List.mem_map.mpr ⟨b, hb', by rw [← same, ea]⟩) nodup.1
      · exact absurd (List.mem_map.mpr ⟨a, ha', by rw [same, eb]⟩) nodup.1
      · exact ih nodup.2 a ha' b hb' same
  have trans : ∀ a b c : String × Value, decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true →
      decide (a.1 ≤ c.1) = true := by
    intro a b c ab bc
    simp only [decide_eq_true_eq] at ab bc ⊢
    exact String.le_trans ab bc
  have total : ∀ a b : String × Value, (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
    intro a b
    simpa using String.le_total a.1 b.1
  unfold Value.object Value.sortMembers
  congr 1
  refine (FvapiProof.Store.N26Build.mergeSort_eq _ trans total
    (List.pairwise_mergeSort trans total l) ?_
    (perm.symm.trans (List.mergeSort_perm l _).symm)).symm
  intro a b ha hb ab ba
  rw [(List.mergeSort_perm l _).mem_iff] at ha hb
  simp only [decide_eq_true_eq] at ab ba
  exact distinct keys a ha b hb (String.le_antisymm ab ba)

theorem completed_object (ms : List (String × Value)) (blobs : Value)
    (keys : ("blobs" :: ms.map (·.1)).Nodup) :
    Value.object ((Value.sortMembers ms).filter (fun field => field.1 != "blobs") ++
      [("blobs", blobs)]) = Value.object (("blobs", blobs) :: ms) := by
  have perm : (Value.sortMembers ms).Perm ms := List.mergeSort_perm _ _
  have keep : (Value.sortMembers ms).filter (fun field => field.1 != "blobs") =
      Value.sortMembers ms := by
    refine List.filter_eq_self.mpr fun m inside => ?_
    rw [List.nodup_cons] at keys
    simp only [bne_iff_ne, ne_eq]
    intro same
    exact keys.1 (List.mem_map.mpr ⟨m, perm.mem_iff.mp inside, same⟩)
  rw [keep]
  refine object_perm ((perm.append_right _).trans List.perm_append_comm) ?_
  rw [((perm.append_right _).trans List.perm_append_comm |>.map _).nodup_iff]
  exact keys

theorem members_val : ∀ ms : List (String × Value),
    Members (ms.map fun m => (m.1, Emit.val m.2)) ms
  | [] => .nil
  | (key, v) :: ms => .cons key (prints_val v) (members_val ms)

theorem prints_pending (stop : Stop) :
    Prints stop.pending (pendingObject stop.core stop.accepted) := by
  unfold Stop.pending pendingObject
  cases stop.core with
  | nil => exact prints_object .nil
  | cons op rest =>
    have tickets : Lists (tickets stop.accepted) (stop.accepted.map Value.str) := by
      rw [List.map_eq_flatMap]
      exact lists_list _ fun id _ => lists_one (prints_val _)
    exact prints_object (.cons op.1 (prints_val op.2)
      (.cons _ (prints_array tickets) (members_val rest)))

theorem prints_stopped (stop : Stop) :
    Prints (.object [("stop_id", .val (.int stop.id)), ("hook", .val (.str stop.point.hook)),
      ("role", .val (.str stop.point.role)), ("occurrence", .val (.int stop.point.occurrence)),
      ("pending", stop.pending)])
      (stoppedValue stop.id stop.point (pendingObject stop.core stop.accepted)) :=
  prints_object (.cons _ (prints_val _) (.cons _ (prints_val _) (.cons _ (prints_val _)
    (.cons _ (prints_val _) (.cons _ (prints_pending stop) .nil)))))

/-- What the frame writes as its header = the completed header of the reply it stands for. -/
theorem prints_header (S : StreamedSha) (r : Inline) : ∃ complete,
    DevProtocol.completeHeader r.denote.1 r.denote.2 = .ok complete ∧
      r.denote.2 = (arenaOf r.machine.persistence.core).attachments.toList ∧
      Prints (r.header (Bodies.of r.machine.persistence.core)) complete := by
  have ok := partOK_of_fits r.fits
  have blobs := prints_entries S (sim_of r.machine.persistence.core) ok
  obtain ⟨v, built, prints⟩ := prints_observation S r.machine ok
  unfold Inline.denote Inline.header
  rw [built]
  cases r.stop with
  | none =>
    refine ⟨_, rfl, rfl, ?_⟩
    rw [completed_object _ _ (by
      show ["blobs", "op", "decision", "result"].Nodup
      decide)]
    exact prints_object (.cons _ blobs (.cons _ (prints_val _) (.cons _ (prints_val _)
      (.cons _ prints .nil))))
  | some stop =>
    have acks : Lists (history (fun ack : Acknowledgment => .one (.val (.str ack.ticket)))
        r.machine.acknowledged) (r.machine.acknowledged.map fun ack => .str ack.ticket) := by
      rw [FvapiProof.Store.Hist.map_eq]
      exact lists_history_one _ fun ack => prints_val _
    refine ⟨_, rfl, rfl, ?_⟩
    rw [completed_object _ _ (by
      show ["blobs", "op", "decision", "stopped", "observation", "acknowledged"].Nodup
      decide)]
    exact prints_object (.cons _ blobs (.cons _ (prints_val _) (.cons _ (prints_val _)
      (.cons _ (prints_stopped stop) (.cons _ prints (.cons _ (prints_array acks) .nil))))))

/-! ## The frame -/

theorem attachments_text : ∀ l : List (Sourced × Value), text (attachments l) =
    (l.map Prod.fst).flatMap fun a => (line a).data.toList ++ (listOf a.bytes).take a.length
  | [] => rfl
  | (a, _) :: l => by
    simp only [attachments, text, attachments_text l, List.map_cons, List.flatMap_cons,
      List.append_assoc, listOf]

/-- The bytes `Reply.write` writes for an inline reply; `none` = it throws before writing (a header
over 16 MiB). -/
def inlineBytes (r : Inline) : Option (List UInt8) :=
  if 16777216 < r.frame.1 then none else some (text r.frame.2)

/-- The counted header size = the completed header's printed size. -/
theorem frame_size (S : StreamedSha) (r : Inline) : ∃ complete,
    DevProtocol.completeHeader r.denote.1 r.denote.2 = .ok complete ∧
      r.frame.1 = (print complete).size := by
  obtain ⟨complete, header, -, prints⟩ := prints_header S r
  refine ⟨complete, header, ?_⟩
  show (r.header _ fun _ => .done).size 0 = _
  rw [size_eq, prints, size_toList, print_text]
  simp [text]

/-- An inline reply's bytes = the frozen `writeFrame`'s for the reply it stands for (both refuse the
same headers), under E-A58 premise S. -/
theorem inlineBytes_eq (S : StreamedSha) (r : Inline) :
    inlineBytes r = frameBytes r.denote.1 r.denote.2 := by
  obtain ⟨complete, header, atts, prints⟩ := prints_header S r
  have ok := partOK_of_fits r.fits
  have sim := sim_of r.machine.persistence.core
  have size : r.frame.1 = (print complete).size := by
    obtain ⟨other, same, size⟩ := frame_size S r
    rw [header] at same
    cases same
    exact size
  have body : text r.frame.2 = (s!"{r.frame.1}\n").toUTF8.data.toList ++ (canonical complete ++
      ((s!"{(Bodies.of r.machine.persistence.core).list.size}\n").toUTF8.data.toList ++
        text (attachments (Bodies.of r.machine.persistence.core).list.toList))) := by
    show text (.bytes _ fun _ => r.header _ fun _ => .bytes _ fun _ => _) = _
    simp only [text, prints fun _ => _]
    rfl
  have count : (Bodies.of r.machine.persistence.core).list.size = r.denote.2.length := by
    rw [atts, ← sim.list, List.length_map, Array.length_toList]
  have bytes : text (attachments (Bodies.of r.machine.persistence.core).list.toList) =
      r.denote.2.flatMap fun a => (s!"{a.id} {a.data.size}\n").toUTF8.data.toList ++
        a.data.data.toList := by
    rw [attachments_text, atts, ← sim.list,
      ← FvapiProof.Store.N26Emit.atts_bytes _ (by
        intro a ha
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
        exact ok e he), List.map_map]
    rfl
  unfold inlineBytes frameBytes
  rw [header]
  dsimp only
  rw [size, body, size, count, bytes, print_text]
  simp only [List.append_assoc]

/-- The IO writer itself: an inline reply within 16 MiB is written as stream writes whose
concatenation = the frozen frame's bytes, then a flush. -/
theorem write_inline (S : StreamedSha) (output : IO.FS.Stream) (r : Inline)
    (small : r.frame.1 ≤ 16777216) : ∃ writes : List ByteArray,
    Reply.write output (.inline r) = (writes.forM output.write >>= fun _ => output.flush) ∧
      frameBytes r.denote.1 r.denote.2 = some (writes.flatMap (·.data.toList)) := by
  refine ⟨chunks DevProtocol.blockBytes r.frame.2
    (ByteArray.emptyWithCapacity DevProtocol.blockBytes), ?_, ?_⟩
  · unfold Reply.write
    dsimp only
    rw [write_eq]
    simp only [Nat.not_lt.mpr small, ↓reduceIte]
  · rw [← inlineBytes_eq S, inlineBytes, chunks_text]
    simp [Nat.not_lt.mpr small]

#print axioms inlineBytes_eq
#print axioms write_inline

end FvapiProof.Store.N26Inline
