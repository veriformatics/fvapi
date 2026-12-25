import FvapiProof.Store.N26Size
import FvapiProof.Store.N22Unique
import Fvapi.Store.ObserveBuild

/-! Store walks SW-N26a: the builder (`ObserveBuild`) = the frozen inline encoder over the
projection. Orders first: under the runtime identity invariant (one entry per key) the tables'
key-order entry lists are the frozen encoder's sorted lists; then the keyed intern simulates the
frozen list-scan intern; then the assembly. -/

namespace FvapiProof.Store.N26Build

open Fvapi.Json Fvapi.Store Fvapi.Store.ModelTables
open FvapiProof.Store.N26Size
open FvapiProof.Store.N22Unique (Single Singletons RuntimeInv)

/-- A stable sort of any permutation of a list that is already sorted, with no two distinct members
comparing equal both ways, is that list. -/
theorem mergeSort_eq {α : Type} (le : α → α → Bool)
    (trans : ∀ a b c : α, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b : α, (le a b || le b a) = true)
    {l l' : List α} (sorted : l.Pairwise fun a b => le a b = true)
    (anti : ∀ a b, a ∈ l → b ∈ l → le a b = true → le b a = true → a = b)
    (perm : l'.Perm l) : l'.mergeSort le = l := by
  have p := (List.mergeSort_perm l' le).trans perm
  exact List.Perm.eq_of_pairwise
    (fun a b ha hb hab hba => anti a b (p.mem_iff.mp ha) hb hab hba)
    (List.pairwise_mergeSort trans total l') sorted p

theorem eq_of_strict {α : Type} (f : α → Nat) : ∀ {l : List α},
    (l.Pairwise fun a b => f a < f b) → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, strict, a, b, ha, hb, same => by
    rw [List.pairwise_cons] at strict
    rcases List.mem_cons.mp ha with ea | ha
    · rcases List.mem_cons.mp hb with eb | hb
      · rw [ea, eb]
      · have := strict.1 b hb
        rw [ea] at same
        omega
    · rcases List.mem_cons.mp hb with eb | hb
      · have := strict.1 a ha
        rw [eb] at same
        omega
      · exact eq_of_strict f strict.2 ha hb same

/-- The stable sort by a Nat key of any permutation of a list whose keys ascend strictly is that
list. -/
theorem sort_nat {α : Type} (f : α → Nat) {l l' : List α}
    (strict : l.Pairwise fun a b => f a < f b) (perm : l'.Perm l) :
    l'.mergeSort (fun a b => decide (f a ≤ f b)) = l := by
  refine mergeSort_eq _ ?_ ?_ ?_ ?_ perm
  · intro a b c ab bc
    simp only [decide_eq_true_eq] at ab bc ⊢
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · refine strict.imp fun {a b} lt => ?_
    simp only [decide_eq_true_eq]
    omega
  · intro a b ha hb ab ba
    simp only [decide_eq_true_eq] at ab ba
    exact eq_of_strict f strict ha hb (by omega)

/-- With one entry per key, a multimap's entries ascend strictly by key. -/
theorem entries_pairwise {κ β : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] (m : Std.TreeMap κ (List (β × Nat)) cmp) (single : Single m)
    (R : κ → κ → Prop) (lt : ∀ a b, cmp a b = .lt → R a b) :
    (entries m).Pairwise fun a b => R a.1.1 b.1.1 := by
  unfold entries
  rw [List.pairwise_flatMap]
  refine ⟨fun kv inside => ?_, ?_⟩
  · have short := single kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inside)
    match h : kv.2 with
    | [] => simp
    | [x] => simp
    | x :: y :: rest =>
      rw [h] at short
      simp only [List.length_cons] at short
      omega
  · refine Std.TreeMap.ordered_keys_toList.imp fun {a b} ordered x hx y hy => ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp hy
    exact lt _ _ ordered

/-- The frozen encoder's live inodes (sorted by id) = the tables' inode entries in key order. -/
theorem sortedLive_eq {t : Core} (wf : t.WF) (s : Singletons t) :
    sortedLive t.project = liveSeq t := by
  have perm : t.project.live.inodes.Perm (liveSeq t) := by
    simp only [Core.project, liveSeq, sortE]
    exact (List.mergeSort_perm _ _).map _
  have ids : ∀ x ∈ entries t.inodes, x.1.2.id = x.1.1 := by
    intro x inside
    unfold entries at inside
    obtain ⟨kv, hkv, hx⟩ := List.mem_flatMap.mp inside
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact wf.ids kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hkv) e he
  have strict : (liveSeq t).Pairwise fun a b => a.id < b.id := by
    unfold liveSeq
    rw [List.pairwise_map]
    refine (entries_pairwise t.inodes s.inodes (fun a b => a < b)
      (fun a b lt => Nat.compare_eq_lt.mp lt)).imp_of_mem fun {a b} ha hb lt => ?_
    rw [ids a ha, ids b hb]
    exact lt
  exact sort_nat Inode.id strict perm

/-- The frozen encoder's file windows (sorted by inode) = the tables' file entries in key order. -/
theorem sortedFiles_eq {t : Core} (s : Singletons t) :
    sortedFiles t.project = (entries t.files).map Core.fileValue := by
  have perm : t.project.files.Perm ((entries t.files).map Core.fileValue) := by
    simp only [Core.project, sortE]
    exact (List.mergeSort_perm _ _).map _
  have strict : ((entries t.files).map Core.fileValue).Pairwise
      fun a b => a.inode < b.inode := by
    rw [List.pairwise_map]
    exact entries_pairwise t.files s.files (fun a b => a < b)
      (fun a b lt => Nat.compare_eq_lt.mp lt)
  exact sort_nat FileWindow.inode strict perm

/-- The frozen encoder's directory windows (sorted by directory) = the tables' directory entries
in key order. -/
theorem sortedDirs_eq {t : Core} (s : Singletons t) :
    sortedDirs t.project = (entries t.directories).map Core.directoryValue := by
  have perm : t.project.directories.Perm ((entries t.directories).map Core.directoryValue) := by
    simp only [Core.project, sortE]
    exact (List.mergeSort_perm _ _).map _
  have strict : ((entries t.directories).map Core.directoryValue).Pairwise
      fun a b => a.directory < b.directory := by
    rw [List.pairwise_map]
    exact entries_pairwise t.directories s.directories (fun a b => a < b)
      (fun a b lt => Nat.compare_eq_lt.mp lt)
  exact sort_nat DirectoryWindow.directory strict perm

/-- The V15 binding comparator as a proposition. -/
theorem bindingLe_iff (a b : Binding) :
    ((if a.parent = b.parent then a.name ≤ b.name else a.parent ≤ b.parent : Bool) = true) ↔
      (a.parent < b.parent ∨ (a.parent = b.parent ∧ a.name ≤ b.name)) := by
  by_cases h : a.parent = b.parent
  · simp [h]
  · simp only [h, ↓reduceIte, decide_eq_true_eq, false_and, or_false]
    omega

/-- Strictly ascending by (parent, name). -/
abbrev StrictB (l : List Binding) : Prop :=
  l.Pairwise fun a b => a.parent < b.parent ∨ (a.parent = b.parent ∧ a.name < b.name)

theorem eq_of_strictB : ∀ {l : List Binding}, StrictB l →
    ∀ {a b : Binding}, a ∈ l → b ∈ l → a.parent = b.parent → a.name = b.name → a = b
  | [], _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: xs, strict, a, b, ha, hb, sp, sn => by
    rw [StrictB, List.pairwise_cons] at strict
    rcases List.mem_cons.mp ha with ea | ha
    · rcases List.mem_cons.mp hb with eb | hb
      · rw [ea, eb]
      · rcases strict.1 b hb with lt | ⟨-, lt⟩
        · rw [ea] at sp
          omega
        · rw [ea] at sn
          rw [sn] at lt
          exact absurd lt (String.lt_irrefl _)
    · rcases List.mem_cons.mp hb with eb | hb
      · rcases strict.1 a ha with lt | ⟨-, lt⟩
        · rw [eb] at sp
          omega
        · rw [eb] at sn
          rw [← sn] at lt
          exact absurd lt (String.lt_irrefl _)
      · exact eq_of_strictB strict.2 ha hb sp sn

/-- `sortBindings` of any permutation of a list strictly ascending by (parent, name) is that
list. -/
theorem sortBindings_eq {l l' : List Binding} (strict : StrictB l) (perm : l'.Perm l) :
    ModelObserve.sortBindings l' = l := by
  unfold ModelObserve.sortBindings
  refine mergeSort_eq _ ?_ ?_ ?_ ?_ perm
  · intro a b c ab bc
    rw [bindingLe_iff] at ab bc ⊢
    rcases ab with ab | ⟨ab, an⟩ <;> rcases bc with bc | ⟨bc, bn⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, String.le_trans an bn⟩
  · intro a b
    rw [Bool.or_eq_true, bindingLe_iff, bindingLe_iff]
    by_cases h : a.parent = b.parent
    · rcases String.le_total a.name b.name with le | le
      · exact Or.inl (Or.inr ⟨h, le⟩)
      · exact Or.inr (Or.inr ⟨h.symm, le⟩)
    · rcases Nat.lt_or_gt_of_ne h with lt | gt
      · exact Or.inl (Or.inl lt)
      · exact Or.inr (Or.inl gt)
  · refine List.Pairwise.imp (fun {a b} lt => ?_) strict
    rw [bindingLe_iff]
    rcases lt with lt | ⟨same, lt⟩
    · exact Or.inl lt
    · exact Or.inr ⟨same, String.not_lt.mp (String.lt_asymm lt)⟩
  · intro a b ha hb ab ba
    rw [bindingLe_iff] at ab ba
    have sameParent : a.parent = b.parent := by
      rcases ab with ab | ⟨ab, -⟩ <;> rcases ba with ba | ⟨ba, -⟩ <;> omega
    have sameName : a.name = b.name := by
      rcases ab with ab | ⟨-, an⟩
      · omega
      · rcases ba with ba | ⟨-, bn⟩
        · omega
        · exact String.le_antisymm an bn
    exact eq_of_strictB strict ha hb sameParent sameName

theorem string_lt {a b : String} (lt : compare a b = .lt) : a < b :=
  compareOfLessAndEq_eq_lt.mp lt

/-- One version's entries as bindings of `directory`, in name order: strictly ascending. -/
theorem version_strict (directory : Nat) (m : NameMap) (single : Single m) :
    StrictB ((entries m).map fun x => (⟨directory, x.1.1, x.1.2⟩ : Binding)) := by
  rw [StrictB, List.pairwise_map]
  exact (entries_pairwise m single (fun a b => a < b) fun a b lt => string_lt lt).imp
    fun {a b} lt => Or.inr ⟨rfl, lt⟩

/-- The frozen bindings of one version, sorted = its entries in name order. -/
theorem sortVersion_eq (directory : Nat) (m : NameMap) (single : Single m) :
    ModelObserve.sortBindings (Core.version directory m) =
      (entries m).map fun x => (⟨directory, x.1.1, x.1.2⟩ : Binding) := by
  refine sortBindings_eq (version_strict directory m single) ?_
  unfold Core.version sortE
  exact (List.mergeSort_perm _ _).map _

/-- The live binding entries in (parent, name) order: strictly ascending. -/
theorem live_strict {t : Core} (s : Singletons t) :
    StrictB ((nameEntries t.names).map Core.bindingValue) := by
  rw [StrictB, List.pairwise_map]
  unfold nameEntries
  rw [List.pairwise_flatMap]
  refine ⟨fun kv inside => ?_, ?_⟩
  · rw [List.pairwise_map]
    have single := s.names kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inside)
    exact (entries_pairwise kv.2 single (fun a b => a < b) fun a b lt => string_lt lt).imp
      fun {a b} lt => Or.inr ⟨rfl, lt⟩
  · refine Std.TreeMap.ordered_keys_toList.imp fun {a b} ordered x hx y hy => ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp hy
    exact Or.inl (Nat.compare_eq_lt.mp ordered)

/-- The frozen live bindings, sorted = the tables' binding entries in (parent, name) order. -/
theorem sortLive_eq {t : Core} (s : Singletons t) :
    ModelObserve.sortBindings t.project.live.bindings =
      (nameEntries t.names).map Core.bindingValue := by
  refine sortBindings_eq (live_strict s) ?_
  simp only [Core.project, sortE]
  exact (List.mergeSort_perm _ _).map _

open private Fvapi.Store.ModelObserve.Arena Fvapi.Store.ModelObserve.intern
  Fvapi.Store.ModelObserve.Arena.attachments Fvapi.Store.ModelObserve.image
  Fvapi.Store.ModelObserve.images Fvapi.Store.ModelObserve.bindings
  Fvapi.Store.ModelObserve.Arena.mk from Fvapi.Store.ModelObserve

/-- The keyed arena simulates the frozen one: the same attachments in order, and the index answers
the frozen first-match scan. -/
structure Sim (b : ObserveBuild.Arena) (a : Fvapi.Store.ModelObserve.Arena) : Prop where
  attachments : b.attachments.toList = Fvapi.Store.ModelObserve.Arena.attachments a
  index : ∀ bytes : List UInt8, b.index[bytes]? =
    ((Fvapi.Store.ModelObserve.Arena.attachments a).find?
      (fun item => item.data.data.toList == bytes)).map (·.id)

theorem sim_empty : Sim {} (Fvapi.Store.ModelObserve.Arena.mk []) :=
  ⟨rfl, fun bytes => by simp⟩

/-- The keyed intern = the frozen list-scan intern: same id, simulation kept. -/
theorem intern_sim {b : ObserveBuild.Arena} {a : Fvapi.Store.ModelObserve.Arena} (sim : Sim b a)
    (bytes : Bytes) :
    Sim (ObserveBuild.intern b bytes).1 (Fvapi.Store.ModelObserve.intern a bytes).1 ∧
      (ObserveBuild.intern b bytes).2 = (Fvapi.Store.ModelObserve.intern a bytes).2 := by
  have found := sim.index bytes
  have size : b.attachments.size = (Fvapi.Store.ModelObserve.Arena.attachments a).length := by
    rw [← sim.attachments, Array.length_toList]
  unfold ObserveBuild.intern Fvapi.Store.ModelObserve.intern
  cases scan : (Fvapi.Store.ModelObserve.Arena.attachments a).find?
      (fun item => item.data.data.toList == bytes) with
  | some item =>
    rw [scan] at found
    simp only [Option.map_some] at found
    simp only [found]
    exact ⟨sim, trivial⟩
  | none =>
    rw [scan] at found
    simp only [Option.map_none] at found
    simp only [found, size]
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · simp only [Array.toList_push, sim.attachments]
    · intro other
      rw [Std.HashMap.getElem?_insert, List.find?_append]
      by_cases same : bytes = other
      · subst same
        simp [scan]
      · have differ : (bytes == other) = false := by simpa using same
        simp [differ, sim.index other]

theorem image_sim {b : ObserveBuild.Arena} {a : Fvapi.Store.ModelObserve.Arena} (sim : Sim b a)
    (inode : Inode) :
    Sim (ObserveBuild.image b inode).1 (Fvapi.Store.ModelObserve.image a inode).1 ∧
      (ObserveBuild.image b inode).2 = (Fvapi.Store.ModelObserve.image a inode).2 := by
  have step := intern_sim sim inode.bytes
  unfold ObserveBuild.image Fvapi.Store.ModelObserve.image
  dsimp only
  exact ⟨step.1, by rw [step.2]⟩

/-- Imaging a node list: the builder's pushed fold simulates a frozen snoc fold given by its two
step equations. -/
theorem images_sim (step : Fvapi.Store.ModelObserve.Arena × List Value → Inode →
      Fvapi.Store.ModelObserve.Arena × List Value)
    (stepArena : ∀ acc node, (step acc node).1 = (Fvapi.Store.ModelObserve.image acc.1 node).1)
    (stepValues : ∀ acc node,
      (step acc node).2 = acc.2 ++ [(Fvapi.Store.ModelObserve.image acc.1 node).2]) :
    ∀ (nodes : List Inode) (acc : ObserveBuild.Arena × Array Value)
      (facc : Fvapi.Store.ModelObserve.Arena × List Value),
      Sim acc.1 facc.1 → acc.2.toList = facc.2 →
      Sim (nodes.foldl ObserveBuild.imageStep acc).1 (nodes.foldl step facc).1 ∧
        (nodes.foldl ObserveBuild.imageStep acc).2.toList = (nodes.foldl step facc).2
  | [], _, _, sim, same => ⟨sim, same⟩
  | node :: rest, acc, facc, sim, same => by
    have one := image_sim sim node
    rw [List.foldl_cons, List.foldl_cons]
    refine images_sim step stepArena stepValues rest _ _ ?_ ?_
    · rw [stepArena]
      exact one.1
    · rw [stepValues]
      simp only [ObserveBuild.imageStep, Array.toList_push, same, one.2]

/-- The frozen `images` from a simulated arena. -/
theorem images_frozen {b : ObserveBuild.Arena} {a : Fvapi.Store.ModelObserve.Arena}
    (sim : Sim b a) (nodes : List Inode) :
    Sim (nodes.foldl ObserveBuild.imageStep (b, #[])).1
        (Fvapi.Store.ModelObserve.images a nodes).1 ∧
      (nodes.foldl ObserveBuild.imageStep (b, #[])).2.toList =
        (Fvapi.Store.ModelObserve.images a nodes).2 := by
  have key := images_sim (fun (acc : Fvapi.Store.ModelObserve.Arena × List Value) node =>
      let (arena, values) := acc
      let (arena, value) := Fvapi.Store.ModelObserve.image arena node
      (arena, values ++ [value]))
    (by intro acc node; rfl) (by intro acc node; rfl) nodes (b, #[]) (a, []) sim rfl
  unfold Fvapi.Store.ModelObserve.images
  exact key

theorem liveImages_fold (t : Core) :
    ObserveBuild.liveImages t = (liveSeq t).foldl ObserveBuild.imageStep ({}, #[]) := by
  unfold ObserveBuild.liveImages liveSeq
  rw [entries_fold (step := fun acc _ i => ObserveBuild.imageStep acc i)]
  · rw [List.foldl_map]
  · intro acc k l
    rfl

/-- One file window: the builder's object = the one the frozen step appends; simulation kept. -/
theorem fileWindow_sim {b : ObserveBuild.Arena} {a : Fvapi.Store.ModelObserve.Arena}
    (sim : Sim b a) (values : List Value) (x : (Nat × FileSlot) × Nat) :
    Sim (ObserveBuild.fileWindow b x.1.1 x.1.2).1 (fileStep (a, values) (Core.fileValue x)).1 ∧
      (fileStep (a, values) (Core.fileValue x)).2 =
        values ++ [(ObserveBuild.fileWindow b x.1.1 x.1.2).2] := by
  rcases x with ⟨⟨inode, slot⟩, stamp⟩
  rcases slot with ⟨stable, pending⟩
  cases stable with
  | none =>
    have pend := images_frozen sim (pending.map id)
    unfold fileStep ObserveBuild.fileWindow Core.fileValue
    dsimp only
    exact ⟨pend.1, by rw [pend.2]⟩
  | some s =>
    have one := image_sim sim s
    have pend := images_frozen one.1 (pending.map id)
    unfold fileStep ObserveBuild.fileWindow Core.fileValue
    dsimp only
    exact ⟨pend.1, by rw [pend.2, one.2]⟩

/-- The file loop: the builder's pushed fold simulates the frozen fold of `fileStep`. -/
theorem fileWindows_sim : ∀ (xs : List ((Nat × FileSlot) × Nat))
    (acc : ObserveBuild.Arena × Array Value)
    (facc : Fvapi.Store.ModelObserve.Arena × List Value),
    Sim acc.1 facc.1 → acc.2.toList = facc.2 →
    Sim (xs.foldl (fun acc x => ObserveBuild.windowStep acc x.1.1 x.1.2) acc).1
        (xs.foldl (fun acc x => fileStep acc (Core.fileValue x)) facc).1 ∧
      (xs.foldl (fun acc x => ObserveBuild.windowStep acc x.1.1 x.1.2) acc).2.toList =
        (xs.foldl (fun acc x => fileStep acc (Core.fileValue x)) facc).2
  | [], _, _, sim, same => ⟨sim, same⟩
  | x :: rest, acc, facc, sim, same => by
    rcases facc with ⟨a, values⟩
    have one := fileWindow_sim sim values x
    rw [List.foldl_cons, List.foldl_cons]
    refine fileWindows_sim rest _ _ one.1 ?_
    rw [one.2]
    simp only [ObserveBuild.windowStep, Array.toList_push]
    rw [same]

theorem fileWindows_fold (t : Core) (arena : ObserveBuild.Arena) :
    ObserveBuild.fileWindows t arena =
      (entries t.files).foldl (fun acc x => ObserveBuild.windowStep acc x.1.1 x.1.2)
        (arena, #[]) := by
  unfold ObserveBuild.fileWindows
  rw [entries_fold (step := fun acc inode slot => ObserveBuild.windowStep acc inode slot)]
  intro acc k l
  rfl

theorem foldl_push {α β : Type} (g : α → β) : ∀ (xs : List α) (out : Array β),
    (xs.foldl (fun out x => out.push (g x)) out).toList = out.toList ++ xs.map g
  | [], out => by simp
  | x :: xs, out => by
    rw [List.foldl_cons, foldl_push g xs]
    simp

theorem bindingItems_toList (parent : Nat) (names : NameMap) (out : Array Value) :
    (ObserveBuild.bindingItems parent names out).toList =
      out.toList ++ (entries names).map fun x =>
        ModelObserve.bindingValue ⟨parent, x.1.1, x.1.2⟩ := by
  unfold ObserveBuild.bindingItems
  rw [entries_fold (step := fun out name inode =>
    out.push (ModelObserve.bindingValue ⟨parent, name, inode⟩))]
  · exact foldl_push (fun x : (String × Nat) × Nat =>
      ModelObserve.bindingValue ⟨parent, x.1.1, x.1.2⟩) _ _
  · intro acc k l
    rfl

/-- One version: the builder's array = the frozen sorted bindings array. -/
theorem version_eq (d : Nat) (m : NameMap) (single : Single m) :
    ObserveBuild.version d m = Fvapi.Store.ModelObserve.bindings (Core.version d m) := by
  unfold ObserveBuild.version Fvapi.Store.ModelObserve.bindings
  rw [bindingItems_toList, sortVersion_eq d m single, List.map_map]
  rfl

theorem entries_mem {κ β : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] {m : Std.TreeMap κ (List (β × Nat)) cmp} {x : (κ × β) × Nat}
    (inside : x ∈ entries m) : ∃ l, m[x.1.1]? = some l ∧ (x.1.2, x.2) ∈ l := by
  unfold entries at inside
  obtain ⟨kv, hkv, hx⟩ := List.mem_flatMap.mp inside
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact ⟨kv.2, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hkv, he⟩

/-- One directory window: the builder's object = the frozen object. -/
theorem directoryWindow_eq (x : (Nat × DirSlot) × Nat) (stable : Single x.1.2.stable)
    (pending : ∀ v ∈ x.1.2.pending, Single v) :
    ObserveBuild.directoryWindow x.1.1 x.1.2 = dirObject (Core.directoryValue x) := by
  have pend : x.1.2.pending.map (ObserveBuild.version x.1.1) =
      (x.1.2.pending.map (Core.version x.1.1)).map Fvapi.Store.ModelObserve.bindings := by
    rw [FvapiProof.Store.Hist.map_eq, FvapiProof.Store.Hist.map_eq, List.map_map]
    apply List.map_congr_left
    intro v inside
    exact version_eq x.1.1 v (pending v ((FvapiProof.Store.Hist.mem_toList v _).mp inside))
  unfold ObserveBuild.directoryWindow dirObject Core.directoryValue
  dsimp only
  rw [version_eq _ _ stable, pend]

/-- The builder's directory windows = the frozen encoder's. -/
theorem directoryWindows_toList (t : Core) (s : Singletons t) :
    (ObserveBuild.directoryWindows t).toList = (sortedDirs t.project).map dirObject := by
  rw [sortedDirs_eq s, List.map_map]
  unfold ObserveBuild.directoryWindows
  rw [entries_fold (step := fun out d slot => out.push (ObserveBuild.directoryWindow d slot))]
  · rw [foldl_push (fun x : (Nat × DirSlot) × Nat => ObserveBuild.directoryWindow x.1.1 x.1.2)]
    simp only [List.nil_append]
    apply List.map_congr_left
    intro x inside
    obtain ⟨l, found, he⟩ := entries_mem inside
    have singles := s.versions x.1.1 l found (x.1.2, x.2) he
    exact directoryWindow_eq x singles.1 singles.2
  · intro acc k l
    rfl

/-- The builder's live bindings = the frozen encoder's sorted live bindings. -/
theorem liveBindings_toList (t : Core) (s : Singletons t) :
    (ObserveBuild.liveBindings t).toList =
      (ModelObserve.sortBindings t.project.live.bindings).map ModelObserve.bindingValue := by
  rw [sortLive_eq s]
  unfold ObserveBuild.liveBindings nameEntries
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize t.names.toList = kvs
  suffices ∀ out : Array Value,
      (kvs.foldl (fun out kv => ObserveBuild.bindingItems kv.1 kv.2 out) out).toList =
        out.toList ++ ((kvs.flatMap fun kv => (entries kv.2).map fun x =>
          (((kv.1, x.1.1), x.1.2), x.2)).map Core.bindingValue).map
            ModelObserve.bindingValue by
    simpa using this #[]
  induction kvs with
  | nil => intro out; simp
  | cons kv rest ih =>
    intro out
    rw [List.foldl_cons, ih, bindingItems_toList]
    simp only [List.flatMap_cons, List.map_append, List.map_map, List.append_assoc,
      Function.comp_def, Core.bindingValue]

/-- The frozen `windows` over the projection, in the tables' key order (runtime identity
invariant). -/
theorem windowsR_tables (m : ModelIO.MachineOf Persistence) (t : Core)
    (hp : m.persistence = t.project) (wf : t.WF) (s : Singletons t) :
    windowsR m =
      (let live := Fvapi.Store.ModelObserve.images (Fvapi.Store.ModelObserve.Arena.mk [])
        (liveSeq t)
       let files := (entries t.files).foldl (fun acc x => fileStep acc (Core.fileValue x))
        (live.1, [])
       (files.1, Value.object [("root", .int t.root), ("parent", .int t.parent),
        ("lock", .int t.lock),
        ("live", .object [("inodes", .arr live.2),
          ("bindings", Fvapi.Store.ModelObserve.bindings t.project.live.bindings)]),
        ("files", .arr files.2), ("directories", .arr ((sortedDirs t.project).map dirObject)),
        ("selector", ModelObserve.selectorValue t.project)])) := by
  unfold windowsR
  rw [hp]
  dsimp only
  rw [sortedLive_eq wf s, sortedFiles_eq s, List.foldl_map]
  rfl

/-- SW-N26a builder: its value + attachments = the frozen inline encoder's over the projection
(value, attachment order, ids, bytes), on every machine carrying the runtime identity invariant. -/
theorem build_eq (machine : ModelIO.MachineOf Tables)
    (inv : RuntimeInv machine.persistence.core) :
    ObserveBuild.build machine = .ok
      (observationR (machine.map Tables.project) (windowsR (machine.map Tables.project)).1
          (windowsR (machine.map Tables.project)).2,
        Fvapi.Store.ModelObserve.Arena.attachments
          (windowsR (machine.map Tables.project)).1) := by
  have wf := machine.persistence.wf
  have s := inv.single
  have live := images_frozen sim_empty (liveSeq machine.persistence.core)
  rw [← liveImages_fold] at live
  have files := fileWindows_sim (entries machine.persistence.core.files)
    ((ObserveBuild.liveImages machine.persistence.core).1, #[])
    ((Fvapi.Store.ModelObserve.images (Fvapi.Store.ModelObserve.Arena.mk [])
      (liveSeq machine.persistence.core)).1, []) live.1 rfl
  rw [← fileWindows_fold] at files
  rw [windowsR_tables (machine.map Tables.project) machine.persistence.core rfl wf s]
  unfold ObserveBuild.build observationR Fvapi.Store.ModelObserve.bindings
  dsimp only
  simp only [completeHeader_eq, Bind.bind, Except.bind, field_blobs, live.2, files.2,
    files.1.attachments, liveBindings_toList _ s, directoryWindows_toList _ s]
  rfl

#print axioms build_eq

end FvapiProof.Store.N26Build
