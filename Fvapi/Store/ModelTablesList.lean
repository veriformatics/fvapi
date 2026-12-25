import Std

/-! Store walks SW-N22, list layer: a frozen model list = its keyed entries sorted by write stamp.
Two stamp-strict lists with the same entries are equal, so each frozen list edit (filter-all +
snoc, erase, in-place map) is the stamp sort of the edited multimap. -/
namespace Fvapi.Store.ModelTables

open Std

/-- Write order: stamp ascending. -/
@[inline] def stampLe {α : Type} (a b : α × Nat) : Bool := a.2 ≤ b.2

/-- Entries in write order. -/
def sortE {α : Type} (xs : List (α × Nat)) : List (α × Nat) := xs.mergeSort stampLe

/-- A multimap's entries tagged with their keys: key order, then list order. -/
def entries {κ β : Type} {cmp : κ → κ → Ordering} (m : TreeMap κ (List (β × Nat)) cmp) :
    List ((κ × β) × Nat) :=
  m.toList.flatMap fun kv => kv.2.map fun e => ((kv.1, e.1), e.2)

section Sorting

variable {α : Type}

/-- Stamps strictly ascending. -/
abbrev Strict (xs : List (α × Nat)) : Prop := xs.Pairwise fun a b => a.2 < b.2

/-- Stamps pairwise distinct. -/
abbrev Distinct (xs : List (α × Nat)) : Prop := xs.Pairwise fun a b => a.2 ≠ b.2

theorem stampLe_trans (a b c : α × Nat) (ab : stampLe a b = true) (bc : stampLe b c = true) :
    stampLe a c = true := by
  simp only [stampLe, decide_eq_true_eq] at *
  omega

theorem stampLe_total (a b : α × Nat) : (stampLe a b || stampLe b a) = true := by
  simp only [stampLe, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem Strict.distinct {xs : List (α × Nat)} (s : Strict xs) : Distinct xs :=
  s.imp fun h => Nat.ne_of_lt h

theorem Distinct.perm {xs ys : List (α × Nat)} (p : xs.Perm ys) (d : Distinct xs) :
    Distinct ys :=
  (p.pairwise_iff fun h => Ne.symm h).mp d

theorem Distinct.sublist {xs ys : List (α × Nat)} (sub : xs.Sublist ys) (d : Distinct ys) :
    Distinct xs :=
  List.Pairwise.sublist sub d

theorem perm_sortE (xs : List (α × Nat)) : (sortE xs).Perm xs := List.mergeSort_perm xs stampLe

theorem strict_sortE {xs : List (α × Nat)} (d : Distinct xs) : Strict (sortE xs) := by
  have le := List.pairwise_mergeSort stampLe_trans stampLe_total xs
  have ne : Distinct (sortE xs) := d.perm (perm_sortE xs).symm
  exact (le.and ne).imp fun h => by
    have h1 := h.1
    simp only [stampLe, decide_eq_true_eq] at h1
    exact Nat.lt_of_le_of_ne h1 h.2

/-- Strictly sorted lists with the same members are equal. -/
theorem strict_unique : ∀ {xs ys : List (α × Nat)}, Strict xs → Strict ys →
    (∀ x, x ∈ xs ↔ x ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, same => absurd ((same y).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, same => absurd ((same x).mp (List.mem_cons_self ..)) List.not_mem_nil
  | x :: xs, y :: ys, px, py, same => by
    have pxs := List.pairwise_cons.mp px
    have pys := List.pairwise_cons.mp py
    have heads : x = y := by
      rcases List.mem_cons.mp ((same x).mp (List.mem_cons_self ..)) with equal | later
      · exact equal
      · rcases List.mem_cons.mp ((same y).mpr (List.mem_cons_self ..)) with equal' | later'
        · exact equal'.symm
        · exact absurd (pxs.1 y later') (Nat.lt_asymm (pys.1 x later))
    subst heads
    congr 1
    refine strict_unique pxs.2 pys.2 fun z => ⟨fun inside => ?_, fun inside => ?_⟩
    · rcases List.mem_cons.mp ((same z).mp (List.mem_cons_of_mem _ inside)) with equal | later
      · subst equal
        exact absurd (pxs.1 _ inside) (Nat.lt_irrefl _)
      · exact later
    · rcases List.mem_cons.mp ((same z).mpr (List.mem_cons_of_mem _ inside)) with equal | later
      · subst equal
        exact absurd (pys.1 _ inside) (Nat.lt_irrefl _)
      · exact later

/-- The sort of `xs` = any stamp-strict permutation of it. -/
theorem sortE_eq {xs L : List (α × Nat)} (p : xs.Perm L) (s : Strict L) : sortE xs = L :=
  strict_unique (strict_sortE (s.distinct.perm p.symm)) s
    fun _ => ((perm_sortE xs).trans p).mem_iff

/-- First match on a strict list = the matching member with the least stamp. -/
theorem find?_least {p : α × Nat → Bool} :
    ∀ {L : List (α × Nat)} {x : α × Nat}, Strict L → x ∈ L → p x = true →
      (∀ y ∈ L, p y = true → x.2 ≤ y.2) → L.find? p = some x
  | [], _, _, inside, _, _ => absurd inside List.not_mem_nil
  | a :: rest, x, s, inside, px, least => by
    have s' := List.pairwise_cons.mp s
    by_cases pa : p a = true
    · rw [List.find?_cons_of_pos pa]
      rcases List.mem_cons.mp inside with same | later
      · rw [same]
      · exact absurd (least a (List.mem_cons_self ..) pa) (Nat.not_le_of_lt (s'.1 x later))
    · rw [List.find?_cons_of_neg pa]
      rcases List.mem_cons.mp inside with same | later
      · subst same
        exact absurd px pa
      · exact find?_least s'.2 later px fun y y_in py => least y (List.mem_cons_of_mem _ y_in) py

end Sorting

section Entries

variable {κ β : Type} {cmp : κ → κ → Ordering}

theorem mem_entries [TransCmp cmp] [LawfulEqCmp cmp] {m : TreeMap κ (List (β × Nat)) cmp}
    {k : κ} {v : β} {s : Nat} :
    ((k, v), s) ∈ entries m ↔ ∃ l, m[k]? = some l ∧ (v, s) ∈ l := by
  simp only [entries, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨k', l⟩, inMap, ⟨v', s'⟩, inList, same⟩
    simp only [Prod.mk.injEq] at same
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
    exact ⟨l, TreeMap.mem_toList_iff_getElem?_eq_some.mp inMap, inList⟩
  · rintro ⟨l, found, inList⟩
    exact ⟨(k, l), TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, (v, s), inList, rfl⟩

/-- Entries whose key differs from `k`, by key alone (every element of a key's list carries it). -/
theorem filter_entries_key [BEq κ] (m : TreeMap κ (List (β × Nat)) cmp) (k : κ) :
    (entries m).filter (fun x => !(x.1.1 == k)) =
      (m.toList.filter fun kv => !(kv.1 == k)).flatMap
        fun kv => kv.2.map fun e => ((kv.1, e.1), e.2) := by
  unfold entries
  generalize m.toList = kvs
  induction kvs with
  | nil => rfl
  | cons kv rest ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    by_cases same : (kv.1 == k) = true
    · have none : (kv.2.map fun e => ((kv.1, e.1), e.2)).filter (fun x => !(x.1.1 == k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x inside
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp inside
        simp [same]
      simp [same, none]
    · have all : (kv.2.map fun e => ((kv.1, e.1), e.2)).filter (fun x => !(x.1.1 == k)) =
          kv.2.map fun e => ((kv.1, e.1), e.2) := by
        rw [List.filter_eq_self]
        intro x inside
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp inside
        simp [same]
      simp [same, all]

/-- `insert` = the old entries without the key, then the new list (up to order). -/
theorem entries_insert_perm [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulBEqCmp cmp]
    (m : TreeMap κ (List (β × Nat)) cmp) (k : κ) (l : List (β × Nat)) :
    (entries (m.insert k l)).Perm
      ((entries m).filter (fun x => !(x.1.1 == k)) ++ l.map fun e => ((k, e.1), e.2)) := by
  have p := (TreeMap.toList_insert_perm (t := m) (k := k) (v := l)).flatMap_right
    (fun kv => kv.2.map fun e => ((kv.1, e.1), e.2))
  refine p.trans ?_
  rw [List.flatMap_cons, filter_entries_key]
  have same : (m.toList.filter fun x => decide ¬(k == x.fst) = true) =
      m.toList.filter fun kv => !(kv.1 == k) := by
    apply List.filter_congr
    intro kv _
    have sym : (k == kv.1) = (kv.1 == k) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact eq_comm
    simp [sym]
  rw [same]
  exact List.perm_append_comm

theorem nodup_toList [TransCmp cmp] (m : TreeMap κ (List (β × Nat)) cmp) : m.toList.Nodup :=
  TreeMap.distinct_keys_toList.imp fun distinct same => distinct (by
    rw [same]
    exact ReflCmp.compare_self)

/-- `erase` = the old entries without the key (up to order). -/
theorem entries_erase_perm [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulEqCmp cmp]
    (m : TreeMap κ (List (β × Nat)) cmp) (k : κ) :
    (entries (m.erase k)).Perm ((entries m).filter fun x => !(x.1.1 == k)) := by
  rw [filter_entries_key]
  unfold entries
  apply List.Perm.flatMap_right
  rw [List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList m).sublist List.filter_sublist)]
  rintro ⟨k', l⟩
  rw [TreeMap.mem_toList_iff_getElem?_eq_some, List.mem_filter,
    TreeMap.mem_toList_iff_getElem?_eq_some, TreeMap.getElem?_erase]
  by_cases same : k = k'
  · subst same
    simp [ReflCmp.compare_self]
  · have ne : ¬ cmp k k' = .eq := fun h => same (LawfulEqCmp.compare_eq_iff_eq.mp h)
    have ne' : (k' == k) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun h => same h.symm
    simp [ne, ne']

/-- `map` over each key's list, stamps kept: the same entries, mapped. -/
theorem entries_map {γ : Type} (m : TreeMap κ (List (β × Nat)) cmp) (f : κ → β → γ) :
    entries (m.map fun k l => l.map fun e => (f k e.1, e.2)) =
      (entries m).map fun x => ((x.1.1, f x.1.1 x.1.2), x.2) := by
  unfold entries
  rw [TreeMap.toList_map, List.flatMap_map, List.map_flatMap]
  congr 1
  funext kv
  simp

variable [TransCmp cmp] [BEq κ] [LawfulBEq κ]

/-- Filter-all + snoc: an insert at a stamp above every live one. -/
theorem sortE_insert [LawfulBEqCmp cmp] {m : TreeMap κ (List (β × Nat)) cmp} {k : κ} {v : β}
    {c : Nat} (d : Distinct (entries m)) (below : ∀ x ∈ entries m, x.2 < c) :
    sortE (entries (m.insert k [(v, c)])) =
      (sortE (entries m)).filter (fun x => !(x.1.1 == k)) ++ [((k, v), c)] := by
  apply sortE_eq
  · refine (entries_insert_perm m k [(v, c)]).trans ?_
    simp only [List.map_cons, List.map_nil]
    exact ((perm_sortE (entries m)).symm.filter _).append_right _
  · refine List.pairwise_append.mpr ⟨(strict_sortE d).filter _, List.pairwise_singleton _ _, ?_⟩
    intro a a_in b b_in
    rw [List.mem_singleton] at b_in
    subst b_in
    exact below a ((perm_sortE _).subset (List.mem_filter.mp a_in).1)

/-- Erase: the sorted entries without the key. -/
theorem sortE_erase [LawfulEqCmp cmp] {m : TreeMap κ (List (β × Nat)) cmp} {k : κ}
    (d : Distinct (entries m)) :
    sortE (entries (m.erase k)) = (sortE (entries m)).filter fun x => !(x.1.1 == k) :=
  sortE_eq ((entries_erase_perm m k).trans ((perm_sortE (entries m)).symm.filter _))
    ((strict_sortE d).filter _)

/-- A stamp-keeping map commutes with the sort. -/
theorem sortE_map {α γ : Type} {xs : List (α × Nat)} (f : α → γ) (d : Distinct xs) :
    sortE (xs.map fun x => (f x.1, x.2)) = (sortE xs).map fun x => (f x.1, x.2) := by
  apply sortE_eq
  · exact ((perm_sortE xs).map _).symm
  · exact List.pairwise_map.mpr ((strict_sortE d).imp id)

end Entries

section Lookup

variable {κ β : Type} {cmp : κ → κ → Ordering} [TransCmp cmp] [BEq κ] [LawfulBEq κ]
  [LawfulEqCmp cmp]

/-- The frozen first match of a key = the head of that key's list. -/
theorem find?_key {m : TreeMap κ (List (β × Nat)) cmp} (d : Distinct (entries m))
    (ascending : ∀ (k : κ) (l : List (β × Nat)), m[k]? = some l → Strict l) (k : κ) :
    (sortE (entries m)).find? (fun x => x.1.1 == k) =
      match m[k]? with
      | some (e :: _) => some ((k, e.1), e.2)
      | _ => none := by
  split
  · rename_i e rest found
    apply find?_least (strict_sortE d)
    · exact (perm_sortE _).mem_iff.mpr (mem_entries.mpr ⟨_, found, List.mem_cons_self ..⟩)
    · simp
    · rintro ⟨⟨k', v'⟩, s'⟩ inside key
      simp only [beq_iff_eq] at key
      subst key
      obtain ⟨l, found', mem⟩ := mem_entries.mp ((perm_sortE _).mem_iff.mp inside)
      rw [found] at found'
      cases found'
      rcases List.mem_cons.mp mem with same | later
      · cases same
        exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp (ascending _ _ found)).1 _ later)
  · rename_i none_case
    rw [List.find?_eq_none]
    rintro ⟨⟨k', v'⟩, s'⟩ inside key
    simp only [beq_iff_eq] at key
    subst key
    obtain ⟨l, found', mem⟩ := mem_entries.mp ((perm_sortE _).mem_iff.mp inside)
    cases l with
    | nil => exact absurd mem List.not_mem_nil
    | cons e rest => exact none_case e rest found'

end Lookup

section WF

variable {κ β : Type} {cmp : κ → κ → Ordering}

/-- A multimap a frozen list projects from: stamps distinct, each key's list ascending, every stamp
below the clock. -/
structure MapWF (m : TreeMap κ (List (β × Nat)) cmp) (c : Nat) : Prop where
  distinct : Distinct (entries m)
  ascending : ∀ (k : κ) (l : List (β × Nat)), m[k]? = some l → Strict l
  below : ∀ x ∈ entries m, x.2 < c

theorem MapWF.raise {m : TreeMap κ (List (β × Nat)) cmp} {c c' : Nat} (h : MapWF m c)
    (le : c ≤ c') : MapWF m c' :=
  ⟨h.distinct, h.ascending, fun x inside => Nat.lt_of_lt_of_le (h.below x inside) le⟩

theorem entries_empty : entries ({} : TreeMap κ (List (β × Nat)) cmp) = [] := rfl

theorem MapWF.empty [TransCmp cmp] (c : Nat) : MapWF ({} : TreeMap κ (List (β × Nat)) cmp) c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [entries_empty]
    exact List.Pairwise.nil
  · intro k l found
    rw [TreeMap.getElem?_emptyc] at found
    cases found
  · intro x inside
    rw [entries_empty] at inside
    exact absurd inside List.not_mem_nil

/-- An insert of one entry at the clock keeps the shape; the clock moves past it. -/
theorem MapWF.insert [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulBEqCmp cmp] [LawfulEqCmp cmp]
    {m : TreeMap κ (List (β × Nat)) cmp} {c : Nat} (h : MapWF m c) (k : κ) (v : β) :
    MapWF (m.insert k [(v, c)]) (c + 1) := by
  have p := entries_insert_perm m k [(v, c)]
  simp only [List.map_cons, List.map_nil] at p
  refine ⟨?_, ?_, ?_⟩
  · refine Distinct.perm p.symm (List.pairwise_append.mpr
      ⟨(List.Pairwise.sublist List.filter_sublist h.distinct), List.pairwise_singleton _ _, ?_⟩)
    intro a a_in b b_in
    rw [List.mem_singleton] at b_in
    subst b_in
    exact Nat.ne_of_lt (h.below a (List.mem_filter.mp a_in).1)
  · intro k' l found
    rw [TreeMap.getElem?_insert] at found
    split at found
    · cases found
      exact List.pairwise_singleton _ _
    · exact h.ascending k' l found
  · intro x inside
    rcases List.mem_append.mp (p.mem_iff.mp inside) with old | new
    · exact Nat.lt_succ_of_lt (h.below x (List.mem_filter.mp old).1)
    · rw [List.mem_singleton] at new
      subst new
      exact Nat.lt_succ_self c

theorem MapWF.erase [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulEqCmp cmp]
    {m : TreeMap κ (List (β × Nat)) cmp} {c : Nat} (h : MapWF m c) (k : κ) :
    MapWF (m.erase k) c := by
  have p := entries_erase_perm m k
  refine ⟨Distinct.perm p.symm (List.Pairwise.sublist List.filter_sublist h.distinct), ?_, ?_⟩
  · intro k' l found
    rw [TreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact h.ascending k' l found
  · intro x inside
    exact h.below x (List.mem_filter.mp (p.mem_iff.mp inside)).1

/-- A stamp-keeping map keeps the shape. -/
theorem MapWF.map {γ : Type} [TransCmp cmp] [LawfulEqCmp cmp]
    {m : TreeMap κ (List (β × Nat)) cmp} {c : Nat} (h : MapWF m c) (f : κ → β → γ) :
    MapWF (m.map fun k l => l.map fun e => (f k e.1, e.2)) c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [entries_map]
    exact List.pairwise_map.mpr (h.distinct.imp id)
  · intro k l found
    rw [TreeMap.getElem?_map] at found
    cases inside : m[k]? with
    | none => simp [inside] at found
    | some l' =>
      simp only [inside, Option.map_some, Option.some.injEq] at found
      subst found
      exact List.pairwise_map.mpr ((h.ascending k l' inside).imp id)
  · intro x inside
    rw [entries_map] at inside
    obtain ⟨y, y_in, rfl⟩ := List.mem_map.mp inside
    exact h.below y y_in

end WF

section Group

variable {κ α β : Type} {cmp : κ → κ → Ordering}

/-- Appends each `(key, entry)` to its key's list, in input order. -/
def group (xs : List (κ × α)) : TreeMap κ (List α) cmp :=
  xs.foldl (fun m kv => m.insert kv.1 ((m[kv.1]?.getD []) ++ [kv.2])) {}

/-- `o` with `l` appended (nothing added when `l` is empty). -/
def appendAt : Option (List α) → List α → Option (List α)
  | o, [] => o
  | none, l => some l
  | some a, l => some (a ++ l)

theorem foldl_group [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulEqCmp cmp] (k : κ) :
    ∀ (xs : List (κ × α)) (m : TreeMap κ (List α) cmp),
      (xs.foldl (fun m kv => m.insert kv.1 ((m[kv.1]?.getD []) ++ [kv.2])) m)[k]? =
        appendAt m[k]? ((xs.filter fun kv => kv.1 == k).map Prod.snd)
  | [], m => by simp [appendAt]
  | x :: rest, m => by
    rw [List.foldl_cons, foldl_group k rest, TreeMap.getElem?_insert, List.filter_cons]
    by_cases same : x.1 = k
    · subst same
      simp only [ReflCmp.compare_self, ↓reduceIte, beq_self_eq_true, List.map_cons]
      cases m[x.1]? <;> cases ((rest.filter fun kv => kv.1 == x.1).map Prod.snd) <;>
        simp [appendAt]
    · have ne : ¬ cmp x.1 k = .eq := fun h => same (LawfulEqCmp.compare_eq_iff_eq.mp h)
      have ne' : (x.1 == k) = false := by rw [beq_eq_false_iff_ne]; exact same
      simp only [ne, ↓reduceIte, ne', Bool.false_eq_true]

theorem group_get [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulEqCmp cmp] (xs : List (κ × α))
    (k : κ) :
    (group (cmp := cmp) xs)[k]? = appendAt none ((xs.filter fun kv => kv.1 == k).map Prod.snd) := by
  rw [group, foldl_group k xs {}, TreeMap.getElem?_emptyc]

/-- Key-tagged stamped entries. -/
def tagged (xs : List (κ × (β × Nat))) : List ((κ × β) × Nat) :=
  xs.map fun kv => ((kv.1, kv.2.1), kv.2.2)

theorem mem_group [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulEqCmp cmp]
    {xs : List (κ × (β × Nat))} {x : (κ × β) × Nat} :
    x ∈ entries (group (cmp := cmp) xs) ↔ x ∈ tagged xs := by
  rcases x with ⟨⟨k, v⟩, s⟩
  rw [mem_entries, group_get]
  constructor
  · rintro ⟨l, found, inside⟩
    cases rest : ((xs.filter fun kv => kv.1 == k).map Prod.snd) with
    | nil => simp [rest, appendAt] at found
    | cons e es =>
      rw [rest] at found
      simp only [appendAt, Option.some.injEq] at found
      subst found
      rw [← rest] at inside
      obtain ⟨kv, kv_in, same⟩ := List.mem_map.mp inside
      obtain ⟨kv_in, key⟩ := List.mem_filter.mp kv_in
      simp only [beq_iff_eq] at key
      exact List.mem_map.mpr ⟨kv, kv_in, by rw [key, same]⟩
  · intro inside
    obtain ⟨kv, kv_in, same⟩ := List.mem_map.mp inside
    simp only [Prod.mk.injEq] at same
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
    have mem : (kv.2.1, kv.2.2) ∈ (xs.filter fun e => e.1 == kv.1).map Prod.snd :=
      List.mem_map.mpr ⟨kv, List.mem_filter.mpr ⟨kv_in, beq_self_eq_true _⟩, rfl⟩
    cases rest : ((xs.filter fun e => e.1 == kv.1).map Prod.snd) with
    | nil => rw [rest] at mem; exact absurd mem List.not_mem_nil
    | cons e es => exact ⟨e :: es, by simp [appendAt], rest ▸ mem⟩

/-- The toList pairs with key `k`: none, or the one the map holds. -/
theorem toList_filter_key [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulEqCmp cmp]
    {γ : Type} (m : TreeMap κ γ cmp) (k : κ) :
    m.toList.filter (fun kv => kv.1 == k) = match m[k]? with
      | some v => [(k, v)]
      | none => [] := by
  have pw : (m.toList.filter fun kv => kv.1 == k).Pairwise
      (fun a b => ¬ cmp a.1 b.1 = .eq) := TreeMap.distinct_keys_toList.filter _
  have mem : ∀ kv, kv ∈ m.toList.filter (fun kv => kv.1 == k) ↔ kv.1 = k ∧ m[k]? = some kv.2 := by
    rintro ⟨k', v⟩
    rw [List.mem_filter, TreeMap.mem_toList_iff_getElem?_eq_some, beq_iff_eq]
    constructor
    · rintro ⟨found, rfl⟩
      exact ⟨rfl, found⟩
    · rintro ⟨rfl, found⟩
      exact ⟨found, rfl⟩
  generalize m.toList.filter (fun kv => kv.1 == k) = l at pw mem
  cases found : m[k]? with
  | none =>
    cases l with
    | nil => rfl
    | cons a rest => simp [found] at mem; exact absurd (mem a.1 a.2) (by simp)
  | some v =>
    cases l with
    | nil => exact absurd ((mem (k, v)).mpr ⟨rfl, found⟩) List.not_mem_nil
    | cons a rest =>
      have ha := (mem a).mp (List.mem_cons_self ..)
      cases rest with
      | nil =>
        rw [found] at ha
        obtain ⟨key, value⟩ := ha
        cases value
        rcases a with ⟨a1, a2⟩
        simp only at key
        rw [key]
      | cons b more =>
        have hb := (mem b).mp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have := (List.pairwise_cons.mp pw).1 b (List.mem_cons_self ..)
        rw [ha.1, hb.1, ReflCmp.compare_self (cmp := cmp)] at this
        exact absurd rfl this

/-- A map's entries = those of other keys, then key `k`'s list (up to order). -/
theorem entries_split [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulEqCmp cmp]
    (m : TreeMap κ (List (β × Nat)) cmp) (k : κ) :
    (entries m).Perm ((entries m).filter (fun x => !(x.1.1 == k)) ++
      ((m[k]?).getD []).map fun e => ((k, e.1), e.2)) := by
  have keyed : (entries m).filter (fun x => x.1.1 == k) =
      ((m[k]?).getD []).map fun e => ((k, e.1), e.2) := by
    have h : (entries m).filter (fun x => x.1.1 == k) =
        (m.toList.filter fun kv => kv.1 == k).flatMap
          fun kv => kv.2.map fun e => ((kv.1, e.1), e.2) := by
      unfold entries
      generalize m.toList = kvs
      induction kvs with
      | nil => rfl
      | cons kv rest ih =>
        rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
        by_cases same : (kv.1 == k) = true
        · have all : (kv.2.map fun e => ((kv.1, e.1), e.2)).filter (fun x => x.1.1 == k) =
              kv.2.map fun e => ((kv.1, e.1), e.2) := by
            rw [List.filter_eq_self]
            intro x inside
            obtain ⟨e, _, rfl⟩ := List.mem_map.mp inside
            exact same
          simp [same, all]
        · have none : (kv.2.map fun e => ((kv.1, e.1), e.2)).filter (fun x => x.1.1 == k) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x inside
            obtain ⟨e, _, rfl⟩ := List.mem_map.mp inside
            simpa using same
          simp [same, none]
    rw [h, toList_filter_key]
    cases m[k]? <;> simp
  rw [← keyed]
  exact (List.filter_append_perm (fun x : (κ × β) × Nat => x.1.1 == k) (entries m)).symm.trans
    List.perm_append_comm

theorem perm_group [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulBEqCmp cmp] [LawfulEqCmp cmp] :
    ∀ (xs : List (κ × (β × Nat))) (m : TreeMap κ (List (β × Nat)) cmp),
      (entries (xs.foldl (fun m kv => m.insert kv.1 ((m[kv.1]?.getD []) ++ [kv.2])) m)).Perm
        (entries m ++ tagged xs)
  | [], m => by simp [tagged]
  | x :: rest, m => by
    rw [List.foldl_cons]
    refine (perm_group rest _).trans ?_
    have step := entries_insert_perm m x.1 ((m[x.1]?.getD []) ++ [x.2])
    have split := entries_split m x.1
    rw [List.map_append, List.map_cons, List.map_nil] at step
    have e1 : tagged (x :: rest) = ((x.1, x.2.1), x.2.2) :: tagged rest := rfl
    rw [e1]
    have h1 : (entries (m.insert x.1 ((m[x.1]?.getD []) ++ [x.2])) ++ tagged rest).Perm
        (((entries m).filter (fun y => !(y.1.1 == x.1)) ++
          (m[x.1]?.getD []).map (fun e => ((x.1, e.1), e.2))) ++
          (((x.1, x.2.1), x.2.2) :: tagged rest)) := by
      refine (step.append_right _).trans ?_
      simp only [List.append_assoc, List.singleton_append]
      exact List.Perm.refl _
    exact h1.trans (split.symm.append_right _)

/-- Grouping a stamp-strict list: its entries in stamp order are the input. -/
theorem sortE_group [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulBEqCmp cmp] [LawfulEqCmp cmp]
    {xs : List (κ × (β × Nat))} (s : Strict (tagged xs)) :
    sortE (entries (group (cmp := cmp) xs)) = tagged xs := by
  apply sortE_eq _ s
  have := perm_group (cmp := cmp) xs {}
  rwa [entries_empty, List.nil_append] at this

end Group

section Flat

variable {κ γ δ : Type} {cmp : κ → κ → Ordering}

/-- A map's values expanded in key order. -/
def flatWith (F : κ → γ → List δ) (m : TreeMap κ γ cmp) : List δ :=
  m.toList.flatMap fun kv => F kv.1 kv.2

variable [BEq κ] [LawfulBEq κ] (F : κ → γ → List δ) (key : δ → κ)
  (keyed : ∀ k v y, y ∈ F k v → key y = k)
include keyed

omit [LawfulBEq κ] in
theorem flatWith_filter (m : TreeMap κ γ cmp) (k : κ) (b : Bool) :
    (flatWith F m).filter (fun y => (key y == k) == b) =
      (m.toList.filter fun kv => (kv.1 == k) == b).flatMap fun kv => F kv.1 kv.2 := by
  unfold flatWith
  generalize m.toList = kvs
  induction kvs with
  | nil => rfl
  | cons kv rest ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    have each : (F kv.1 kv.2).filter (fun y => (key y == k) == b) =
        if (kv.1 == k) == b then F kv.1 kv.2 else [] := by
      split
      · rename_i same
        rw [List.filter_eq_self]
        intro y inside
        rw [keyed _ _ y inside]
        exact same
      · rename_i differ
        rw [List.filter_eq_nil_iff]
        intro y inside
        rw [keyed _ _ y inside]
        exact differ
    rw [each]
    split <;> simp

theorem flatWith_insert_perm [TransCmp cmp] [LawfulBEqCmp cmp] (m : TreeMap κ γ cmp) (k : κ)
    (v : γ) : (flatWith F (m.insert k v)).Perm
      ((flatWith F m).filter (fun y => (key y == k) == false) ++ F k v) := by
  have p := (TreeMap.toList_insert_perm (t := m) (k := k) (v := v)).flatMap_right
    (fun kv => F kv.1 kv.2)
  refine p.trans ?_
  rw [List.flatMap_cons, flatWith_filter F key keyed]
  have same : (m.toList.filter fun x => decide ¬(k == x.fst) = true) =
      m.toList.filter fun kv => (kv.1 == k) == false := by
    apply List.filter_congr
    intro kv _
    have sym : (k == kv.1) = (kv.1 == k) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact eq_comm
    cases h : (kv.1 == k) <;> simp [sym, h]
  rw [same]
  exact List.perm_append_comm

theorem flatWith_split [TransCmp cmp] [LawfulEqCmp cmp] (m : TreeMap κ γ cmp) (k : κ) :
    (flatWith F m).Perm ((flatWith F m).filter (fun y => (key y == k) == false) ++
      match m[k]? with
      | some v => F k v
      | none => []) := by
  have keyedPart : (flatWith F m).filter (fun y => (key y == k) == true) =
      match m[k]? with
      | some v => F k v
      | none => [] := by
    rw [flatWith_filter F key keyed m k true]
    have filt : (m.toList.filter fun kv => (kv.1 == k) == true) =
        m.toList.filter fun kv => kv.1 == k := by
      apply List.filter_congr
      intro kv _
      cases (kv.1 == k) <;> rfl
    rw [filt, toList_filter_key]
    cases m[k]? <;> simp
  rw [← keyedPart]
  have total := (List.filter_append_perm (fun y => (key y == k) == true) (flatWith F m)).symm
  refine total.trans ?_
  have flip : (flatWith F m).filter (fun y => !((key y == k) == true)) =
      (flatWith F m).filter (fun y => (key y == k) == false) := by
    apply List.filter_congr
    intro y _
    cases (key y == k) <;> rfl
  rw [flip]
  exact List.perm_append_comm

end Flat

section Positions

variable {α : Type}

theorem zipIdx_strict : ∀ (xs : List α) (k : Nat), Strict (xs.zipIdx k)
  | [], _ => List.Pairwise.nil
  | x :: rest, k => by
    rw [List.zipIdx_cons]
    refine List.pairwise_cons.mpr ⟨fun y inside => ?_, zipIdx_strict rest (k + 1)⟩
    have := (List.mem_zipIdx inside).1
    simp only at this ⊢
    omega

theorem zipIdx_below : ∀ (xs : List α) (k : Nat), ∀ x ∈ xs.zipIdx k, x.2 < k + xs.length
  | [], _, x, inside => absurd inside List.not_mem_nil
  | y :: rest, k, x, inside => by
    rw [List.zipIdx_cons] at inside
    rcases List.mem_cons.mp inside with same | later
    · subst same
      simp
    · have := zipIdx_below rest (k + 1) x later
      simp only [List.length_cons] at this ⊢
      omega

end Positions

section GroupWF

variable {κ β : Type} {cmp : κ → κ → Ordering} [TransCmp cmp] [BEq κ] [LawfulBEq κ]
  [LawfulBEqCmp cmp] [LawfulEqCmp cmp]

/-- A grouped stamp-strict list has the multimap shape, below any bound on its stamps. -/
theorem MapWF.grouped {xs : List (κ × (β × Nat))} (s : Strict (tagged xs)) {c : Nat}
    (below : ∀ x ∈ xs, x.2.2 < c) : MapWF (group (cmp := cmp) xs) c := by
  have p : (entries (group (cmp := cmp) xs)).Perm (tagged xs) := by
    have := perm_group (cmp := cmp) xs {}
    rwa [entries_empty, List.nil_append] at this
  refine ⟨s.distinct.perm p.symm, ?_, ?_⟩
  · intro k l found
    rw [group_get] at found
    have sub : Strict ((xs.filter fun kv => kv.1 == k).map Prod.snd) := by
      have st : (xs.filter fun kv => kv.1 == k).Pairwise (fun a b => a.2.2 < b.2.2) := by
        have : xs.Pairwise (fun a b => a.2.2 < b.2.2) := by
          have s' := s
          unfold Strict tagged at s'
          exact (List.pairwise_map (f := fun kv : κ × (β × Nat) => ((kv.1, kv.2.1), kv.2.2))
            (R := fun a b => a.2 < b.2)).mp s'
        exact this.filter _
      exact List.pairwise_map.mpr st
    cases rest : ((xs.filter fun kv => kv.1 == k).map Prod.snd) with
    | nil => rw [rest] at found; cases found
    | cons e es =>
      rw [rest] at found
      simp only [appendAt, Option.some.injEq] at found
      subst found
      exact rest ▸ sub
  · intro x inside
    obtain ⟨kv, kv_in, rfl⟩ := List.mem_map.mp (p.mem_iff.mp inside)
    exact below kv kv_in

end GroupWF

section GroupFlat

variable {κ α δ : Type} {cmp : κ → κ → Ordering} [TransCmp cmp] [BEq κ] [LawfulBEq κ]
  [LawfulBEqCmp cmp] [LawfulEqCmp cmp]

/-- Grouping then expanding pointwise = the input expanded (up to order). -/
theorem perm_groupWith (g : κ → α → δ) (key : δ → κ) (hk : ∀ k a, key (g k a) = k) :
    ∀ (xs : List (κ × α)) (m : TreeMap κ (List α) cmp),
      (flatWith (fun k vs => vs.map (g k))
        (xs.foldl (fun m kv => m.insert kv.1 ((m[kv.1]?.getD []) ++ [kv.2])) m)).Perm
        (flatWith (fun k vs => vs.map (g k)) m ++ xs.map fun kv => g kv.1 kv.2)
  | [], m => by simp
  | x :: rest, m => by
    have keyed : ∀ k (vs : List α) y, y ∈ vs.map (g k) → key y = k := by
      intro k vs y inside
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp inside
      exact hk k a
    rw [List.foldl_cons]
    refine (perm_groupWith g key hk rest _).trans ?_
    have step := flatWith_insert_perm (fun k (vs : List α) => vs.map (g k)) key keyed m x.1
      ((m[x.1]?.getD []) ++ [x.2])
    have split : (flatWith (fun k (vs : List α) => vs.map (g k)) m).Perm
        ((flatWith (fun k (vs : List α) => vs.map (g k)) m).filter
            (fun y => (key y == x.1) == false) ++ (m[x.1]?.getD []).map (g x.1)) := by
      have := flatWith_split (fun k (vs : List α) => vs.map (g k)) key keyed m x.1
      cases h : m[x.1]? with
      | none => simpa [h] using this
      | some v => simpa [h] using this
    rw [List.map_append, List.map_cons, List.map_nil] at step
    rw [List.map_cons]
    have h1 : (flatWith (fun k (vs : List α) => vs.map (g k))
          (m.insert x.1 ((m[x.1]?.getD []) ++ [x.2])) ++
          rest.map fun kv => g kv.1 kv.2).Perm
        (((flatWith (fun k (vs : List α) => vs.map (g k)) m).filter
            (fun y => (key y == x.1) == false) ++
          (m[x.1]?.getD []).map (g x.1)) ++
          (g x.1 x.2 :: rest.map fun kv => g kv.1 kv.2)) := by
      refine (step.append_right _).trans ?_
      simp only [List.append_assoc, List.singleton_append]
      exact List.Perm.refl _
    exact h1.trans (split.symm.append_right _)

theorem perm_groupWith' (g : κ → α → δ) (key : δ → κ) (hk : ∀ k a, key (g k a) = k)
    (xs : List (κ × α)) :
    (flatWith (fun k vs => vs.map (g k)) (group (cmp := cmp) xs)).Perm
      (xs.map fun kv => g kv.1 kv.2) := by
  have := perm_groupWith (cmp := cmp) g key hk xs {}
  have empty : flatWith (fun k (vs : List α) => vs.map (g k)) ({} : TreeMap κ (List α) cmp) = [] :=
    rfl
  rwa [empty, List.nil_append] at this

end GroupFlat

/-- Per-element permutations lift through `flatMap`. -/
theorem flatMap_perm_each {α δ : Type} {f g : α → List δ} :
    ∀ (l : List α), (∀ a ∈ l, (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => List.Perm.refl _
  | a :: rest, each => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (each a (List.mem_cons_self ..)).append
      (flatMap_perm_each rest fun b b_in => each b (List.mem_cons_of_mem _ b_in))

section Totals

variable {κ γ : Type} {cmp : κ → κ → Ordering}

theorem mapSum_perm {α : Type} (f : α → Nat) {l₁ l₂ : List α} (p : l₁.Perm l₂) :
    (l₁.map f).sum = (l₂.map f).sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem foldl_add_sum {α : Type} (f : α → Nat) :
    ∀ (l : List α) (n : Nat), l.foldl (fun acc x => acc + f x) n = n + (l.map f).sum
  | [], n => by simp
  | x :: rest, n => by
    rw [List.foldl_cons, foldl_add_sum f rest, List.map_cons, List.sum_cons]
    omega

/-- Σ `g` over a map's entries (store walks SW-N24: the reference its size caches equal). -/
def keyedTotal (g : κ → γ → Nat) (m : TreeMap κ γ cmp) : Nat :=
  m.foldl (fun n k v => n + g k v) 0

theorem keyedTotal_toList (g : κ → γ → Nat) (m : TreeMap κ γ cmp) :
    keyedTotal g m = (m.toList.map fun kv => g kv.1 kv.2).sum := by
  unfold keyedTotal
  rw [TreeMap.foldl_eq_foldl_toList]
  exact (foldl_add_sum (fun kv => g kv.1 kv.2) m.toList 0).trans (Nat.zero_add _)

private theorem flatWith_pairs (m : TreeMap κ γ cmp) :
    flatWith (fun k v => [(k, v)]) m = m.toList := by
  unfold flatWith
  generalize m.toList = kvs
  induction kvs with
  | nil => rfl
  | cons kv rest ih => simp [ih]

private theorem pairs_keyed : ∀ (k : κ) (v : γ) (y : κ × γ), y ∈ [(k, v)] → y.1 = k := by
  intro k v y inside
  rw [List.mem_singleton] at inside
  subst inside
  rfl

/-- The total = the other keys' part + `k`'s own term (0 when absent). -/
theorem keyedTotal_split [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulEqCmp cmp]
    (g : κ → γ → Nat) (m : TreeMap κ γ cmp) (k : κ) :
    keyedTotal g m = ((m.toList.filter fun kv => (kv.1 == k) == false).map
      fun kv => g kv.1 kv.2).sum + (m[k]?.map (g k)).getD 0 := by
  have p := flatWith_split (fun k v => [(k, v)]) Prod.fst pairs_keyed m k
  rw [flatWith_pairs] at p
  rw [keyedTotal_toList, mapSum_perm _ p, List.map_append, List.sum_append]
  cases m[k]? <;> simp

/-- After `insert k v`: the other keys' part + `g k v`. -/
theorem keyedTotal_insert [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulBEqCmp cmp]
    (g : κ → γ → Nat) (m : TreeMap κ γ cmp) (k : κ) (v : γ) :
    keyedTotal g (m.insert k v) = ((m.toList.filter fun kv => (kv.1 == k) == false).map
      fun kv => g kv.1 kv.2).sum + g k v := by
  have p := flatWith_insert_perm (fun k v => [(k, v)]) Prod.fst pairs_keyed m k v
  rw [flatWith_pairs, flatWith_pairs] at p
  rw [keyedTotal_toList, mapSum_perm _ p, List.map_append, List.sum_append]
  simp

/-- A write at `k`: the new total = the old total - `k`'s old term + its new term. -/
theorem keyedTotal_put [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulBEqCmp cmp] [LawfulEqCmp cmp]
    (g : κ → γ → Nat) (m : TreeMap κ γ cmp) (k : κ) (v : γ) :
    keyedTotal g (m.insert k v) = keyedTotal g m - (m[k]?.map (g k)).getD 0 + g k v := by
  rw [keyedTotal_split g m k, keyedTotal_insert g m k v]
  omega

/-- A map that keeps each term keeps the total. -/
theorem keyedTotal_map {δ : Type} [TransCmp cmp] (g : κ → δ → Nat) (h : κ → γ → Nat)
    (f : κ → γ → δ) (m : TreeMap κ γ cmp) (same : ∀ k v, g k (f k v) = h k v) :
    keyedTotal g (m.map f) = keyedTotal h m := by
  rw [keyedTotal_toList, keyedTotal_toList, TreeMap.toList_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro kv _
  exact same kv.1 kv.2

end Totals

end Fvapi.Store.ModelTables
