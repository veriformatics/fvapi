import Fvapi.Store.ModelTablesList

namespace Fvapi.Store.ModelTables

open Std

section Sorting

variable {α : Type}

theorem stampLe_trans (a b c : α × Nat) (ab : stampLe a b = true) (bc : stampLe b c = true) :
    stampLe a c = true := by
  simp only [stampLe, decide_eq_true_eq] at *
  omega

theorem stampLe_total (a b : α × Nat) : (stampLe a b || stampLe b a) = true := by
  simp only [stampLe, Bool.or_eq_true, decide_eq_true_eq]
  omega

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

section Group

variable {κ α β : Type} {cmp : κ → κ → Ordering}

/-- Grouping a stamp-strict list: its entries in stamp order are the input. -/
theorem sortE_group [TransCmp cmp] [BEq κ] [LawfulBEq κ] [LawfulBEqCmp cmp] [LawfulEqCmp cmp]
    {xs : List (κ × (β × Nat))} (s : Strict (tagged xs)) :
    sortE (entries (group (cmp := cmp) xs)) = tagged xs := by
  apply sortE_eq _ s
  have := perm_group (cmp := cmp) xs {}
  rwa [entries_empty, List.nil_append] at this

end Group

end Fvapi.Store.ModelTables
