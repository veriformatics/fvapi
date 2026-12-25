import FvapiProof.Store.K2Tree

/-! Store walks SW-K2 (partition half): one kind's sidecar flattens to its projection; an edit on
the parts = the same edit on the flattened list, and the parts keep E-A56 P23's shape. This file:
the list-level edit and its locality (an edit touches only the items around its key). -/
namespace FvapiProof.Store.K2Parts

open Fvapi.Store Std FvapiProof.Store.K2Tree

/-- The edit on a plain ascending item list (unchanged when `editItems` reports no change). -/
def editList (edit : IndexEdit) (items : List IndexItem) : List IndexItem :=
  (editItems edit items).getD items

/-- Items strictly below `key`. -/
def Below (key : List KeyAtom) (items : List IndexItem) : Prop :=
  ∀ x ∈ items, keyCompare (indexKey x) key = .lt

/-- Items strictly above `key`. -/
def Above (key : List KeyAtom) (items : List IndexItem) : Prop :=
  ∀ x ∈ items, keyCompare (indexKey x) key = .gt

/-- An edit passes over the items below its key. -/
theorem editItems_below (edit : IndexEdit) : ∀ (lower items : List IndexItem),
    Below edit.key lower →
    editItems edit (lower ++ items) = (editItems edit items).map (lower ++ ·)
  | [], items, _ => by simp
  | x :: rest, items, below => by
    have less := below x (List.mem_cons_self ..)
    have tail := editItems_below edit rest items fun y member =>
      below y (List.mem_cons_of_mem _ member)
    simp only [List.cons_append, editItems, less, tail, Option.map_map]
    rfl

/-- The items above an edit's key stay behind whatever the edit does below them. -/
theorem editItems_above (edit : IndexEdit) : ∀ (items upper : List IndexItem),
    Above edit.key upper →
    editItems edit (items ++ upper) = (editItems edit items).map (· ++ upper)
  | [], [], _ => by cases edit <;> simp [editItems]
  | [], y :: rest, above => by
    have more := above y (List.mem_cons_self ..)
    cases edit <;> simp [editItems, more]
  | x :: rest, upper, above => by
    have tail := editItems_above edit rest upper above
    simp only [List.cons_append, editItems]
    split
    · rw [tail, Option.map_map, Option.map_map]
      rfl
    · cases edit <;> simp
      all_goals split <;> simp
    · cases edit <;> simp

theorem editList_window (edit : IndexEdit) (lower items upper : List IndexItem)
    (below : Below edit.key lower) (above : Above edit.key upper) :
    editList edit (lower ++ items ++ upper) = lower ++ editList edit items ++ upper := by
  unfold editList
  rw [List.append_assoc, editItems_below edit lower (items ++ upper) below,
    editItems_above edit items upper above]
  cases editItems edit items <;> simp

/-! The parts map as a sorted entry list: `erase` drops the key's entry, `insert` places the new
entry by key. -/

section Entries
variable {β : Type}

abbrev Entries (β : Type) := List (List KeyAtom × β)

def Ascending (entries : Entries β) : Prop :=
  entries.Pairwise fun a b => keyCompare a.1 b.1 = .lt

/-- Sorted insert by key (callers first drop the key). -/
def insertEntry (e : List KeyAtom × β) : Entries β → Entries β
  | [] => [e]
  | x :: xs => if keyCompare x.1 e.1 = .lt then x :: insertEntry e xs else e :: x :: xs

theorem mem_insertEntry (e : List KeyAtom × β) : ∀ (entries : Entries β) (x : List KeyAtom × β),
    x ∈ insertEntry e entries ↔ x = e ∨ x ∈ entries
  | [], x => by simp [insertEntry]
  | y :: ys, x => by
    unfold insertEntry
    split
    · simp only [List.mem_cons, mem_insertEntry e ys x]
      constructor
      · rintro (rfl | rfl | inside) <;> simp_all
      · rintro (rfl | rfl | inside) <;> simp_all
    · simp only [List.mem_cons]

theorem insertEntry_ascending (e : List KeyAtom × β) : ∀ (entries : Entries β),
    Ascending entries → (∀ x ∈ entries, keyCompare x.1 e.1 ≠ .eq) →
    Ascending (insertEntry e entries)
  | [], _, _ => by simp [Ascending, insertEntry]
  | y :: ys, sorted, distinct => by
    have tail := List.pairwise_cons.mp sorted
    unfold insertEntry
    split
    · rename_i below
      refine List.pairwise_cons.mpr ⟨fun z member => ?_, insertEntry_ascending e ys tail.2
        fun x inside => distinct x (List.mem_cons_of_mem _ inside)⟩
      rcases (mem_insertEntry e ys z).mp member with rfl | inside
      · exact below
      · exact tail.1 z inside
    · rename_i notBelow
      have above : keyCompare e.1 y.1 = .lt := by
        have ne := distinct y (List.mem_cons_self ..)
        have greater : keyCompare y.1 e.1 = .gt := by
          cases h : keyCompare y.1 e.1 <;> simp_all
        rw [OrientedCmp.eq_swap (cmp := keyCompare), greater]
        rfl
      refine List.pairwise_cons.mpr ⟨fun z member => ?_, sorted⟩
      rcases List.mem_cons.mp member with rfl | inside
      · exact above
      · exact TransCmp.lt_trans above (tail.1 z inside)

theorem toList_eq_of_lookup (t : TreeMap (List KeyAtom) β keyCompare) (entries : Entries β)
    (sorted : Ascending entries) (lookup : ∀ k v, (k, v) ∈ entries ↔ t[k]? = some v) :
    t.toList = entries :=
  entries_unique (toList_sorted t) sorted fun ⟨k, v⟩ => by rw [mem_toList, lookup]

/-- `insert` = the sorted entries without the key, the new entry at its place. -/
theorem toList_insert (t : TreeMap (List KeyAtom) β keyCompare) (k : List KeyAtom) (v : β) :
    (t.insert k v).toList =
      insertEntry (k, v) (t.toList.filter fun e => keyCompare k e.1 != .eq) := by
  apply toList_eq_of_lookup
  · apply insertEntry_ascending
    · exact (toList_sorted t).filter _
    · intro x member same
      have kept := (List.mem_filter.mp member).2
      simp only [bne_iff_ne, ne_eq] at kept
      apply kept
      rw [OrientedCmp.eq_swap (cmp := keyCompare)]
      change keyCompare x.1 k = .eq at same
      rw [same]
      rfl
  · intro a w
    rw [mem_insertEntry, TreeMap.getElem?_insert, List.mem_filter, mem_toList]
    by_cases same : keyCompare k a = .eq
    · have equal : k = a := LawfulEqCmp.eq_of_compare same
      subst equal
      simp only [same, ↓reduceIte]
      constructor
      · rintro (named | ⟨_, bad⟩)
        · simp only [Prod.mk.injEq, true_and] at named
          rw [named]
        · simp at bad
      · intro found
        simp only [Option.some.injEq] at found
        exact Or.inl (by rw [found])
    · simp only [same, reduceIte, Prod.mk.injEq, bne_iff_ne, ne_eq, not_false_eq_true, and_true]
      constructor
      · rintro (⟨rfl, -⟩ | inside)
        · exact absurd (ReflCmp.compare_self (cmp := keyCompare)) same
        · exact inside
      · intro inside
        exact Or.inr inside

end Entries

section Window
variable {β : Type}

theorem key_ne_of_lt {a b : List KeyAtom} (less : keyCompare a b = .lt) :
    keyCompare b a != .eq := by
  have swapped : keyCompare b a = .gt := by
    rw [OrientedCmp.eq_swap (cmp := keyCompare), less]
    rfl
  simp [swapped]

/-- Dropping one entry of an ascending list by its key removes exactly that entry. -/
theorem filter_window {pre suf : Entries β} {b : List KeyAtom} {p : β}
    (sorted : Ascending (pre ++ (b, p) :: suf)) :
    (pre ++ (b, p) :: suf).filter (fun e => keyCompare b e.1 != .eq) = pre ++ suf := by
  have split := List.pairwise_append.mp sorted
  have below : ∀ x ∈ pre, keyCompare x.1 b = .lt := fun x member =>
    split.2.2 x member (b, p) (List.mem_cons_self ..)
  have above : ∀ x ∈ suf, keyCompare b x.1 = .lt := fun x member =>
    (List.pairwise_cons.mp split.2.1).1 x member
  rw [List.filter_append, List.filter_cons, ReflCmp.compare_self (cmp := keyCompare)]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  · rw [List.filter_eq_self]
    intro x member
    exact key_ne_of_lt (below x member)
  · rw [List.filter_eq_self]
    intro x member
    have far := above x member
    have swapped : keyCompare b x.1 != .eq := by simp [far]
    exact swapped

/-- A key strictly between the halves lands between them. -/
theorem insertEntry_between {k : List KeyAtom} {v : β} : ∀ (pre suf : Entries β),
    (∀ x ∈ pre, keyCompare x.1 k = .lt) → (∀ x ∈ suf, keyCompare k x.1 = .lt) →
    insertEntry (k, v) (pre ++ suf) = pre ++ (k, v) :: suf
  | [], [], _, _ => rfl
  | [], y :: ys, _, above => by
    have first := above y (List.mem_cons_self ..)
    have notBelow : ¬ keyCompare y.1 k = .lt := keyLt_asymm first
    simp [insertEntry, notBelow]
  | x :: xs, suf, below, above => by
    have first := below x (List.mem_cons_self ..)
    simp only [List.cons_append, insertEntry, first, ↓reduceIte, List.cons.injEq, true_and]
    exact insertEntry_between xs suf (fun y member => below y (List.mem_cons_of_mem _ member))
      above

/-- The last entry satisfying a test splits the list there; nothing after it passes. -/
theorem findRev?_split {α : Type} {q : α → Bool} {xs : List α} {x : α}
    (found : xs.findRev? q = some x) :
    ∃ pre suf, xs = pre ++ x :: suf ∧ q x ∧ ∀ y ∈ suf, q y = false := by
  rw [List.findRev?_eq_find?_reverse, List.find?_eq_some_iff_append] at found
  obtain ⟨holds, front, back, reversed, before⟩ := found
  refine ⟨back.reverse, front.reverse, ?_, holds, fun y member => ?_⟩
  · have := congrArg List.reverse reversed
    simpa using this
  · have := before y (List.mem_reverse.mp member)
    simpa using this

end Window

theorem indexKey_ne_nil (x : IndexItem) : indexKey x ≠ [] := by
  cases x <;> simp [indexKey, entryKey]

/-! The parts' shape (E-A56 P23 + canonical bounds + an ascending projection). -/

section Shape

/-- Items ascending by key. -/
def ItemsAscending (items : List IndexItem) : Prop :=
  items.Pairwise fun a b => keyCompare (indexKey a) (indexKey b) = .lt

/-- Canonical bounds: the first part's bound is `[]`, every later bound = its first item's key. -/
def CanonicalBounds : Entries IndexPart → Prop
  | [] => True
  | (bound, _) :: rest => bound = [] ∧ ∀ e ∈ rest, ∃ x xs, e.2.items = x :: xs ∧ e.1 = indexKey x

/-- One kind's sidecar shape: parts of 1–1,024 items, at most one under 512 and recorded in
`short`, canonical bounds, the flattened items ascending (nonempty keys throughout). -/
structure Shape (chunks : IndexChunks) : Prop where
  sizes : ∀ e ∈ chunks.parts.toList, e.2.items ≠ [] ∧ e.2.items.length ≤ 1024
  occupancy : (chunks.parts.toList.filter fun e => e.2.items.length < 512).length ≤ 1
  short : chunks.short = (chunks.parts.toList.find? fun e => e.2.items.length < 512).map Prod.fst
  bounds : CanonicalBounds chunks.parts.toList
  ascending : ItemsAscending chunks.flatten
  keys : ∀ x ∈ chunks.flatten, indexKey x ≠ []

/-- The `Layout` half of `Shape` an edit's projection proof needs (sizes, bounds, ascending):
`short` + occupancy are P23's output facts, not inputs of `apply_flatten`. -/
structure Layout (chunks : IndexChunks) : Prop where
  sizes : ∀ e ∈ chunks.parts.toList, e.2.items ≠ [] ∧ e.2.items.length ≤ 1024
  bounds : CanonicalBounds chunks.parts.toList
  ascending : ItemsAscending chunks.flatten

theorem layout_of_shape {c : IndexChunks} (shape : Shape c) : Layout c :=
  ⟨shape.sizes, shape.bounds, shape.ascending⟩

end Shape

section Locate

/-- The part an edit lands in: the last entry whose bound is at or below the key; every later
entry's bound is above it. -/
theorem locate {c : IndexChunks} {k b : List KeyAtom} {p : IndexPart}
    (found : c.parts.getEntryLE? k = some (b, p)) :
    ∃ pre suf, c.parts.toList = pre ++ (b, p) :: suf ∧ keyCompare b k ≠ .gt ∧
      ∀ e ∈ suf, keyCompare e.1 k = .gt := by
  rw [getEntryLE?_eq_findRev] at found
  obtain ⟨pre, suf, split, holds, after⟩ := findRev?_split found
  refine ⟨pre, suf, split, ?_, fun e member => ?_⟩
  · intro greater
    simp only [greater, Ordering.isLE] at holds
    exact Bool.false_ne_true holds
  · have notLE := after e member
    cases h : keyCompare e.1 k <;> simp_all [Ordering.isLE]

theorem flatten_split {c : IndexChunks} {pre suf : Entries IndexPart} {b : List KeyAtom}
    {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf) :
    c.flatten =
      pre.flatMap (fun e => e.2.items) ++ p.items ++ suf.flatMap (fun e => e.2.items) := by
  simp only [IndexChunks.flatten, split, List.flatMap_append, List.flatMap_cons, List.append_assoc]

end Locate

section Sides

theorem gt_of_lt_of_gt {a b k : List KeyAtom} (less : keyCompare a b = .lt)
    (above : keyCompare a k = .gt) : keyCompare b k = .gt := by
  have kLtA : keyCompare k a = .lt := by
    rw [OrientedCmp.eq_swap (cmp := keyCompare), above]; rfl
  have kLtB := TransCmp.lt_trans kLtA less
  rw [OrientedCmp.eq_swap (cmp := keyCompare), kLtB]; rfl

theorem lt_of_lt_of_notGt {a b k : List KeyAtom} (less : keyCompare a b = .lt)
    (notAbove : keyCompare b k ≠ .gt) : keyCompare a k = .lt := by
  have le : (keyCompare b k).isLE := by
    cases h : keyCompare b k <;> simp_all [Ordering.isLE]
  exact TransCmp.lt_of_lt_of_isLE less le

/-- Every entry after the head of a canonically bounded list starts with its bound. -/
theorem canonical_tail {entries : Entries IndexPart} (bounds : CanonicalBounds entries)
    {front rest : Entries IndexPart} {head : List KeyAtom × IndexPart}
    (split : entries = front ++ head :: rest) (later : front ≠ [] ∨ True) :
    ∀ e ∈ rest, ∃ x xs, e.2.items = x :: xs ∧ e.1 = indexKey x := by
  intro e member
  cases entries with
  | nil => simp at split
  | cons first others =>
    obtain ⟨-, tail⟩ := bounds
    apply tail
    cases front with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at split
      rw [split.2]
      exact member
    | cons f fs =>
      simp only [List.cons_append, List.cons.injEq] at split
      rw [split.2]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ member)

end Sides

section Edges

theorem ascending_head {front back ys : List IndexItem} {y : IndexItem}
    (asc : ItemsAscending (front ++ (y :: ys) ++ back)) :
    ∀ x ∈ ys, keyCompare (indexKey y) (indexKey x) = .lt := by
  intro x member
  have whole := List.pairwise_append.mp asc
  have middle := (List.pairwise_append.mp whole.1).2.1
  exact (List.pairwise_cons.mp middle).1 x member

theorem ascending_cross {front back : List IndexItem}
    (asc : ItemsAscending (front ++ back)) :
    ∀ a ∈ front, ∀ b ∈ back, keyCompare (indexKey a) (indexKey b) = .lt :=
  (List.pairwise_append.mp asc).2.2

/-- The items of every part after the edited one lie above the edit's key. -/
theorem suf_above {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b k : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf)
    (later : ∀ e ∈ suf, keyCompare e.1 k = .gt) :
    Above k (suf.flatMap fun e => e.2.items) := by
  intro x member
  obtain ⟨e, eIn, xIn⟩ := List.mem_flatMap.mp member
  obtain ⟨y, ys, itemsIs, boundIs⟩ := canonical_tail shape.bounds split (Or.inr trivial) e eIn
  have yAbove : keyCompare (indexKey y) k = .gt := boundIs ▸ later e eIn
  rw [itemsIs] at xIn
  rcases List.mem_cons.mp xIn with rfl | inside
  · exact yAbove
  · obtain ⟨front, back, sufIs⟩ := List.mem_iff_append.mp eIn
    have asc := shape.ascending
    rw [flatten_split split, sufIs, List.flatMap_append, List.flatMap_cons, itemsIs] at asc
    have regrouped : ItemsAscending ((pre.flatMap (fun e => e.2.items) ++ p.items ++
        front.flatMap (fun e => e.2.items)) ++ (y :: ys) ++ back.flatMap (fun e => e.2.items)) := by
      simpa only [List.append_assoc] using asc
    exact gt_of_lt_of_gt (ascending_head regrouped x inside) yAbove

/-- The items of every part before the edited one lie below the edit's key. -/
theorem pre_below {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b k : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf)
    (atOrBelow : keyCompare b k ≠ .gt) :
    Below k (pre.flatMap fun e => e.2.items) := by
  intro x member
  cases pre with
  | nil => simp at member
  | cons first rest =>
    -- (b, p) is not the head: its items start with its bound
    have tail := canonical_tail shape.bounds (front := []) (head := first)
      (rest := rest ++ (b, p) :: suf) (by simpa using split) (Or.inr trivial)
    obtain ⟨y, ys, itemsIs, boundIs⟩ := tail (b, p) (by simp)
    have asc := shape.ascending
    rw [flatten_split split, itemsIs] at asc
    have cross := ascending_cross (front := (first :: rest).flatMap fun e => e.2.items)
      (back := (y :: ys) ++ suf.flatMap fun e => e.2.items) (by simpa only [List.append_assoc]
        using asc)
    have xLtY := cross x member y (by simp)
    exact lt_of_lt_of_notGt xLtY (by simpa only [← boundIs] using atOrBelow)

end Edges

section Erased
variable {β : Type}

theorem erased_toList {t : TreeMap (List KeyAtom) β keyCompare} {pre suf : Entries β}
    {b : List KeyAtom} {p : β} (split : t.toList = pre ++ (b, p) :: suf) :
    (t.erase b).toList = pre ++ suf := by
  have sorted : Ascending (pre ++ (b, p) :: suf) := split ▸ toList_sorted t
  rw [toList_erase, split, filter_window sorted]

/-- After dropping the edited part, the next part above its bound = the first later entry. -/
theorem erased_next {t : TreeMap (List KeyAtom) β keyCompare} {pre suf : Entries β}
    {b : List KeyAtom} {p : β} (split : t.toList = pre ++ (b, p) :: suf) :
    (t.erase b).getEntryGT? b = suf.head? := by
  have sorted : Ascending (pre ++ (b, p) :: suf) := split ▸ toList_sorted t
  have parts := List.pairwise_append.mp sorted
  rw [getEntryGT?_eq_find, erased_toList split, List.find?_append]
  have none : pre.find? (fun e => (keyCompare e.1 b).isGT) = none := by
    rw [List.find?_eq_none]
    intro x member
    have less := parts.2.2 x member (b, p) (List.mem_cons_self ..)
    simp [less]
  rw [none, Option.none_or]
  cases suf with
  | nil => rfl
  | cons y ys =>
    have above := (List.pairwise_cons.mp parts.2.1).1 y (List.mem_cons_self ..)
    have greater : keyCompare y.1 b = .gt := by
      rw [OrientedCmp.eq_swap (cmp := keyCompare), above]; rfl
    simp [greater]

/-- After dropping the edited part, the previous part below its bound = the last earlier entry. -/
theorem erased_previous {t : TreeMap (List KeyAtom) β keyCompare} {pre suf : Entries β}
    {b : List KeyAtom} {p : β} (split : t.toList = pre ++ (b, p) :: suf) :
    (t.erase b).getEntryLT? b = pre.getLast? := by
  have sorted : Ascending (pre ++ (b, p) :: suf) := split ▸ toList_sorted t
  have parts := List.pairwise_append.mp sorted
  rw [getEntryLT?_eq_findRev, erased_toList split, List.findRev?_eq_find?_reverse,
    List.reverse_append, List.find?_append]
  have none : suf.reverse.find? (fun e => (keyCompare e.1 b).isLT) = none := by
    rw [List.find?_eq_none]
    intro x member
    have above := (List.pairwise_cons.mp parts.2.1).1 x (List.mem_reverse.mp member)
    have greater : keyCompare x.1 b = .gt := by
      rw [OrientedCmp.eq_swap (cmp := keyCompare), above]; rfl
    simp [greater]
  rw [none, Option.none_or]
  cases lastIs : pre.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at lastIs
    subst lastIs
    rfl
  | some y =>
    obtain ⟨front, rfl⟩ : ∃ front, pre = front ++ [y] := List.getLast?_eq_some_iff.mp lastIs
    have below := parts.2.2 y (by simp) (b, p) (List.mem_cons_self ..)
    simp [List.reverse_append, below]

end Erased

section Between
variable {β : Type}

/-- Inserting a key strictly between two halves of the entries lands it between them. -/
theorem insert_between {t : TreeMap (List KeyAtom) β keyCompare} {pre suf : Entries β}
    (listIs : t.toList = pre ++ suf) {k : List KeyAtom} {v : β}
    (below : ∀ x ∈ pre, keyCompare x.1 k = .lt) (above : ∀ x ∈ suf, keyCompare k x.1 = .lt) :
    (t.insert k v).toList = pre ++ (k, v) :: suf := by
  rw [toList_insert, listIs]
  have kept : (pre ++ suf).filter (fun e => keyCompare k e.1 != .eq) = pre ++ suf := by
    rw [List.filter_eq_self]
    intro x member
    rcases List.mem_append.mp member with inside | inside
    · exact key_ne_of_lt (below x inside)
    · have less := above x inside
      simp [less]
  rw [kept, insertEntry_between pre suf below above]

end Between

/-- An edit's result holds old items and, at most, the edit's own item (at its key). -/
theorem mem_editItems (edit : IndexEdit) : ∀ (items result : List IndexItem),
    editItems edit items = some result → ∀ x ∈ result, x ∈ items ∨ indexKey x = edit.key
  | [], result, edited, x, member => by
    cases edit with
    | insert item | set item =>
      simp only [editItems, Option.some.injEq] at edited
      subst edited
      simp only [List.mem_singleton] at member
      subst member
      exact Or.inr rfl
    | erase key => simp [editItems] at edited
  | y :: ys, result, edited, x, member => by
    simp only [editItems] at edited
    split at edited
    · obtain ⟨rest, restEdited, rfl⟩ := Option.map_eq_some_iff.mp edited
      rcases List.mem_cons.mp member with rfl | inside
      · exact Or.inl (List.mem_cons_self ..)
      · rcases mem_editItems edit ys rest restEdited x inside with old | new
        · exact Or.inl (List.mem_cons_of_mem _ old)
        · exact Or.inr new
    · cases edit with
      | insert item => simp at edited
      | set item =>
        simp only at edited
        split at edited
        · simp at edited
        · simp only [Option.some.injEq] at edited
          subst edited
          rcases List.mem_cons.mp member with rfl | inside
          · exact Or.inr rfl
          · exact Or.inl (List.mem_cons_of_mem _ inside)
      | erase key =>
        simp only [Option.some.injEq] at edited
        subst edited
        exact Or.inl (List.mem_cons_of_mem _ member)
    · cases edit with
      | insert item | set item =>
        simp only [Option.some.injEq] at edited
        subst edited
        rcases List.mem_cons.mp member with rfl | inside
        · exact Or.inr rfl
        · exact Or.inl inside
      | erase key => simp at edited

/-- After an edit landing in part `(b, p)`: every resulting item lies below every later bound,
and (unless the part is the first) at or above `b`. -/
theorem edited_keys {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b k : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf)
    (atOrBelow : keyCompare b k ≠ .gt) (later : ∀ e ∈ suf, keyCompare e.1 k = .gt)
    {edit : IndexEdit} (keyIs : edit.key = k) {items : List IndexItem}
    (edited : editItems edit p.items = some items) :
    (∀ x ∈ items, ∀ e ∈ suf, keyCompare (indexKey x) e.1 = .lt) ∧
    (pre ≠ [] → ∀ x ∈ items, keyCompare b (indexKey x) ≠ .gt) := by
  have asc := shape.ascending
  rw [flatten_split split] at asc
  have partBelowSuf : ∀ x ∈ p.items, ∀ e ∈ suf, keyCompare (indexKey x) e.1 = .lt := by
    intro x member e eIn
    obtain ⟨y, ys, itemsIs, boundIs⟩ := canonical_tail shape.bounds split (Or.inr trivial) e eIn
    have cross := ascending_cross (front := pre.flatMap (fun e => e.2.items) ++ p.items)
      (back := suf.flatMap fun e => e.2.items) asc
    rw [boundIs]
    exact cross x (List.mem_append_right _ member) y
      (List.mem_flatMap.mpr ⟨e, eIn, by rw [itemsIs]; exact List.mem_cons_self ..⟩)
  refine ⟨fun x member e eIn => ?_, fun nonempty x member => ?_⟩
  · rcases mem_editItems edit p.items items edited x member with old | new
    · exact partBelowSuf x old e eIn
    · rw [new, keyIs, OrientedCmp.eq_swap (cmp := keyCompare), later e eIn]
      rfl
  · obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    obtain ⟨y, ys, itemsIs, boundIs⟩ := canonical_tail shape.bounds (front := [])
      (head := first) (rest := rest ++ (b, p) :: suf) (by simpa using split) (Or.inr trivial)
      (b, p) (by simp)
    have bIs : b = indexKey y := boundIs
    rcases mem_editItems edit p.items items edited x member with old | new
    · rw [itemsIs] at old
      rcases List.mem_cons.mp old with rfl | inside
      · rw [bIs, ReflCmp.compare_self (cmp := keyCompare)]
        decide
      · have own := (List.pairwise_append.mp (List.pairwise_append.mp asc).1).2.1
        rw [itemsIs] at own
        have less := (List.pairwise_cons.mp own).1 x inside
        rw [bIs, less]
        decide
    · rw [new, keyIs]
      exact atOrBelow

theorem nil_lt_cons (a : KeyAtom) (as : List KeyAtom) : keyCompare [] (a :: as) = .lt := rfl

theorem not_lt_nil (k : List KeyAtom) : ¬ keyCompare k [] = .lt := by
  cases k <;> simp [keyCompare, List.compareLex]

/-- The edited part's head entry is the map's head exactly when its bound is `[]`. -/
theorem bound_nil_iff {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf) :
    b = [] ↔ pre = [] := by
  have sorted : Ascending (pre ++ (b, p) :: suf) := split ▸ toList_sorted c.parts
  constructor
  · intro nilB
    cases pre with
    | nil => rfl
    | cons first rest =>
      exfalso
      have less := (List.pairwise_append.mp sorted).2.2 first (List.mem_cons_self ..) (b, p)
        (List.mem_cons_self ..)
      rw [nilB] at less
      exact not_lt_nil _ less
  · intro nilPre
    subst nilPre
    have bounds := shape.bounds
    rw [split] at bounds
    exact bounds.1

/-- The edited part's canonical bound sits strictly between the parts before and after it. -/
theorem own_between {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b k : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf)
    (atOrBelow : keyCompare b k ≠ .gt) (later : ∀ e ∈ suf, keyCompare e.1 k = .gt)
    {edit : IndexEdit} (keyIs : edit.key = k) {items : List IndexItem}
    (edited : editItems edit p.items = some items) (nonempty : items ≠ []) :
    (∀ x ∈ pre, keyCompare x.1 (partBound b.isEmpty items) = .lt) ∧
      (∀ x ∈ suf, keyCompare (partBound b.isEmpty items) x.1 = .lt) := by
  have sorted : Ascending (pre ++ (b, p) :: suf) := split ▸ toList_sorted c.parts
  have keys := edited_keys shape split atOrBelow later keyIs edited
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  by_cases nilB : b = []
  · have nilPre := (bound_nil_iff shape split).mp nilB
    subst nilB; subst nilPre
    refine ⟨by simp, fun x member => ?_⟩
    obtain ⟨z, zs, itemsIs, boundIs⟩ := canonical_tail shape.bounds split (Or.inr trivial) x member
    have zKey := indexKey_ne_nil z
    simp only [List.isEmpty_nil, partBound, ↓reduceIte]
    rw [boundIs]
    obtain ⟨a, as, aIs⟩ := List.exists_cons_of_ne_nil zKey
    rw [aIs]
    rfl
  · have prePresent : pre ≠ [] := fun empty => nilB ((bound_nil_iff shape split).mpr empty)
    have ownIs : partBound b.isEmpty (y :: ys) = indexKey y := by
      simp [partBound, List.isEmpty_iff, nilB]
    rw [ownIs]
    refine ⟨fun x member => ?_, fun x member => keys.1 y (List.mem_cons_self ..) x member⟩
    have below := (List.pairwise_append.mp sorted).2.2 x member (b, p) (List.mem_cons_self ..)
    exact lt_of_lt_of_notGt below (keys.2 prePresent y (List.mem_cons_self ..))

/-- An edit keeps an ascending item list ascending. -/
theorem editItems_ascending (edit : IndexEdit) (keyOk : ∀ item, (edit = .insert item ∨
      edit = .set item) → indexKey item = edit.key) :
    ∀ (items result : List IndexItem), ItemsAscending items →
      editItems edit items = some result → ItemsAscending result
  | [], result, _, edited => by
    cases edit with
    | insert item | set item =>
      simp only [editItems, Option.some.injEq] at edited
      subst edited
      exact List.pairwise_singleton _ _
    | erase key => simp [editItems] at edited
  | y :: ys, result, asc, edited => by
    have tail := List.pairwise_cons.mp asc
    simp only [editItems] at edited
    split at edited
    · rename_i less
      obtain ⟨rest, restEdited, rfl⟩ := Option.map_eq_some_iff.mp edited
      refine List.pairwise_cons.mpr ⟨fun x member => ?_,
        editItems_ascending edit keyOk ys rest tail.2 restEdited⟩
      rcases mem_editItems edit ys rest restEdited x member with old | new
      · exact tail.1 x old
      · rw [new]
        exact less
    · rename_i same
      cases edit with
      | insert item => simp at edited
      | set item =>
        simp only at edited
        split at edited
        · simp at edited
        · simp only [Option.some.injEq] at edited
          subst edited
          have itemKey : indexKey item = indexKey y := by
            have k := keyOk item (Or.inr rfl)
            have e := LawfulEqCmp.eq_of_compare same
            rw [k]
            exact e.symm
          refine List.pairwise_cons.mpr ⟨fun x member => ?_, tail.2⟩
          rw [itemKey]
          exact tail.1 x member
      | erase key =>
        simp only [Option.some.injEq] at edited
        subst edited
        exact tail.2
    · rename_i greater
      cases edit with
      | insert item | set item =>
        simp only [Option.some.injEq] at edited
        subst edited
        have itemKey := keyOk item (by first | exact Or.inl rfl | exact Or.inr rfl)
        have itemLtY : keyCompare (indexKey item) (indexKey y) = .lt := by
          rw [itemKey, OrientedCmp.eq_swap (cmp := keyCompare)]
          simp only [IndexEdit.key] at itemKey
          rw [greater]
          rfl
        refine List.pairwise_cons.mpr ⟨fun x member => ?_, asc⟩
        rcases List.mem_cons.mp member with rfl | inside
        · exact itemLtY
        · exact TransCmp.lt_trans itemLtY (tail.1 x inside)
      | erase key => simp at edited

/-- Keep / short-alone / sole-part branch: the edited items stay one part at its bound. -/
theorem keep_toList {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b k : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf)
    (atOrBelow : keyCompare b k ≠ .gt) (later : ∀ e ∈ suf, keyCompare e.1 k = .gt)
    {edit : IndexEdit} (keyIs : edit.key = k) {items : List IndexItem}
    (edited : editItems edit p.items = some items) (nonempty : items ≠ []) (v : IndexPart) :
    ((c.parts.erase b).insert (partBound b.isEmpty items) v).toList =
      pre ++ (partBound b.isEmpty items, v) :: suf := by
  obtain ⟨below, above⟩ := own_between shape split atOrBelow later keyIs edited nonempty
  exact insert_between (erased_toList split) below above

theorem partBound_take (first : Bool) (items : List IndexItem) :
    partBound first (items.take 512) = partBound first items := by
  cases items <;> simp [partBound]

/-- Split branch (1,025 items): the left half keeps the part's bound, the right half follows at
its own first key. -/
theorem split_toList {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b k : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf)
    (atOrBelow : keyCompare b k ≠ .gt) (later : ∀ e ∈ suf, keyCompare e.1 k = .gt)
    {edit : IndexEdit} (keyIs : edit.key = k)
    (keyOk : ∀ item, (edit = .insert item ∨ edit = .set item) → indexKey item = edit.key)
    {items : List IndexItem} (edited : editItems edit p.items = some items)
    (big : 1024 < items.length) (vl vr : IndexPart) :
    (((c.parts.erase b).insert (partBound b.isEmpty (items.take 512)) vl).insert
        (partBound false (items.drop 512)) vr).toList =
      pre ++ (partBound b.isEmpty (items.take 512), vl) ::
        (partBound false (items.drop 512), vr) :: suf := by
  have nonempty : items ≠ [] := by
    intro empty; rw [empty] at big; simp at big
  have asc := editItems_ascending edit keyOk p.items items
    (List.pairwise_append.mp (List.pairwise_append.mp
      (flatten_split split ▸ shape.ascending)).1).2.1 edited
  have keys := edited_keys shape split atOrBelow later keyIs edited
  rw [partBound_take]
  have first := keep_toList shape split atOrBelow later keyIs edited nonempty vl
  obtain ⟨below, above⟩ := own_between shape split atOrBelow later keyIs edited nonempty
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have restNonempty : (y :: ys).drop 512 ≠ [] := by
    intro empty
    have lengthIs : ((y :: ys).drop 512).length = (y :: ys).length - 512 := List.length_drop ..
    rw [empty] at lengthIs
    simp only [List.length_nil] at lengthIs
    omega
  obtain ⟨z, zs, dropIs⟩ := List.exists_cons_of_ne_nil restNonempty
  have zIn : z ∈ y :: ys := List.mem_of_mem_drop (by rw [dropIs]; exact List.mem_cons_self ..)
  have brIs : partBound false ((y :: ys).drop 512) = indexKey z := by
    simp [partBound, dropIs]
  have ownBelowBr : keyCompare (partBound b.isEmpty (y :: ys)) (indexKey z) = .lt := by
    by_cases nilB : b = []
    · subst nilB
      obtain ⟨a, as, aIs⟩ := List.exists_cons_of_ne_nil (indexKey_ne_nil z)
      simp only [List.isEmpty_nil, partBound, ↓reduceIte, aIs]
      rfl
    · have ownIs : partBound b.isEmpty (y :: ys) = indexKey y := by
        simp [partBound, List.isEmpty_iff, nilB]
      rw [ownIs]
      have zInYs : z ∈ ys := by
        have : z ∈ ys.drop 511 := by
          simpa [List.drop_succ_cons] using (show z ∈ (y :: ys).drop 512 by
            rw [dropIs]; exact List.mem_cons_self ..)
        exact List.mem_of_mem_drop this
      exact (List.pairwise_cons.mp asc).1 z zInYs
  rw [brIs, show pre ++ (partBound b.isEmpty (y :: ys), vl) :: (indexKey z, vr) :: suf =
    (pre ++ [(partBound b.isEmpty (y :: ys), vl)]) ++ (indexKey z, vr) :: suf by simp]
  apply insert_between (pre := pre ++ [(partBound b.isEmpty (y :: ys), vl)]) (suf := suf)
  · rw [first]; simp
  · intro x member
    rcases List.mem_append.mp member with inside | single
    · exact TransCmp.lt_trans (below x inside) ownBelowBr
    · simp only [List.mem_singleton] at single
      subst single
      exact ownBelowBr
  · intro x member
    exact keys.1 z zIn x member

/-- Emptied part, not the first (or no next part): the map simply loses it. -/
theorem drop_toList {c : IndexChunks} {pre suf : Entries IndexPart} {b : List KeyAtom}
    {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf) :
    (c.parts.erase b).toList = pre ++ suf :=
  erased_toList split

/-- Emptied first part with a next part: the next part takes the bound `[]`. -/
theorem rekey_toList {c : IndexChunks} {suf : Entries IndexPart} {p : IndexPart}
    {next : List KeyAtom} {q : IndexPart}
    (split : c.parts.toList = [] ++ ([], p) :: (next, q) :: suf) :
    (((c.parts.erase []).erase next).insert [] q).toList = ([], q) :: suf := by
  have erased := erased_toList split
  have twice := erased_toList (t := c.parts.erase []) (pre := []) (b := next) (p := q)
    (suf := suf) (by simpa using erased)
  have sorted : Ascending (([] : Entries IndexPart) ++ ([], p) :: (next, q) :: suf) :=
    split ▸ toList_sorted c.parts
  have above : ∀ x ∈ suf, keyCompare [] x.1 = .lt := by
    intro x member
    have pairs := (List.pairwise_cons.mp (List.nil_append _ ▸ sorted)).1
    exact pairs x (List.mem_cons_of_mem _ member)
  have result := insert_between (t := (c.parts.erase []).erase next) (pre := []) (suf := suf)
    (k := []) (v := q) (by simpa using twice) (by simp) above
  simpa using result

/-- Merge-with-next branch: both parts leave, the merged items take the edited part's bound. -/
theorem mergeNext_toList {c : IndexChunks} (shape : Layout c) {pre suf₂ : Entries IndexPart}
    {b k next : List KeyAtom} {p q : IndexPart}
    (split : c.parts.toList = pre ++ (b, p) :: (next, q) :: suf₂)
    (atOrBelow : keyCompare b k ≠ .gt) (later : ∀ e ∈ (next, q) :: suf₂, keyCompare e.1 k = .gt)
    {edit : IndexEdit} (keyIs : edit.key = k) {items : List IndexItem}
    (edited : editItems edit p.items = some items) (nonempty : items ≠ []) (v : IndexPart) :
    (((c.parts.erase b).erase next).insert (partBound b.isEmpty items) v).toList =
      pre ++ (partBound b.isEmpty items, v) :: suf₂ := by
  obtain ⟨below, above⟩ := own_between shape split atOrBelow later keyIs edited nonempty
  have erased := erased_toList split
  have twice := erased_toList (t := c.parts.erase b) (pre := pre) (b := next) (p := q)
    (suf := suf₂) erased
  exact insert_between twice below fun x member => above x (List.mem_cons_of_mem _ member)

/-- Merge-with-previous branch (the edited part is last): both leave, the merged items keep the
previous part's bound. -/
theorem mergePrev_toList {c : IndexChunks} {pre₂ : Entries IndexPart} {b prev : List KeyAtom}
    {p q : IndexPart} (split : c.parts.toList = (pre₂ ++ [(prev, q)]) ++ [(b, p)])
    (v : IndexPart) :
    (((c.parts.erase b).erase prev).insert prev v).toList = pre₂ ++ [(prev, v)] := by
  have erased := erased_toList (pre := pre₂ ++ [(prev, q)]) (suf := []) (by simpa using split)
  have twice := erased_toList (t := c.parts.erase b) (pre := pre₂) (b := prev) (p := q)
    (suf := []) (by simpa using erased)
  have sorted : Ascending ((pre₂ ++ [(prev, q)]) ++ [(b, p)]) := split ▸ toList_sorted c.parts
  have below : ∀ x ∈ pre₂, keyCompare x.1 prev = .lt := by
    intro x member
    have front := (List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2
    exact front x member (prev, q) (List.mem_singleton_self _)
  have result := insert_between (t := (c.parts.erase b).erase prev) (pre := pre₂) (suf := [])
    (k := prev) (v := v) (by simpa using twice) below (by simp)
  simpa using result

/-- The part after the edited one: it starts at its bound, ascends, and lies below every later
bound. -/
theorem next_facts {c : IndexChunks} (shape : Layout c) {pre suf₂ : Entries IndexPart}
    {b next : List KeyAtom} {p q : IndexPart}
    (split : c.parts.toList = pre ++ (b, p) :: (next, q) :: suf₂) :
    ∃ y ys, q.items = y :: ys ∧ next = indexKey y ∧ ItemsAscending q.items ∧
      ∀ x ∈ q.items, ∀ e ∈ suf₂, keyCompare (indexKey x) e.1 = .lt := by
  have split' : c.parts.toList = (pre ++ [(b, p)]) ++ (next, q) :: suf₂ := by simpa using split
  obtain ⟨y, ys, itemsIs, boundIs⟩ := canonical_tail shape.bounds split (Or.inr trivial)
    (next, q) (List.mem_cons_self ..)
  have asc := shape.ascending
  rw [flatten_split split'] at asc
  refine ⟨y, ys, itemsIs, boundIs, (List.pairwise_append.mp
    (List.pairwise_append.mp asc).1).2.1, fun x member e eIn => ?_⟩
  obtain ⟨z, zs, zItems, zBound⟩ := canonical_tail shape.bounds split' (Or.inr trivial) e eIn
  have cross := ascending_cross (front := (pre ++ [(b, p)]).flatMap (fun e => e.2.items) ++
    q.items) (back := suf₂.flatMap fun e => e.2.items) asc
  rw [zBound]
  exact cross x (List.mem_append_right _ member) z
    (List.mem_flatMap.mpr ⟨e, eIn, by rw [zItems]; exact List.mem_cons_self ..⟩)

/-- Borrow-from-next branch: the edited part takes the next part's first items, the rest of the
next part follows at its new first key. -/
theorem borrowNext_toList {c : IndexChunks} (shape : Layout c) {pre suf₂ : Entries IndexPart}
    {b k next : List KeyAtom} {p q : IndexPart}
    (split : c.parts.toList = pre ++ (b, p) :: (next, q) :: suf₂)
    (atOrBelow : keyCompare b k ≠ .gt) (later : ∀ e ∈ (next, q) :: suf₂, keyCompare e.1 k = .gt)
    {edit : IndexEdit} (keyIs : edit.key = k) {items : List IndexItem}
    (edited : editItems edit p.items = some items) (nonempty : items ≠ []) {m : Nat}
    (kept : m < q.items.length) (v w : IndexPart) :
    ((((c.parts.erase b).erase next).insert (partBound b.isEmpty items) v).insert
        (partBound false (q.items.drop m)) w).toList =
      pre ++ (partBound b.isEmpty items, v) :: (partBound false (q.items.drop m), w) :: suf₂ := by
  have first := mergeNext_toList shape split atOrBelow later keyIs edited nonempty v
  obtain ⟨below, above⟩ := own_between shape split atOrBelow later keyIs edited nonempty
  obtain ⟨y, ys, qIs, nextIs, qAsc, qBelow⟩ := next_facts shape split
  have dropNonempty : q.items.drop m ≠ [] := by
    intro empty
    have lengthIs : (q.items.drop m).length = q.items.length - m := List.length_drop ..
    rw [empty] at lengthIs
    simp only [List.length_nil] at lengthIs
    omega
  obtain ⟨z, zs, dropIs⟩ := List.exists_cons_of_ne_nil dropNonempty
  have zIn : z ∈ q.items := List.mem_of_mem_drop (by rw [dropIs]; exact List.mem_cons_self ..)
  have kbIs : partBound false (q.items.drop m) = indexKey z := by simp [partBound, dropIs]
  have ownLtNext : keyCompare (partBound b.isEmpty items) next = .lt :=
    above (next, q) (List.mem_cons_self ..)
  have nextLeZ : keyCompare next (indexKey z) ≠ .gt := by
    rw [nextIs]
    rw [qIs] at zIn qAsc
    rcases List.mem_cons.mp zIn with rfl | inside
    · rw [ReflCmp.compare_self (cmp := keyCompare)]
      decide
    · rw [(List.pairwise_cons.mp qAsc).1 z inside]
      decide
  have ownLtZ := lt_of_lt_of_notGt ownLtNext nextLeZ
  rw [kbIs, show pre ++ (partBound b.isEmpty items, v) :: (indexKey z, w) :: suf₂ =
    (pre ++ [(partBound b.isEmpty items, v)]) ++ (indexKey z, w) :: suf₂ by simp]
  apply insert_between (pre := pre ++ [(partBound b.isEmpty items, v)]) (suf := suf₂)
  · rw [first]; simp
  · intro x member
    rcases List.mem_append.mp member with inside | single
    · exact TransCmp.lt_trans (below x inside) ownLtZ
    · simp only [List.mem_singleton] at single
      subst single
      exact ownLtZ
  · intro x member
    exact qBelow z zIn x member

/-- The part before the edited (last) one: every item after its first lies above its bound. -/
theorem prev_facts {c : IndexChunks} (shape : Layout c) {pre₂ : Entries IndexPart}
    {b prev : List KeyAtom} {p q : IndexPart}
    (split : c.parts.toList = (pre₂ ++ [(prev, q)]) ++ [(b, p)]) :
    ∃ y ys, q.items = y :: ys ∧ ∀ x ∈ ys, keyCompare prev (indexKey x) = .lt := by
  have qIn : (prev, q) ∈ c.parts.toList := by rw [split]; simp
  obtain ⟨qNonempty, -⟩ := shape.sizes (prev, q) qIn
  obtain ⟨y, ys, qIs⟩ := List.exists_cons_of_ne_nil qNonempty
  have asc := shape.ascending
  rw [flatten_split (pre := pre₂) (suf := [(b, p)]) (by simpa using split)] at asc
  have qAsc := (List.pairwise_append.mp (List.pairwise_append.mp asc).1).2.1
  rw [qIs] at qAsc
  refine ⟨y, ys, qIs, fun x member => ?_⟩
  have yLtX := (List.pairwise_cons.mp qAsc).1 x member
  cases pre₂ with
  | nil =>
    have bounds := shape.bounds
    rw [split] at bounds
    have prevNil : prev = [] := bounds.1
    subst prevNil
    obtain ⟨a, as, aIs⟩ := List.exists_cons_of_ne_nil (indexKey_ne_nil x)
    rw [aIs]
    rfl
  | cons first rest =>
    obtain ⟨z, zs, zItems, zBound⟩ := canonical_tail shape.bounds (front := []) (head := first)
      (rest := rest ++ [(prev, q), (b, p)]) (by simpa using split) (Or.inr trivial) (prev, q)
      (by simp)
    rw [qIs] at zItems
    simp only [List.cons.injEq] at zItems
    obtain ⟨rfl, -⟩ := zItems
    have prevIs : prev = indexKey y := zBound
    rw [prevIs]
    exact yLtX

/-- Borrow-from-previous branch (the edited part is last): the previous part keeps its first
items, its tail joins the edited items at the tail's first key. -/
theorem borrowPrev_toList {c : IndexChunks} (shape : Layout c) {pre₂ : Entries IndexPart}
    {b prev : List KeyAtom} {p q : IndexPart}
    (split : c.parts.toList = (pre₂ ++ [(prev, q)]) ++ [(b, p)]) {keep : Nat}
    (positive : 0 < keep) (bounded : keep < q.items.length) (items : List IndexItem)
    (v w : IndexPart) :
    ((((c.parts.erase b).erase prev).insert prev v).insert
        (partBound false (q.items.drop keep ++ items)) w).toList =
      pre₂ ++ [(prev, v), (partBound false (q.items.drop keep ++ items), w)] := by
  have first := mergePrev_toList split v
  obtain ⟨y, ys, qIs, after⟩ := prev_facts shape split
  have sorted : Ascending ((pre₂ ++ [(prev, q)]) ++ [(b, p)]) := split ▸ toList_sorted c.parts
  have pre₂Below : ∀ x ∈ pre₂, keyCompare x.1 prev = .lt := by
    intro x member
    exact (List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 x member (prev, q)
      (List.mem_singleton_self _)
  rw [qIs] at bounded ⊢
  obtain ⟨keep', rfl⟩ : ∃ k, keep = k + 1 := ⟨keep - 1, by omega⟩
  simp only [List.drop_succ_cons]
  have dropNonempty : ys.drop keep' ≠ [] := by
    intro empty
    have lengthIs : (ys.drop keep').length = ys.length - keep' := List.length_drop ..
    rw [empty] at lengthIs
    simp only [List.length_nil, List.length_cons] at lengthIs bounded
    omega
  obtain ⟨z, zs, dropIs⟩ := List.exists_cons_of_ne_nil dropNonempty
  have zIn : z ∈ ys := List.mem_of_mem_drop (by rw [dropIs]; exact List.mem_cons_self ..)
  have mbIs : partBound false (ys.drop keep' ++ items) = indexKey z := by
    simp [partBound, dropIs]
  have prevLtZ := after z zIn
  rw [mbIs, show pre₂ ++ [(prev, v), (indexKey z, w)] = (pre₂ ++ [(prev, v)]) ++
    [(indexKey z, w)] by simp]
  apply insert_between (pre := pre₂ ++ [(prev, v)]) (suf := [])
  · rw [first]; simp
  · intro x member
    rcases List.mem_append.mp member with inside | single
    · exact TransCmp.lt_trans (pre₂Below x inside) prevLtZ
    · simp only [List.mem_singleton] at single
      subst single
      exact prevLtZ
  · simp

/-- No part at or below a key ⇒ no parts at all (the first bound `[]` is below every key). -/
theorem empty_of_none {c : IndexChunks} (shape : Layout c) {k : List KeyAtom}
    (none : c.parts.getEntryLE? k = none) : c.parts.toList = [] := by
  rw [getEntryLE?_eq_findRev, List.findRev?_eq_find?_reverse, List.find?_eq_none] at none
  cases listIs : c.parts.toList with
  | nil => rfl
  | cons first rest =>
    exfalso
    have bounds := shape.bounds
    rw [listIs] at bounds
    have firstNil : first.1 = [] := bounds.1
    have bad := none first (by rw [listIs]; simp)
    rw [firstNil] at bad
    cases k <;> simp [keyCompare, List.compareLex, Ordering.isLE] at bad

/-- A sidecar's projection = its entry list's items in order. -/
theorem flatten_of_toList {c : IndexChunks} {entries : Entries IndexPart}
    (listIs : c.parts.toList = entries) :
    c.flatten = entries.flatMap fun e => e.2.items := by
  simp only [IndexChunks.flatten, listIs]

/-- Settling an edited part: the projection = the items before ++ the edited items ++ the items
after, in every branch (drop, re-key, split, keep, merge/borrow with the next or previous part). -/
theorem settle_flatten {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b k : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf)
    (atOrBelow : keyCompare b k ≠ .gt) (later : ∀ e ∈ suf, keyCompare e.1 k = .gt)
    {edit : IndexEdit} (keyIs : edit.key = k)
    (keyOk : ∀ item, (edit = .insert item ∨ edit = .set item) → indexKey item = edit.key)
    {items : List IndexItem} (edited : editItems edit p.items = some items) :
    (c.settle (c.parts.erase b) b items).flatten =
      pre.flatMap (fun e => e.2.items) ++ items ++ suf.flatMap (fun e => e.2.items) := by
  have nextIs := erased_next split
  have prevIs := erased_previous split
  unfold IndexChunks.settle
  rw [nextIs, prevIs]
  by_cases empty : items = []
  · subst empty
    simp only [List.isEmpty_nil, ↓reduceIte, List.append_nil]
    by_cases nilB : b = []
    · have nilPre := (bound_nil_iff shape split).mp nilB
      subst nilB
      subst nilPre
      cases suf with
      | nil =>
        simp only [List.isEmpty_nil, List.head?_nil]
        rw [flatten_of_toList (drop_toList split)]
        simp
      | cons e suf₂ =>
        obtain ⟨next, q⟩ := e
        simp only [List.isEmpty_nil, List.head?_cons]
        rw [flatten_of_toList (rekey_toList (by simpa using split))]
        simp
    · have notEmpty : b.isEmpty = false := by simpa [List.isEmpty_iff] using nilB
      simp only [notEmpty]
      rw [flatten_of_toList (drop_toList split)]
      simp
  · have notEmpty : items.isEmpty = false := by simpa [List.isEmpty_iff] using empty
    simp only [notEmpty, Bool.false_eq_true, ↓reduceIte]
    by_cases big : 1024 < items.length
    · simp only [big, ↓reduceIte]
      rw [flatten_of_toList (split_toList shape split atOrBelow later keyIs keyOk edited big _ _)]
      simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
      rw [← List.append_assoc (items.take 512), List.take_append_drop]
    · simp only [big, ↓reduceIte]
      by_cases mid : 512 ≤ items.length
      · simp only [mid, ↓reduceIte]
        rw [flatten_of_toList (keep_toList shape split atOrBelow later keyIs edited empty _)]
        simp [List.append_assoc]
      · simp only [mid, ↓reduceIte]
        generalize (if c.short = some b then none else c.short) = short
        cases short with
        | none =>
          simp only
          rw [flatten_of_toList (keep_toList shape split atOrBelow later keyIs edited empty _)]
          simp [List.append_assoc]
        | some other =>
          simp only
          cases suf with
          | cons e suf₂ =>
            obtain ⟨next, q⟩ := e
            simp only [List.head?_cons]
            by_cases fits : items.length + q.items.length ≤ 1024
            · simp only [fits, ↓reduceIte]
              rw [flatten_of_toList (mergeNext_toList shape split atOrBelow later keyIs edited
                empty _)]
              simp [List.append_assoc]
            · simp only [fits, ↓reduceIte]
              rw [flatten_of_toList (borrowNext_toList shape split atOrBelow later keyIs edited
                empty (m := 512 - items.length) (by omega) _ _)]
              simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
              rw [← List.append_assoc (q.items.take _), List.take_append_drop]
          | nil =>
            simp only [List.head?_nil]
            cases lastIs : pre.getLast? with
            | none =>
              have nilPre : pre = [] := List.getLast?_eq_none_iff.mp lastIs
              subst nilPre
              simp only
              rw [flatten_of_toList (keep_toList shape split atOrBelow later keyIs edited empty _)]
              simp
            | some e =>
              obtain ⟨prev, q⟩ := e
              obtain ⟨pre₂, rfl⟩ := List.getLast?_eq_some_iff.mp lastIs
              have split₂ : c.parts.toList = (pre₂ ++ [(prev, q)]) ++ [(b, p)] := by
                simpa using split
              simp only
              by_cases fits : q.items.length + items.length ≤ 1024
              · simp only [fits, ↓reduceIte]
                rw [flatten_of_toList (mergePrev_toList split₂ _)]
                simp [List.append_assoc]
              · simp only [fits, ↓reduceIte]
                rw [flatten_of_toList (borrowPrev_toList shape split₂
                  (keep := q.items.length - (512 - items.length)) (by omega) (by omega) items
                  _ _)]
                simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  List.append_assoc, List.append_nil]
                rw [← List.append_assoc (q.items.take _), List.take_append_drop]

/-- SW-K2 partition half: an edit on the sidecar's parts = the same edit on its flattened
projection (for any well-shaped sidecar; an inserted or set item sits at the edit's key). -/
theorem apply_flatten {c : IndexChunks} (shape : Layout c) (edit : IndexEdit)
    (keyOk : ∀ item, (edit = .insert item ∨ edit = .set item) → indexKey item = edit.key) :
    (c.apply edit).flatten = editList edit c.flatten := by
  unfold IndexChunks.apply
  cases found : c.parts.getEntryLE? edit.key with
  | none =>
    have empty := empty_of_none shape found
    have flatEmpty : c.flatten = [] := by rw [flatten_of_toList empty]; rfl
    cases edit with
    | insert item | set item =>
      simp only
      rw [flatten_of_toList (insert_between (pre := []) (suf := []) (by simpa using empty)
        (by simp) (by simp)), flatEmpty]
      simp [editList, editItems]
    | erase key =>
      simp only
      rw [flatEmpty]
      simp [editList, editItems]
  | some entry =>
    obtain ⟨b, p⟩ := entry
    obtain ⟨pre, suf, split, atOrBelow, later⟩ := locate found
    have window := editList_window edit (pre.flatMap fun e => e.2.items) p.items
      (suf.flatMap fun e => e.2.items) (pre_below shape split atOrBelow)
      (suf_above shape split later)
    rw [flatten_split split, window]
    simp only
    cases edited : editItems edit p.items with
    | none =>
      simp only
      rw [flatten_split split]
      simp [editList, edited]
    | some items =>
      simp only
      rw [settle_flatten shape split atOrBelow later rfl keyOk edited]
      simp [editList, edited]

#print axioms apply_flatten

/-- An edit keeps the projection ascending (the projection-level half of `Shape`). -/
theorem apply_ascending {c : IndexChunks} (shape : Layout c) (edit : IndexEdit)
    (keyOk : ∀ item, (edit = .insert item ∨ edit = .set item) → indexKey item = edit.key) :
    ItemsAscending (c.apply edit).flatten := by
  rw [apply_flatten shape edit keyOk]
  unfold editList
  cases edited : editItems edit c.flatten with
  | none => exact shape.ascending
  | some result => exact editItems_ascending edit keyOk c.flatten result shape.ascending edited

theorem keys_any (items : List IndexItem) : ∀ x ∈ items, indexKey x ≠ [] :=
  fun x _ => indexKey_ne_nil x

/-- A non-head entry's canonical form: its bound = its first item's key. -/
def Canon (e : List KeyAtom × IndexPart) : Prop := ∃ x xs, e.2.items = x :: xs ∧ e.1 = indexKey x

theorem canonical_iff (entries : Entries IndexPart) :
    CanonicalBounds entries ↔ (∀ e ∈ entries.head?, e.1 = []) ∧ ∀ e ∈ entries.tail, Canon e := by
  cases entries with
  | nil => simp [CanonicalBounds]
  | cons first rest => simp [CanonicalBounds, Canon]

/-- Every entry other than the head of a canonically bounded list is canonical. -/
theorem canon_of_old {pre suf : Entries IndexPart} {b : List KeyAtom} {p : IndexPart}
    (old : CanonicalBounds (pre ++ (b, p) :: suf)) :
    (∀ e ∈ suf, Canon e) ∧ (pre ≠ [] → (∀ e ∈ pre.tail, Canon e) ∧ Canon (b, p)) := by
  rw [canonical_iff] at old
  obtain ⟨-, tail⟩ := old
  cases pre with
  | nil =>
    simp only [List.nil_append, List.tail_cons] at tail
    exact ⟨tail, fun empty => absurd rfl empty⟩
  | cons first rest =>
    simp only [List.cons_append, List.tail_cons] at tail
    refine ⟨fun e member => tail e (by simp [member]), fun _ => ⟨fun e member => tail e
      (by simp only [List.tail_cons] at member; simp [member]), tail (b, p) (by simp)⟩⟩

theorem canon_partBound {items : List IndexItem} (nonempty : items ≠ []) (r : Option AnyRecordRef) :
    Canon (partBound false items, ⟨items, r⟩) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  exact ⟨x, xs, rfl, by simp [partBound]⟩


/-- An edit adds at most one item. -/
theorem editItems_length (edit : IndexEdit) : ∀ (items result : List IndexItem),
    editItems edit items = some result → result.length ≤ items.length + 1
  | [], result, edited => by
    cases edit with
    | insert item | set item =>
      simp only [editItems, Option.some.injEq] at edited
      subst edited
      simp
    | erase key => simp [editItems] at edited
  | y :: ys, result, edited => by
    simp only [editItems] at edited
    split at edited
    · obtain ⟨rest, restEdited, rfl⟩ := Option.map_eq_some_iff.mp edited
      have := editItems_length edit ys rest restEdited
      simp only [List.length_cons]
      omega
    · cases edit with
      | insert item => simp at edited
      | set item =>
        simp only at edited
        split at edited
        · simp at edited
        · simp only [Option.some.injEq] at edited
          subst edited
          simp
      | erase key =>
        simp only [Option.some.injEq] at edited
        subst edited
        simp only [List.length_cons]
        omega
    · cases edit with
      | insert item | set item =>
        simp only [Option.some.injEq] at edited
        subst edited
        simp
      | erase key => simp at edited

/-- `partBound` reads only the head. -/
theorem partBound_head {first : Bool} {xs ys : List IndexItem} (same : xs.head? = ys.head?) :
    partBound first xs = partBound first ys := by
  simp [partBound, same]

/-- Sizes + bounds of a rebuilt entry list from its untouched parts' facts: the head keeps bound
`[]` and every other entry is canonical with 1–1,024 items. -/
theorem layout_entries {entries : Entries IndexPart}
    (sizes : ∀ e ∈ entries, e.2.items ≠ [] ∧ e.2.items.length ≤ 1024)
    (head : ∀ e ∈ entries.head?, e.1 = []) (tail : ∀ e ∈ entries.tail, Canon e) :
    (∀ e ∈ entries, e.2.items ≠ [] ∧ e.2.items.length ≤ 1024) ∧ CanonicalBounds entries :=
  ⟨sizes, (canonical_iff entries).mpr ⟨head, tail⟩⟩

/-- Canonical bounds of `pre ++ news ++ suf`: `pre` keeps its own facts; `news` supplies the head
bound `[]` when `pre` is empty and is canonical otherwise; `suf` is canonical. -/
theorem bounds_window {pre news suf : Entries IndexPart}
    (preHead : ∀ e ∈ pre.head?, e.1 = []) (preTail : ∀ e ∈ pre.tail, Canon e)
    (newsFirst : pre = [] → (∀ e ∈ news.head?, e.1 = []) ∧ ∀ e ∈ news.tail, Canon e)
    (newsLater : pre ≠ [] → ∀ e ∈ news, Canon e)
    (filled : pre = [] → news = [] → suf = []) (sufCanon : ∀ e ∈ suf, Canon e) :
    CanonicalBounds (pre ++ news ++ suf) := by
  rw [canonical_iff]
  cases pre with
  | nil =>
    obtain ⟨headNil, tailCanon⟩ := newsFirst rfl
    cases news with
    | nil =>
      have empty := filled rfl rfl
      subst empty
      simp
    | cons n ns =>
      simp only [List.nil_append, List.cons_append, List.head?_cons, Option.mem_def,
        Option.some.injEq, forall_eq', List.tail_cons]
      refine ⟨headNil n rfl, fun e member => ?_⟩
      rcases List.mem_append.mp member with inside | inside
      · exact tailCanon e (by simpa using inside)
      · exact sufCanon e inside
  | cons first rest =>
    simp only [List.cons_append, List.head?_cons, List.tail_cons]
    refine ⟨fun e member => preHead e (by simpa using member), fun e member => ?_⟩
    rcases List.mem_append.mp member with inside | inside
    · rcases List.mem_append.mp inside with old | new
      · exact preTail e (by simpa using old)
      · exact newsLater (by simp) e new
    · exact sufCanon e inside

section Sizes

/-- A part of 1–1,024 items. -/
def Sized (e : List KeyAtom × IndexPart) : Prop := e.2.items ≠ [] ∧ e.2.items.length ≤ 1024

/-- The edited part's window keeps its neighbours' facts: the head bound `[]`, canonical later
entries (the edited part too, unless it is the head) and 1–1,024 items each. -/
theorem window_facts {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf) :
    (∀ e ∈ pre.head?, e.1 = []) ∧ (∀ e ∈ pre.tail, Canon e) ∧ (∀ e ∈ suf, Canon e) ∧
      (pre ≠ [] → Canon (b, p)) ∧ (∀ e ∈ pre, Sized e) ∧ (∀ e ∈ suf, Sized e) ∧
      Sized (b, p) := by
  have bounds := shape.bounds
  rw [split] at bounds
  obtain ⟨sufCanon, preCanon⟩ := canon_of_old bounds
  have head := ((canonical_iff _).mp bounds).1
  refine ⟨fun e member => head e ?_, fun e member => ?_, sufCanon, fun present =>
    (preCanon present).2, fun e member => shape.sizes e (by rw [split]; simp [member]),
    fun e member => shape.sizes e (by rw [split]; simp [member]),
    shape.sizes (b, p) (by rw [split]; simp)⟩
  · cases pre with
    | nil => simp at member
    | cons first rest =>
      simp only [List.cons_append, List.head?_cons] at member ⊢
      exact member
  · cases pre with
    | nil => simp at member
    | cons first rest => exact (preCanon (by simp)).1 e member

/-- The edited part's new bound: `[]` at the head, else canonical over any items sharing the
edited items' head. -/
theorem own_canon {pre : Entries IndexPart} {b : List KeyAtom} (nilIff : b = [] ↔ pre = [])
    (items : List IndexItem) {xs : List IndexItem} (nonempty : xs ≠ [])
    (same : xs.head? = items.head?) (r : Option AnyRecordRef) :
    (pre = [] → partBound b.isEmpty items = []) ∧
      (pre ≠ [] → Canon (partBound b.isEmpty items, ⟨xs, r⟩)) := by
  constructor
  · intro nilPre
    rw [nilIff.mpr nilPre]
    simp [partBound]
  · intro present
    have notNil : ¬ b = [] := fun nilB => present (nilIff.mp nilB)
    have flag : b.isEmpty = false := by simpa [List.isEmpty_iff] using notNil
    rw [flag, partBound_head (first := false) same.symm]
    exact canon_partBound nonempty r

/-- A canonical entry stays canonical over any items with the same head. -/
theorem canon_head {b : List KeyAtom} {q : IndexPart} (old : Canon (b, q)) {xs : List IndexItem}
    (same : xs.head? = q.items.head?) (r : Option AnyRecordRef) : Canon (b, ⟨xs, r⟩) := by
  obtain ⟨x, rest, itemsIs, boundIs⟩ := old
  have itemsIs' : q.items = x :: rest := itemsIs
  rw [itemsIs'] at same
  cases xs with
  | nil => simp at same
  | cons y ys =>
    have yIs : y = x := by simpa using same
    subst yIs
    exact ⟨y, ys, rfl, boundIs⟩

/-- One rebuilt part at the edited part's place (bound from the edited items' head). -/
theorem sized_one {pre suf : Entries IndexPart} {b : List KeyAtom} (nilIff : b = [] ↔ pre = [])
    (preHead : ∀ e ∈ pre.head?, e.1 = []) (preTail : ∀ e ∈ pre.tail, Canon e)
    (sufCanon : ∀ e ∈ suf, Canon e) (preSized : ∀ e ∈ pre, Sized e)
    (sufSized : ∀ e ∈ suf, Sized e) (items : List IndexItem) {xs : List IndexItem}
    (nonempty : xs ≠ []) (same : xs.head? = items.head?) (fits : xs.length ≤ 1024)
    (r : Option AnyRecordRef) :
    (∀ e ∈ pre ++ (partBound b.isEmpty items, ⟨xs, r⟩) :: suf, Sized e) ∧
      CanonicalBounds (pre ++ (partBound b.isEmpty items, ⟨xs, r⟩) :: suf) := by
  have own := own_canon nilIff items nonempty same r
  refine ⟨fun e member => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at member
    rcases member with inside | rfl | inside
    · exact preSized e inside
    · exact ⟨nonempty, fits⟩
    · exact sufSized e inside
  · have bounds := bounds_window (pre := pre) (news := [(partBound b.isEmpty items, ⟨xs, r⟩)])
      (suf := suf) preHead preTail
      (fun nilPre => ⟨fun e member => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at member
          subst member
          exact own.1 nilPre,
        fun e member => by simp at member⟩)
      (fun present e member => by
          simp only [List.mem_singleton] at member
          subst member
          exact own.2 present)
      (fun _ bad => by simp at bad) sufCanon
    rw [List.append_assoc] at bounds
    exact bounds

/-- The facts of the entries before the last one of `pre₂ ++ [(prev, q)]`. -/
theorem last_facts {pre₂ : Entries IndexPart} {prev : List KeyAtom} {q : IndexPart}
    (preHead : ∀ e ∈ (pre₂ ++ [(prev, q)]).head?, e.1 = [])
    (preTail : ∀ e ∈ (pre₂ ++ [(prev, q)]).tail, Canon e) :
    (∀ e ∈ pre₂.head?, e.1 = []) ∧ (∀ e ∈ pre₂.tail, Canon e) ∧ (pre₂ = [] → prev = []) ∧
      (pre₂ ≠ [] → Canon (prev, q)) := by
  cases pre₂ with
  | nil => exact ⟨by simp, by simp, fun _ => preHead (prev, q) (by simp), fun bad => absurd rfl bad⟩
  | cons first rest =>
    refine ⟨fun e member => preHead e ?_, fun e member => preTail e
      (List.mem_append_left _ member), fun bad => by simp at bad, fun _ => preTail (prev, q)
      (List.mem_append_right _ (List.mem_singleton_self _))⟩
    simp only [List.cons_append, List.head?_cons] at member ⊢
    exact member

/-- Settling keeps every part at 1–1,024 items under canonical bounds (every branch). -/
theorem settle_sized {c : IndexChunks} (shape : Layout c) {pre suf : Entries IndexPart}
    {b k : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf)
    (atOrBelow : keyCompare b k ≠ .gt) (later : ∀ e ∈ suf, keyCompare e.1 k = .gt)
    {edit : IndexEdit} (keyIs : edit.key = k)
    (keyOk : ∀ item, (edit = .insert item ∨ edit = .set item) → indexKey item = edit.key)
    {items : List IndexItem} (edited : editItems edit p.items = some items) :
    (∀ e ∈ (c.settle (c.parts.erase b) b items).parts.toList, Sized e) ∧
      CanonicalBounds (c.settle (c.parts.erase b) b items).parts.toList := by
  obtain ⟨preHead, preTail, sufCanon, -, preSized, sufSized, pSized⟩ := window_facts shape split
  have nilIff := bound_nil_iff shape split
  have grown := editItems_length edit p.items items edited
  have pLen : p.items.length ≤ 1024 := pSized.2
  have nextIs := erased_next split
  have prevIs := erased_previous split
  unfold IndexChunks.settle
  rw [nextIs, prevIs]
  by_cases empty : items = []
  · subst empty
    simp only [List.isEmpty_nil, ↓reduceIte]
    by_cases nilB : b = []
    · have nilPre := nilIff.mp nilB
      subst nilB
      subst nilPre
      cases suf with
      | nil =>
        simp only [List.isEmpty_nil, List.head?_nil]
        rw [drop_toList split]
        simp [CanonicalBounds]
      | cons e suf₂ =>
        obtain ⟨next, q⟩ := e
        simp only [List.isEmpty_nil, List.head?_cons]
        rw [rekey_toList (by simpa using split)]
        refine ⟨fun e member => ?_, (canonical_iff _).mpr ⟨by simp, fun e member =>
          sufCanon e (List.mem_cons_of_mem _ member)⟩⟩
        rcases List.mem_cons.mp member with rfl | inside
        · exact sufSized (next, q) (List.mem_cons_self ..)
        · exact sufSized e (List.mem_cons_of_mem _ inside)
    · have notEmpty : b.isEmpty = false := by simpa [List.isEmpty_iff] using nilB
      have present : pre ≠ [] := fun nilPre => nilB (nilIff.mpr nilPre)
      simp only [notEmpty]
      rw [drop_toList split]
      have bounds := bounds_window (pre := pre) (news := []) (suf := suf) preHead preTail
        (fun nilPre => absurd nilPre present) (fun _ e member => by simp at member)
        (fun nilPre => absurd nilPre present) sufCanon
      rw [List.append_nil] at bounds
      refine ⟨fun e member => ?_, bounds⟩
      rcases List.mem_append.mp member with inside | inside
      · exact preSized e inside
      · exact sufSized e inside
  · have notEmpty : items.isEmpty = false := by simpa [List.isEmpty_iff] using empty
    simp only [notEmpty, Bool.false_eq_true, ↓reduceIte]
    by_cases big : 1024 < items.length
    · simp only [big, ↓reduceIte]
      rw [split_toList shape split atOrBelow later keyIs keyOk edited big _ _]
      have leftLen : (items.take 512).length = 512 := by rw [List.length_take]; omega
      have rightLen : (items.drop 512).length = 513 := by rw [List.length_drop]; omega
      have leftNonempty : items.take 512 ≠ [] := by
        intro bad; rw [bad] at leftLen; simp at leftLen
      have rightNonempty : items.drop 512 ≠ [] := by
        intro bad; rw [bad] at rightLen; simp at rightLen
      exact sized_one nilIff preHead preTail
        (fun e member => by
          rcases List.mem_cons.mp member with rfl | inside
          · exact canon_partBound rightNonempty none
          · exact sufCanon e inside)
        preSized
        (fun e member => by
          rcases List.mem_cons.mp member with rfl | inside
          · exact ⟨rightNonempty, show (items.drop 512).length ≤ 1024 by omega⟩
          · exact sufSized e inside)
        (items.take 512) leftNonempty rfl (by omega) none
    · simp only [big, ↓reduceIte]
      have itemsLen : items.length ≤ 1024 := by omega
      by_cases mid : 512 ≤ items.length
      · simp only [mid, ↓reduceIte]
        rw [keep_toList shape split atOrBelow later keyIs edited empty _]
        exact sized_one nilIff preHead preTail sufCanon preSized sufSized items empty rfl itemsLen
          none
      · simp only [mid, ↓reduceIte]
        obtain ⟨z, zs, itemsIs⟩ := List.exists_cons_of_ne_nil empty
        generalize (if c.short = some b then none else c.short) = short
        cases short with
        | none =>
          simp only
          rw [keep_toList shape split atOrBelow later keyIs edited empty _]
          exact sized_one nilIff preHead preTail sufCanon preSized sufSized items empty rfl
            itemsLen none
        | some other =>
          simp only
          cases suf with
          | cons e suf₂ =>
            obtain ⟨next, q⟩ := e
            simp only [List.head?_cons]
            have qSized := sufSized (next, q) (List.mem_cons_self ..)
            have qLen : q.items.length ≤ 1024 := qSized.2
            have suf₂Sized : ∀ e ∈ suf₂, Sized e := fun e m => sufSized e (List.mem_cons_of_mem _ m)
            have suf₂Canon : ∀ e ∈ suf₂, Canon e :=
              fun e m => sufCanon e (List.mem_cons_of_mem _ m)
            by_cases fits : items.length + q.items.length ≤ 1024
            · simp only [fits, ↓reduceIte]
              rw [mergeNext_toList shape split atOrBelow later keyIs edited empty _]
              exact sized_one nilIff preHead preTail suf₂Canon preSized suf₂Sized items
                (by simp [itemsIs]) (by simp [itemsIs]) (by rw [List.length_append]; omega) none
            · simp only [fits, ↓reduceIte]
              have movedLt : 512 - items.length < q.items.length := by omega
              rw [borrowNext_toList shape split atOrBelow later keyIs edited empty
                (m := 512 - items.length) movedLt _ _]
              have ownLen : (items ++ q.items.take (512 - items.length)).length = 512 := by
                rw [List.length_append, List.length_take]; omega
              have keptLen : (q.items.drop (512 - items.length)).length =
                  q.items.length - (512 - items.length) := List.length_drop ..
              have keptNonempty : q.items.drop (512 - items.length) ≠ [] := by
                intro bad; rw [bad] at keptLen; simp at keptLen; omega
              exact sized_one nilIff preHead preTail
                (fun e member => by
                  rcases List.mem_cons.mp member with rfl | inside
                  · exact canon_partBound keptNonempty none
                  · exact suf₂Canon e inside)
                preSized
                (fun e member => by
                  rcases List.mem_cons.mp member with rfl | inside
                  · exact ⟨keptNonempty,
                      show (q.items.drop (512 - items.length)).length ≤ 1024 by omega⟩
                  · exact suf₂Sized e inside)
                items (by simp [itemsIs]) (by simp [itemsIs]) (by omega) none
          | nil =>
            simp only [List.head?_nil]
            cases lastIs : pre.getLast? with
            | none =>
              have nilPre : pre = [] := List.getLast?_eq_none_iff.mp lastIs
              subst nilPre
              simp only
              rw [keep_toList shape split atOrBelow later keyIs edited empty _]
              exact sized_one nilIff preHead preTail sufCanon preSized sufSized items empty rfl
                itemsLen none
            | some e =>
              obtain ⟨prev, q⟩ := e
              obtain ⟨pre₂, rfl⟩ := List.getLast?_eq_some_iff.mp lastIs
              have split₂ : c.parts.toList = (pre₂ ++ [(prev, q)]) ++ [(b, p)] := by
                simpa using split
              obtain ⟨pre₂Head, pre₂Tail, prevNil, prevCanon⟩ := last_facts preHead preTail
              have qSized := preSized (prev, q)
                (List.mem_append_right _ (List.mem_singleton_self _))
              have qNonempty : q.items ≠ [] := qSized.1
              have qLen : q.items.length ≤ 1024 := qSized.2
              obtain ⟨y, ys, qIs⟩ := List.exists_cons_of_ne_nil qNonempty
              have pre₂Sized : ∀ e ∈ pre₂, Sized e :=
                fun e m => preSized e (List.mem_append_left _ m)
              simp only
              by_cases fits : q.items.length + items.length ≤ 1024
              · simp only [fits, ↓reduceIte]
                rw [mergePrev_toList split₂ _]
                have mergedNonempty : q.items ++ items ≠ [] := by simp [qIs]
                refine ⟨fun e member => ?_, ?_⟩
                · simp only [List.mem_append, List.mem_singleton] at member
                  rcases member with inside | rfl
                  · exact pre₂Sized e inside
                  · exact ⟨mergedNonempty, show (q.items ++ items).length ≤ 1024 by
                      rw [List.length_append]; omega⟩
                · have bounds := bounds_window (pre := pre₂)
                    (news := [(prev, ⟨q.items ++ items, none⟩)]) (suf := []) pre₂Head pre₂Tail
                    (fun nilPre => ⟨fun e member => by
                        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at member
                        subst member
                        exact prevNil nilPre,
                      fun e member => by simp at member⟩)
                    (fun present e member => by
                        simp only [List.mem_singleton] at member
                        subst member
                        exact canon_head (prevCanon present) (by simp [qIs]) none)
                    (fun _ bad => by simp at bad) (by simp)
                  rw [List.append_nil] at bounds
                  exact bounds
              · simp only [fits, ↓reduceIte]
                generalize keepIs : q.items.length - (512 - items.length) = keep
                have keepPos : 0 < keep := by omega
                have keepLt : keep < q.items.length := by omega
                rw [borrowPrev_toList shape split₂ keepPos keepLt items _ _]
                have takeLen : (q.items.take keep).length = keep := by
                  rw [List.length_take]; omega
                have mineLen : (q.items.drop keep ++ items).length = 512 := by
                  rw [List.length_append, List.length_drop]; omega
                have takeNonempty : q.items.take keep ≠ [] := by
                  intro bad; rw [bad] at takeLen; simp at takeLen; omega
                have mineNonempty : q.items.drop keep ++ items ≠ [] := by
                  intro bad; rw [bad] at mineLen; simp at mineLen
                have takeHead : (q.items.take keep).head? = q.items.head? := by
                  obtain ⟨k, rfl⟩ : ∃ k, keep = k + 1 := ⟨keep - 1, by omega⟩
                  rw [qIs]; rfl
                have mine := canon_partBound mineNonempty none
                refine ⟨fun e member => ?_, ?_⟩
                · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
                  rcases member with inside | rfl | rfl
                  · exact pre₂Sized e inside
                  · exact ⟨takeNonempty, show (q.items.take keep).length ≤ 1024 by omega⟩
                  · exact ⟨mineNonempty, show (q.items.drop keep ++ items).length ≤ 1024 by omega⟩
                · have bounds := bounds_window (pre := pre₂)
                    (news := [(prev, ⟨q.items.take keep, none⟩),
                      (partBound false (q.items.drop keep ++ items),
                        ⟨q.items.drop keep ++ items, none⟩)]) (suf := []) pre₂Head pre₂Tail
                    (fun nilPre => ⟨fun e member => by
                        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at member
                        subst member
                        exact prevNil nilPre,
                      fun e member => by
                        simp only [List.tail_cons, List.mem_singleton] at member
                        subst member
                        exact mine⟩)
                    (fun present e member => by
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
                        rcases member with rfl | rfl
                        · exact canon_head (prevCanon present) takeHead none
                        · exact mine)
                    (fun _ bad => by simp at bad) (by simp)
                  rw [List.append_nil] at bounds
                  exact bounds

/-- SW-K2 partition half: an edit keeps a sidecar's layout (1–1,024 items per part, canonical
bounds, ascending projection). -/
theorem apply_layout {c : IndexChunks} (shape : Layout c) (edit : IndexEdit)
    (keyOk : ∀ item, (edit = .insert item ∨ edit = .set item) → indexKey item = edit.key) :
    Layout (c.apply edit) := by
  have both : (∀ e ∈ (c.apply edit).parts.toList, Sized e) ∧
      CanonicalBounds (c.apply edit).parts.toList := by
    unfold IndexChunks.apply
    cases found : c.parts.getEntryLE? edit.key with
    | none =>
      have empty := empty_of_none shape found
      cases edit with
      | insert item | set item =>
        simp only
        rw [insert_between (pre := []) (suf := []) (by simpa using empty) (by simp) (by simp)]
        simp [Sized, CanonicalBounds]
      | erase key =>
        simp only
        exact ⟨shape.sizes, shape.bounds⟩
    | some entry =>
      obtain ⟨b, p⟩ := entry
      obtain ⟨pre, suf, split, atOrBelow, later⟩ := locate found
      simp only
      cases edited : editItems edit p.items with
      | none =>
        simp only
        exact ⟨shape.sizes, shape.bounds⟩
      | some items =>
        simp only
        exact settle_sized shape split atOrBelow later rfl keyOk edited
  exact ⟨both.1, both.2, apply_ascending shape edit keyOk⟩

#print axioms apply_layout

end Sizes

section Short

/-- An edit removes at most one item. -/
theorem editItems_shrink (edit : IndexEdit) : ∀ (items result : List IndexItem),
    editItems edit items = some result → items.length ≤ result.length + 1
  | [], result, _ => by simp
  | y :: ys, result, edited => by
    simp only [editItems] at edited
    split at edited
    · obtain ⟨rest, restEdited, rfl⟩ := Option.map_eq_some_iff.mp edited
      have := editItems_shrink edit ys rest restEdited
      simp only [List.length_cons]
      omega
    · cases edit with
      | insert item => simp at edited
      | set item =>
        simp only at edited
        split at edited
        · simp at edited
        · simp only [Option.some.injEq] at edited
          subst edited
          simp only [List.length_cons]
          omega
      | erase key =>
        simp only [Option.some.injEq] at edited
        subst edited
        simp only [List.length_cons]
        omega
    · cases edit with
      | insert item | set item =>
        simp only [Option.some.injEq] at edited
        subst edited
        simp only [List.length_cons]
        omega
      | erase key => simp at edited

/-- A part under 512 items. -/
def Short (e : List KeyAtom × IndexPart) : Prop := e.2.items.length < 512

/-- `s` records the short parts of `l`: every part under 512 items has bound `s`, and `s` names
such a part. -/
def ShortOf (l : Entries IndexPart) (s : Option (List KeyAtom)) : Prop :=
  (∀ e ∈ l, Short e → s = some e.1) ∧ ∀ k, s = some k → ∃ q, (k, q) ∈ l ∧ Short (k, q)

theorem mem_skip {α : Type} {pre suf : List α} {x e : α} (member : e ∈ pre ++ suf) :
    e ∈ pre ++ x :: suf := by
  rcases List.mem_append.mp member with inside | inside
  · exact List.mem_append_left _ inside
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ inside)

theorem shortOf_none {l : Entries IndexPart} (free : ∀ e ∈ l, ¬ Short e) : ShortOf l none :=
  ⟨fun e member short => absurd short (free e member), fun _ bad => by simp at bad⟩

theorem shortOf_single {A B : Entries IndexPart} {k₀ : List KeyAtom} {q₀ : IndexPart}
    (free : ∀ e ∈ A ++ B, ¬ Short e) (short : Short (k₀, q₀)) :
    ShortOf (A ++ (k₀, q₀) :: B) (some k₀) := by
  refine ⟨fun e member eShort => ?_, fun k named => ⟨q₀, ?_, ?_⟩⟩
  · rcases List.mem_append.mp member with inside | inside
    · exact absurd eShort (free e (List.mem_append_left _ inside))
    · rcases List.mem_cons.mp inside with rfl | inside
      · rfl
      · exact absurd eShort (free e (List.mem_append_right _ inside))
  · have same : k₀ = k := Option.some.inj named
    subst same
    exact List.mem_append_right _ (List.mem_cons_self ..)
  · have same : k₀ = k := Option.some.inj named
    subst same
    exact short

theorem shortOf_insert {A B : Entries IndexPart} {x : List KeyAtom × IndexPart}
    {s : Option (List KeyAtom)} (old : ShortOf (A ++ B) s) (free : ¬ Short x) :
    ShortOf (A ++ x :: B) s := by
  refine ⟨fun e member eShort => old.1 e ?_ eShort, fun k named => ?_⟩
  · rcases List.mem_append.mp member with inside | inside
    · exact List.mem_append_left _ inside
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact absurd eShort free
      · exact List.mem_append_right _ inside
  · obtain ⟨q, member, short⟩ := old.2 k named
    exact ⟨q, mem_skip member, short⟩

theorem shortOf_drop {A B : Entries IndexPart} {x : List KeyAtom × IndexPart}
    {s : Option (List KeyAtom)} (old : ShortOf (A ++ x :: B) s) (other : s ≠ some x.1) :
    ShortOf (A ++ B) s := by
  refine ⟨fun e member eShort => old.1 e (mem_skip member) eShort, fun k named => ?_⟩
  obtain ⟨q, member, short⟩ := old.2 k named
  refine ⟨q, ?_, short⟩
  rcases List.mem_append.mp member with inside | inside
  · exact List.mem_append_left _ inside
  · rcases List.mem_cons.mp inside with same | inside
    · exact absurd (named.trans (congrArg (fun y => some y.1) same)) other
    · exact List.mem_append_right _ inside

theorem free_of_shortOf {l : Entries IndexPart} {k : List KeyAtom} (old : ShortOf l (some k))
    {e : List KeyAtom × IndexPart} (member : e ∈ l) (other : e.1 ≠ k) : ¬ Short e :=
  fun short => other (Option.some.inj (old.1 e member short)).symm

/-- In a strictly ascending list, the entries around `(b, p)` hold other keys. -/
theorem window_ne {β : Type} {pre suf : Entries β} {b : List KeyAtom} {p : β}
    (sorted : Ascending (pre ++ (b, p) :: suf)) {e : List KeyAtom × β}
    (member : e ∈ pre ++ suf) : e.1 ≠ b := by
  intro same
  rcases List.mem_append.mp member with inside | inside
  · have less : keyCompare e.1 b = .lt :=
      (List.pairwise_append.mp sorted).2.2 e inside (b, p) (List.mem_cons_self ..)
    rw [same, ReflCmp.compare_self (cmp := keyCompare)] at less
    cases less
  · have less : keyCompare b e.1 = .lt :=
      (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 e inside
    rw [same, ReflCmp.compare_self (cmp := keyCompare)] at less
    cases less

theorem part_unique {β : Type} {t : TreeMap (List KeyAtom) β keyCompare} {k : List KeyAtom}
    {v w : β} (first : (k, v) ∈ t.toList) (second : (k, w) ∈ t.toList) : v = w := by
  rw [mem_toList] at first second
  rw [first] at second
  exact Option.some.inj second

/-- Dropping the edited part from the record: its own bound leaves, every other short part stays
recorded. -/
theorem shortOf_window {pre suf : Entries IndexPart} {b : List KeyAtom} {p : IndexPart}
    {s : Option (List KeyAtom)} (sorted : Ascending (pre ++ (b, p) :: suf))
    (old : ShortOf (pre ++ (b, p) :: suf) s) {s₀ : Option (List KeyAtom)}
    (rest : (if s = some b then none else s) = s₀) : ShortOf (pre ++ suf) s₀ := by
  split at rest
  · rename_i own
    subst rest
    apply shortOf_none
    intro e member eShort
    have named := old.1 e (mem_skip member) eShort
    rw [own] at named
    exact window_ne sorted member (Option.some.inj named).symm
  · rename_i other
    subst rest
    exact shortOf_drop old other

/-- Settling keeps the short record exact: every part under 512 items is the one `short` names
(every branch). -/
theorem settle_short {c : IndexChunks} (shape : Layout c)
    (record : ShortOf c.parts.toList c.short) {pre suf : Entries IndexPart}
    {b k : List KeyAtom} {p : IndexPart} (split : c.parts.toList = pre ++ (b, p) :: suf)
    (atOrBelow : keyCompare b k ≠ .gt) (later : ∀ e ∈ suf, keyCompare e.1 k = .gt)
    {edit : IndexEdit} (keyIs : edit.key = k)
    (keyOk : ∀ item, (edit = .insert item ∨ edit = .set item) → indexKey item = edit.key)
    {items : List IndexItem} (edited : editItems edit p.items = some items) :
    ShortOf (c.settle (c.parts.erase b) b items).parts.toList
      (c.settle (c.parts.erase b) b items).short := by
  have sorted : Ascending (pre ++ (b, p) :: suf) := split ▸ toList_sorted c.parts
  have erasedIs := erased_toList split
  have sorted' : Ascending (pre ++ suf) := erasedIs ▸ toList_sorted (c.parts.erase b)
  rw [split] at record
  obtain ⟨-, -, -, -, preSized, sufSized, pSized⟩ := window_facts shape split
  have grown := editItems_length edit p.items items edited
  have shrunk := editItems_shrink edit p.items items edited
  have pLen : p.items.length ≤ 1024 := pSized.2
  have nextIs := erased_next split
  have prevIs := erased_previous split
  unfold IndexChunks.settle
  rw [nextIs, prevIs]
  generalize hs : (if c.short = some b then none else c.short) = short₀
  have window := shortOf_window sorted record hs
  by_cases empty : items = []
  · subst empty
    have own : c.short = some b :=
      record.1 (b, p) (List.mem_append_right _ (List.mem_cons_self ..))
        (show p.items.length < 512 by simp only [List.length_nil] at shrunk; omega)
    have none₀ : short₀ = none := by rw [← hs, own]; simp
    subst none₀
    simp only [List.isEmpty_nil, ↓reduceIte]
    by_cases nilB : b = []
    · have nilPre := (bound_nil_iff shape split).mp nilB
      subst nilB
      subst nilPre
      cases suf with
      | nil =>
        simp only [List.isEmpty_nil, List.head?_nil]
        rw [drop_toList split]
        exact window
      | cons e suf₂ =>
        obtain ⟨next, q⟩ := e
        simp only [List.isEmpty_nil, List.head?_cons]
        rw [rekey_toList (by simpa using split)]
        split
        · rename_i bad
          simp at bad
        · apply shortOf_none
          intro e member eShort
          rcases List.mem_cons.mp member with rfl | inside
          · have bad := window.1 (next, q) (List.mem_cons_self ..) eShort
            simp at bad
          · have bad := window.1 e (List.mem_cons_of_mem _ inside) eShort
            simp at bad
    · have notEmpty : b.isEmpty = false := by simpa [List.isEmpty_iff] using nilB
      simp only [notEmpty]
      rw [drop_toList split]
      exact window
  · have notEmpty : items.isEmpty = false := by simpa [List.isEmpty_iff] using empty
    simp only [notEmpty, Bool.false_eq_true, ↓reduceIte]
    by_cases big : 1024 < items.length
    · simp only [big, ↓reduceIte]
      rw [split_toList shape split atOrBelow later keyIs keyOk edited big _ _]
      have leftLen : (items.take 512).length = 512 := by rw [List.length_take]; omega
      have rightLen : (items.drop 512).length = 513 := by rw [List.length_drop]; omega
      refine shortOf_insert (shortOf_insert window ?_) ?_
      all_goals (simp only [Short]; omega)
    · simp only [big, ↓reduceIte]
      have itemsLen : items.length ≤ 1024 := by omega
      by_cases mid : 512 ≤ items.length
      · simp only [mid, ↓reduceIte]
        rw [keep_toList shape split atOrBelow later keyIs edited empty _]
        refine shortOf_insert window ?_
        simp only [Short]; omega
      · simp only [mid, ↓reduceIte]
        cases short₀ with
        | none =>
          simp only
          rw [keep_toList shape split atOrBelow later keyIs edited empty _]
          refine shortOf_single (fun e member eShort => ?_) (by simp only [Short]; omega)
          have bad := window.1 e member eShort
          simp at bad
        | some other =>
          simp only
          cases suf with
          | cons e suf₂ =>
            obtain ⟨next, q⟩ := e
            simp only [List.head?_cons]
            have qSized := sufSized (next, q) (List.mem_cons_self ..)
            have qLen : q.items.length ≤ 1024 := qSized.2
            by_cases fits : items.length + q.items.length ≤ 1024
            · simp only [fits, ↓reduceIte]
              rw [mergeNext_toList shape split atOrBelow later keyIs edited empty _]
              have restFree : other = next → ∀ e ∈ pre ++ suf₂, ¬ Short e := by
                intro same e member eShort
                have named := window.1 e (mem_skip member) eShort
                exact window_ne sorted' member (by rw [← same]; exact (Option.some.inj named).symm)
              split
              · rename_i same
                split
                · rename_i small
                  exact shortOf_single (restFree same) small
                · rename_i large
                  apply shortOf_none
                  intro e member eShort
                  rcases List.mem_append.mp member with inside | inside
                  · exact restFree same e (List.mem_append_left _ inside) eShort
                  · rcases List.mem_cons.mp inside with rfl | inside
                    · exact large eShort
                    · exact restFree same e (List.mem_append_right _ inside) eShort
              · rename_i other'
                have dropped := shortOf_drop (A := pre) (B := suf₂) window
                  (fun eq => other' (Option.some.inj eq))
                have qFree := free_of_shortOf window (List.mem_append_right _
                  (List.mem_cons_self ..)) (fun eq => other' eq.symm)
                refine shortOf_insert dropped ?_
                simp only [Short] at qFree ⊢
                rw [List.length_append]
                omega
            · simp only [fits, ↓reduceIte]
              have movedLt : 512 - items.length < q.items.length := by omega
              rw [borrowNext_toList shape split atOrBelow later keyIs edited empty
                (m := 512 - items.length) movedLt _ _]
              have notNext : other ≠ next := by
                intro same
                obtain ⟨q', member, short⟩ := window.2 other rfl
                rw [same] at member
                have qIn : (next, q) ∈ (c.parts.erase b).toList := by rw [erasedIs]; simp
                have q'In : (next, q') ∈ (c.parts.erase b).toList := by
                  rw [erasedIs]; exact member
                have qSame := part_unique q'In qIn
                subst qSame
                have : q'.items.length < 512 := short
                omega
              have dropped := shortOf_drop (A := pre) (B := suf₂) window
                (fun eq => notNext (Option.some.inj eq))
              have ownLen : (items ++ q.items.take (512 - items.length)).length = 512 := by
                rw [List.length_append, List.length_take]; omega
              have keptLen : (q.items.drop (512 - items.length)).length =
                  q.items.length - (512 - items.length) := List.length_drop ..
              refine shortOf_insert (shortOf_insert dropped ?_) ?_
              all_goals (simp only [Short]; omega)
          | nil =>
            simp only [List.head?_nil]
            cases lastIs : pre.getLast? with
            | none =>
              have nilPre : pre = [] := List.getLast?_eq_none_iff.mp lastIs
              subst nilPre
              simp only
              rw [keep_toList shape split atOrBelow later keyIs edited empty _]
              exact shortOf_single (fun e member => by simp at member)
                (by simp only [Short]; omega)
            | some e =>
              obtain ⟨prev, q⟩ := e
              obtain ⟨pre₂, rfl⟩ := List.getLast?_eq_some_iff.mp lastIs
              have split₂ : c.parts.toList = (pre₂ ++ [(prev, q)]) ++ [(b, p)] := by
                simpa using split
              have qSized := preSized (prev, q)
                (List.mem_append_right _ (List.mem_singleton_self _))
              have qLen : q.items.length ≤ 1024 := qSized.2
              rw [List.append_nil] at window sorted'
              simp only
              have restFree : other = prev → ∀ e ∈ pre₂ ++ [], ¬ Short e := by
                intro same e member eShort
                have named := window.1 e (mem_skip member) eShort
                exact window_ne sorted' member (by rw [← same]; exact (Option.some.inj named).symm)
              by_cases fits : q.items.length + items.length ≤ 1024
              · simp only [fits, ↓reduceIte]
                rw [mergePrev_toList split₂ _]
                split
                · rename_i same
                  split
                  · rename_i small
                    exact shortOf_single (A := pre₂) (B := []) (restFree same) small
                  · rename_i large
                    apply shortOf_none
                    intro e member eShort
                    rcases List.mem_append.mp member with inside | inside
                    · exact restFree same e (List.mem_append_left _ inside) eShort
                    · rcases List.mem_singleton.mp inside with rfl
                      exact large eShort
                · rename_i other'
                  have dropped := shortOf_drop (A := pre₂) (B := []) window
                    (fun eq => other' (Option.some.inj eq))
                  have qFree := free_of_shortOf window (List.mem_append_right _
                    (List.mem_singleton_self _)) (fun eq => other' eq.symm)
                  refine shortOf_insert dropped ?_
                  simp only [Short] at qFree ⊢
                  rw [List.length_append]
                  omega
              · simp only [fits, ↓reduceIte]
                generalize keepIs : q.items.length - (512 - items.length) = keep
                have keepPos : 0 < keep := by omega
                have keepLt : keep < q.items.length := by omega
                rw [borrowPrev_toList shape split₂ keepPos keepLt items _ _]
                have notPrev : other ≠ prev := by
                  intro same
                  obtain ⟨q', member, short⟩ := window.2 other rfl
                  rw [same] at member
                  have qIn : (prev, q) ∈ (c.parts.erase b).toList := by rw [erasedIs]; simp
                  have q'In : (prev, q') ∈ (c.parts.erase b).toList := by
                    rw [erasedIs, List.append_nil]; exact member
                  have qSame := part_unique q'In qIn
                  subst qSame
                  have : q'.items.length < 512 := short
                  omega
                have dropped := shortOf_drop (A := pre₂) (B := []) window
                  (fun eq => notPrev (Option.some.inj eq))
                have takeLen : (q.items.take keep).length = keep := by
                  rw [List.length_take]; omega
                have mineLen : (q.items.drop keep ++ items).length = 512 := by
                  rw [List.length_append, List.length_drop]; omega
                refine shortOf_insert (shortOf_insert dropped ?_) ?_
                all_goals (simp only [Short]; omega)

/-- An edit keeps the short record exact. -/
theorem apply_short {c : IndexChunks} (shape : Layout c)
    (record : ShortOf c.parts.toList c.short) (edit : IndexEdit)
    (keyOk : ∀ item, (edit = .insert item ∨ edit = .set item) → indexKey item = edit.key) :
    ShortOf (c.apply edit).parts.toList (c.apply edit).short := by
  unfold IndexChunks.apply
  cases found : c.parts.getEntryLE? edit.key with
  | none =>
    have empty := empty_of_none shape found
    cases edit with
    | insert item | set item =>
      simp only
      rw [insert_between (pre := []) (suf := []) (by simpa using empty) (by simp) (by simp)]
      exact shortOf_single (A := []) (B := []) (fun e member => by simp at member)
        (by simp [Short])
    | erase key =>
      simp only
      exact record
  | some entry =>
    obtain ⟨b, p⟩ := entry
    obtain ⟨pre, suf, split, atOrBelow, later⟩ := locate found
    simp only
    cases edited : editItems edit p.items with
    | none =>
      simp only
      exact record
    | some items =>
      simp only
      exact settle_short shape record split atOrBelow later rfl keyOk edited

theorem eq_of_length_le_one {α : Type} {l : List α} (small : l.length ≤ 1) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  cases l with
  | nil => simp at ha
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      rw [ha, hb]
    | cons y rest =>
      simp only [List.length_cons] at small
      omega

/-- A sorted list's short record allows at most one short part (E-A56 P23 occupancy). -/
theorem short_count {l : Entries IndexPart} {s : Option (List KeyAtom)} (sorted : Ascending l)
    (record : ShortOf l s) : (l.filter fun e => decide (e.2.items.length < 512)).length ≤ 1 := by
  have fs : Ascending (l.filter fun e => decide (e.2.items.length < 512)) := sorted.filter _
  have shorts : ∀ e ∈ l.filter (fun e => decide (e.2.items.length < 512)), s = some e.1 := by
    intro e member
    obtain ⟨inside, short⟩ := List.mem_filter.mp member
    exact record.1 e inside (show e.2.items.length < 512 from of_decide_eq_true short)
  generalize l.filter (fun e => decide (e.2.items.length < 512)) = f at fs shorts ⊢
  cases f with
  | nil => simp
  | cons x rest =>
    cases rest with
    | nil => simp
    | cons y rest =>
      exfalso
      have same : x.1 = y.1 :=
        Option.some.inj ((shorts x (by simp)).symm.trans (shorts y (by simp)))
      have less : keyCompare x.1 y.1 = .lt := (List.pairwise_cons.mp fs).1 y (by simp)
      rw [same, ReflCmp.compare_self (cmp := keyCompare)] at less
      cases less

theorem short_of_find {l : Entries IndexPart} {e : List KeyAtom × IndexPart}
    (found : l.find? (fun e => decide (e.2.items.length < 512)) = some e) : e ∈ l ∧ Short e := by
  refine ⟨List.mem_of_find?_eq_some found, ?_⟩
  have short := List.find?_some found
  show e.2.items.length < 512
  exact of_decide_eq_true short

theorem short_find {l : Entries IndexPart} {s : Option (List KeyAtom)} (record : ShortOf l s) :
    s = (l.find? fun e => decide (e.2.items.length < 512)).map Prod.fst := by
  cases found : l.find? (fun e => decide (e.2.items.length < 512)) with
  | none =>
    rw [List.find?_eq_none] at found
    cases s with
    | none => rfl
    | some k =>
      obtain ⟨q, member, short⟩ := record.2 k rfl
      exact absurd (decide_eq_true (show (k, q).2.items.length < 512 from short))
        (found (k, q) member)
  | some e =>
    obtain ⟨member, short⟩ := short_of_find found
    exact record.1 e member short

/-- `Shape` = `Layout` + an exact short record. -/
theorem shape_of_layout {c : IndexChunks} (layout : Layout c)
    (record : ShortOf c.parts.toList c.short) : Shape c :=
  ⟨layout.sizes, short_count (toList_sorted c.parts) record, short_find record, layout.bounds,
    layout.ascending, fun x _ => indexKey_ne_nil x⟩

theorem shortOf_of_shape {c : IndexChunks} (shape : Shape c) : ShortOf c.parts.toList c.short := by
  refine ⟨fun e member eShort => ?_, fun k named => ?_⟩
  · have shortIs := shape.short
    cases found : c.parts.toList.find? (fun e => decide (e.2.items.length < 512)) with
    | none =>
      rw [List.find?_eq_none] at found
      exact absurd (decide_eq_true (show e.2.items.length < 512 from eShort)) (found e member)
    | some e' =>
      rw [found] at shortIs
      obtain ⟨member', short'⟩ := short_of_find found
      have same : e' = e := eq_of_length_le_one shape.occupancy
        (List.mem_filter.mpr ⟨member', decide_eq_true (show e'.2.items.length < 512 from short')⟩)
        (List.mem_filter.mpr ⟨member, decide_eq_true (show e.2.items.length < 512 from eShort)⟩)
      exact shortIs.trans (by subst same; rfl)
  · have shortIs := shape.short
    rw [named] at shortIs
    cases found : c.parts.toList.find? (fun e => decide (e.2.items.length < 512)) with
    | none =>
      rw [found] at shortIs
      simp at shortIs
    | some e' =>
      rw [found] at shortIs
      have keyIs : k = e'.1 := Option.some.inj shortIs
      subst keyIs
      obtain ⟨member, short⟩ := short_of_find found
      exact ⟨e'.2, member, short⟩

/-- SW-K2 partition half: an edit keeps a sidecar's full shape (1–1,024 items per part, at most
one under 512 and recorded in `short` (E-A56 P23), canonical bounds, ascending projection). -/
theorem apply_shape {c : IndexChunks} (shape : Shape c) (edit : IndexEdit)
    (keyOk : ∀ item, (edit = .insert item ∨ edit = .set item) → indexKey item = edit.key) :
    Shape (c.apply edit) :=
  shape_of_layout (apply_layout (layout_of_shape shape) edit keyOk)
    (apply_short (layout_of_shape shape) (shortOf_of_shape shape) edit keyOk)

#print axioms apply_shape

end Short

end FvapiProof.Store.K2Parts
