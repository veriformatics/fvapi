import Fvapi.Store.IndexParts
import FvapiProof.Store.StartupViewsComplete

/-! Store walks SW-K2 (K2.1): the sidecar's ordered maps over `keyCompare` = a lawful total order
(`atomCompare` lawful ⇒ `List.compareLex` lawful), and the ordered lookups the edits use read the
sorted `toList` (Std's internal `findRev?`/`find?` characterizations, ordered by `WF`). -/
namespace FvapiProof.Store.K2Tree

open Fvapi.Store Std

instance : OrientedCmp atomCompare where
  eq_swap {a b} := by
    cases a <;> cases b <;> first
      | rfl
      | exact OrientedCmp.eq_swap (cmp := (compare : String → String → Ordering))
      | exact OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))

instance : TransCmp atomCompare where
  isLE_trans {a b c} first second := by
    cases a <;> cases b <;> cases c <;>
      first
      | exact TransCmp.isLE_trans (cmp := (compare : String → String → Ordering)) first second
      | exact TransCmp.isLE_trans (cmp := (compare : Nat → Nat → Ordering)) first second
      | rfl
      | (simp only [atomCompare, Ordering.isLE] at first second; done)
      | (exfalso; simp only [atomCompare, Ordering.isLE, Bool.false_eq_true] at first second)

instance : LawfulEqCmp atomCompare where
  compare_self {a} := by
    cases a <;> first
      | rfl
      | exact ReflCmp.compare_self (cmp := (compare : String → String → Ordering))
      | exact ReflCmp.compare_self (cmp := (compare : Nat → Nat → Ordering))
  eq_of_compare {a b} same := by
    cases a <;> cases b <;> first
      | rfl
      | (exfalso; exact Ordering.noConfusion same)
      | (congr 1; exact LawfulEqCmp.eq_of_compare (cmp := (compare : String → String → Ordering))
          same)
      | (congr 1; exact LawfulEqCmp.eq_of_compare (cmp := (compare : Nat → Nat → Ordering)) same)

example : TransCmp keyCompare := inferInstance
example : LawfulEqCmp keyCompare := inferInstance

open Std.DTreeMap.Internal in
/-- The sidecar's ordered lookup = the last `toList` entry at or below the key. -/
theorem getEntryLE?_eq_findRev {β : Type} (t : TreeMap (List KeyAtom) β keyCompare)
    (k : List KeyAtom) :
    t.getEntryLE? k = t.toList.findRev? (fun e => (keyCompare e.1 k).isLE) := by
  letI : Ord (List KeyAtom) := ⟨keyCompare⟩
  haveI : TransOrd (List KeyAtom) := inferInstanceAs (TransCmp keyCompare)
  have ordered : t.inner.inner.Ordered := t.inner.wf.ordered
  change Impl.Const.getEntryLE? k t.inner.inner = (Impl.Const.toList t.inner.inner).findRev? _
  rw [Impl.Const.getEntryLE?_eq_map, Impl.getEntryLE?_eq_findRev? ordered,
    Impl.Const.toList_eq_toListModel_map, List.findRev?_eq_find?_reverse,
    List.findRev?_eq_find?_reverse, ← List.map_reverse, List.find?_map]
  rfl

open Std.DTreeMap.Internal in
/-- The first `toList` entry above the key. -/
theorem getEntryGT?_eq_find {β : Type} (t : TreeMap (List KeyAtom) β keyCompare)
    (k : List KeyAtom) :
    t.getEntryGT? k = t.toList.find? (fun e => (keyCompare e.1 k).isGT) := by
  letI : Ord (List KeyAtom) := ⟨keyCompare⟩
  haveI : TransOrd (List KeyAtom) := inferInstanceAs (TransCmp keyCompare)
  have ordered : t.inner.inner.Ordered := t.inner.wf.ordered
  change Impl.Const.getEntryGT? k t.inner.inner = (Impl.Const.toList t.inner.inner).find? _
  rw [Impl.Const.getEntryGT?_eq_map, Impl.getEntryGT?_eq_find? ordered,
    Impl.Const.toList_eq_toListModel_map, List.find?_map]
  rfl

open Std.DTreeMap.Internal in
/-- The last `toList` entry below the key. -/
theorem getEntryLT?_eq_findRev {β : Type} (t : TreeMap (List KeyAtom) β keyCompare)
    (k : List KeyAtom) :
    t.getEntryLT? k = t.toList.findRev? (fun e => (keyCompare e.1 k).isLT) := by
  letI : Ord (List KeyAtom) := ⟨keyCompare⟩
  haveI : TransOrd (List KeyAtom) := inferInstanceAs (TransCmp keyCompare)
  have ordered : t.inner.inner.Ordered := t.inner.wf.ordered
  change Impl.Const.getEntryLT? k t.inner.inner = (Impl.Const.toList t.inner.inner).findRev? _
  rw [Impl.Const.getEntryLT?_eq_map, Impl.getEntryLT?_eq_findRev? ordered,
    Impl.Const.toList_eq_toListModel_map, List.findRev?_eq_find?_reverse,
    List.findRev?_eq_find?_reverse, ← List.map_reverse, List.find?_map]
  rfl

/-- `toList` is strictly ascending by key. -/
theorem toList_sorted {β : Type} (t : TreeMap (List KeyAtom) β keyCompare) :
    t.toList.Pairwise (fun a b => keyCompare a.1 b.1 = .lt) :=
  TreeMap.ordered_keys_toList

theorem keyLt_irrefl (k : List KeyAtom) : ¬ keyCompare k k = .lt := by
  rw [ReflCmp.compare_self (cmp := keyCompare)]
  decide

theorem keyLt_asymm {a b : List KeyAtom} (less : keyCompare a b = .lt) :
    ¬ keyCompare b a = .lt := by
  rw [OrientedCmp.eq_swap (cmp := keyCompare), less]
  decide

/-- Two key-ascending entry lists with the same members are equal. -/
theorem entries_unique {β : Type} {xs ys : List (List KeyAtom × β)}
    (sortedXs : xs.Pairwise (fun a b => keyCompare a.1 b.1 = .lt))
    (sortedYs : ys.Pairwise (fun a b => keyCompare a.1 b.1 = .lt))
    (same : ∀ e, e ∈ xs ↔ e ∈ ys) : xs = ys :=
  FvapiProof.Store.StartupViewsComplete.sorted_unique (fun a b => keyCompare a.1 b.1 = .lt)
    (fun a => keyLt_irrefl a.1) keyLt_asymm sortedXs sortedYs same

theorem mem_toList {β : Type} (t : TreeMap (List KeyAtom) β keyCompare) (k : List KeyAtom)
    (v : β) : (k, v) ∈ t.toList ↔ t[k]? = some v :=
  TreeMap.mem_toList_iff_getElem?_eq_some

/-- `erase` = the sorted entries without the key. -/
theorem toList_erase {β : Type} (t : TreeMap (List KeyAtom) β keyCompare) (k : List KeyAtom) :
    (t.erase k).toList = t.toList.filter fun e => keyCompare k e.1 != .eq := by
  apply entries_unique (toList_sorted _) ((toList_sorted t).filter _)
  rintro ⟨a, v⟩
  rw [mem_toList, TreeMap.getElem?_erase, List.mem_filter, mem_toList]
  by_cases same : keyCompare k a = .eq
  · simp [same]
  · simp [same]

end FvapiProof.Store.K2Tree
