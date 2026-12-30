import FvapiRef.Store.CostTree
import FvapiProof.Store.TreeHeight
import FvapiProof.Store.CostBound

/-! E-A40 factory slice (iv): the insert twin computes `insert!` — Std's `insert_eq_insert!` makes
it `TreeMap.insert` — and its node count stays within `insertBound` of the map's size (each level
≤ 2 nodes, the leaf 1, height ≤ `heightBound`). -/

namespace FvapiProof.Store.CostTree

open Std.DTreeMap.Internal Fvapi.Store.Cost
open FvapiProof.Store.TreeHeight FvapiProof.Store.CostBound

universe u v

variable {α : Type u} {β : α → Type v}

theorem insertTwin_fst [Ord α] (k : α) (v : β k) :
    ∀ t : Impl α β, (insertTwin k v t).1 = t.insert! k v
  | .leaf => rfl
  | .inner sz k' v' l r => by
    have hl := insertTwin_fst k v l
    have hr := insertTwin_fst k v r
    cases h : compare k k' <;> simp [insertTwin, Impl.insert!, h, hl, hr]

theorem balanceLNodes_le (l r : Impl α β) : balanceLNodes l r ≤ 2 := by
  unfold balanceLNodes
  split <;> (try split) <;> omega

theorem balanceRNodes_le (l r : Impl α β) : balanceRNodes l r ≤ 2 := by
  unfold balanceRNodes
  split <;> (try split) <;> omega

theorem insertTwin_snd_le [Ord α] (k : α) (v : β k) :
    ∀ t : Impl α β, (insertTwin k v t).2 ≤ 2 * height t + 1
  | .leaf => by simp [insertTwin, height]
  | .inner sz k' v' l r => by
    have hl := insertTwin_snd_le k v l
    have hr := insertTwin_snd_le k v r
    have bl := balanceLNodes_le (insertTwin k v l).1 r
    have br := balanceRNodes_le l (insertTwin k v r).1
    cases h : compare k k' <;> simp only [insertTwin, height, h] <;> omega

theorem insert_le_bound [Ord α] (k : α) (v : β k) {t : Impl α β} (hb : t.Balanced) :
    times (insertTwin k v t).2 treeNode ≤ insertBound t.size :=
  times_le_times (by have := insertTwin_snd_le k v t; have := height_le hb; omega) treeNode

/-- The store's maps: `TreeMap.insert` is the twin's tree, and its node charge stays within
`insertBound` of the map's size. -/
theorem treeMap_insert {γ : Type v} {cmp : α → α → Ordering} (m : Std.TreeMap α γ cmp) (k : α)
    (x : γ) :
    (@insertTwin α (fun _ => γ) ⟨cmp⟩ k x m.inner.inner).1 = (m.insert k x).inner.inner ∧
      times (@insertTwin α (fun _ => γ) ⟨cmp⟩ k x m.inner.inner).2 treeNode ≤
        insertBound m.size := by
  letI : Ord α := ⟨cmp⟩
  exact ⟨(insertTwin_fst k x _).trans (Impl.insert_eq_insert! (h := m.inner.wf.balanced)).symm,
    insert_le_bound k x m.inner.wf.balanced⟩

end FvapiProof.Store.CostTree
