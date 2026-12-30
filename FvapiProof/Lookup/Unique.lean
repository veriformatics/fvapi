import FvapiSpec.Lookup

/-! The order of a lookup's entries leaves one list (`FvapiSpec.Lookup.Ranked`). -/
namespace FvapiProof.Lookup

open FvapiSpec.Store FvapiSpec.Lookup

theorem pairwise_unique {α : Type} {R : α → α → Prop} : ∀ {a b : List α},
    (∀ x y, R x y → ¬ R y x) → a.Pairwise R → b.Pairwise R → (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], b, _, _, _, same => by
    cases b with
    | nil => rfl
    | cons y ys => exact absurd ((same y).mpr List.mem_cons_self) List.not_mem_nil
  | x :: xs, b, apart, left, right, same => by
    cases b with
    | nil => exact absurd ((same x).mp List.mem_cons_self) List.not_mem_nil
    | cons y ys =>
      rw [List.pairwise_cons] at left right
      have head : x = y := by
        rcases List.mem_cons.mp ((same x).mp List.mem_cons_self) with is | behind
        · exact is
        · rcases List.mem_cons.mp ((same y).mpr List.mem_cons_self) with is | behind'
          · exact is.symm
          · exact absurd (left.1 y behind') (apart _ _ (right.1 x behind))
      subst head
      refine congrArg _ (pairwise_unique apart left.2 right.2 fun z => ⟨fun member => ?_,
        fun member => ?_⟩)
      · rcases List.mem_cons.mp ((same z).mp (List.mem_cons_of_mem _ member)) with is | behind
        · subst is
          exact absurd (left.1 z member) (apart _ _ (left.1 z member))
        · exact behind
      · rcases List.mem_cons.mp ((same z).mpr (List.mem_cons_of_mem _ member)) with is | behind
        · subst is
          exact absurd (right.1 z member) (apart _ _ (right.1 z member))
        · exact behind

section Layers

variable {all : Entry → Prop}

theorem left_le {entry : Entry} : ∀ {n m : Nat}, m ≤ n → Left all n entry → Left all m entry
  | 0, m, le, left => by rw [Nat.le_zero.mp le]; exact left
  | n + 1, m, le, left => by
    rcases Nat.lt_or_eq_of_le le with less | rfl
    · exact left_le (Nat.le_of_lt_succ less) left.1
    · exact left

theorem layer_unique {i j : Nat} {entry : Entry} (one : InLayer all i entry)
    (two : InLayer all j entry) : i = j := by
  rcases Nat.lt_trichotomy i j with less | same | less
  · exact absurd (left_le less two.1) one.2
  · exact same
  · exact absurd (left_le less one.1) two.2

theorem before_asymm {a b : Entry} (one : Before all a b) : ¬ Before all b a := by
  rintro ⟨i, j, first, second, order⟩
  obtain ⟨i', j', first', second', order'⟩ := one
  obtain rfl := layer_unique first second'
  obtain rfl := layer_unique second first'
  rcases order with less | ⟨same, order⟩ <;> rcases order' with less' | ⟨same', order'⟩
  · omega
  · omega
  · omega
  · rcases order with less | ⟨even, less⟩ <;> rcases order' with less' | ⟨even', less'⟩
    · omega
    · omega
    · omega
    · exact String.lt_asymm less less'

end Layers

theorem ranked_unique {state : State} {keys : Keys} {one two : List EntryId}
    (first : Ranked state keys one) (second : Ranked state keys two) : one = two := by
  obtain ⟨entries, rfl, members, sorted⟩ := first
  obtain ⟨others, rfl, members', sorted'⟩ := second
  rw [pairwise_unique (fun _ _ => before_asymm) sorted sorted'
    fun entry => (members entry).trans (members' entry).symm]

end FvapiProof.Lookup
