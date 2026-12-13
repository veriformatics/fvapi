import FvaRecheck.Records

/-! `classifyWhy`'s status = `classify`'s: the runner reports the proven classification, with the
rule that gave it beside. -/

namespace FvaRecheck

theorem firstMatch_map (re : Search) (o : Obs) (n : Nat) (rules : List Rule) (i : Nat) :
    (firstMatch re o n rules i).map (·.2) = rules.find? (·.matches re o n) := by
  induction rules generalizing i with
  | nil => rfl
  | cons r rs ih =>
    simp only [firstMatch, List.find?_cons]
    cases h : r.matches re o n <;> simp [ih]

theorem classifyWhy_fst (re : Search) (rules : List Rule) (o : Obs) :
    (classifyWhy re rules o).1 = classify re rules o := by
  obtain ⟨e, out, err⟩ := o
  cases e with
  | exited n =>
    simp only [classifyWhy, classify]
    split
    · rfl
    · have hm := firstMatch_map re ⟨.exited n, out, err⟩ n rules 0
      cases h : firstMatch re ⟨.exited n, out, err⟩ n rules 0 with
      | none => rw [h] at hm; simp at hm; simp [← hm]
      | some p => rw [h] at hm; simp at hm; simp [← hm]
  | timedOut => rfl
  | setup _ => rfl
  | protocol _ => rfl

end FvaRecheck
