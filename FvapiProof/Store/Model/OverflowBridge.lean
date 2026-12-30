import FvapiProof.Store.Model.GuardSelect

open private Fvapi.Store.overflowing from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

theorem overflowFieldsNone (state : State) :
    (∀ field, ¬ OverflowField state field) ↔
      (∀ pair ∈ counterPairs state, pair.2 ≤ maxNumber) ∧
      ∀ row ∈ state.revisions, row.revision ≤ maxNumber ∧ row.count ≤ maxNumber ∧
        row.attempts.length ≤ maxNumber ∧ attemptCount row.attempts ≤ maxNumber ∧
        ∀ attempt ∈ row.attempts, attempt.version ≤ maxNumber := by
  constructor
  · intro none
    refine ⟨?_, ?_⟩
    · intro pair member
      exact Nat.le_of_not_gt fun large => none pair.1 (Or.inl ⟨pair.2, member, large⟩)
    · intro row member
      have bound (name : String) (value : Nat)
          (witness : maxNumber < value → OverflowField state name) : value ≤ maxNumber :=
        Nat.le_of_not_gt fun large => none name (witness large)
      refine ⟨bound "row_revision" row.revision ?_, bound "miss_count" row.count ?_,
        bound "attempt_event" row.attempts.length ?_,
        bound "attempt_number" (attemptCount row.attempts) ?_, ?_⟩
      · intro large
        exact Or.inr ⟨row, member, Or.inl ⟨rfl, large⟩⟩
      · intro large
        exact Or.inr ⟨row, member, Or.inr (Or.inl ⟨rfl, large⟩)⟩
      · intro large
        exact Or.inr ⟨row, member, Or.inr (Or.inr (Or.inl ⟨rfl, large⟩))⟩
      · intro large
        exact Or.inr ⟨row, member, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, large⟩)))⟩
      · intro attempt attemptMember
        apply bound "attempt_version" attempt.version
        intro large
        exact Or.inr ⟨row, member,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨attempt, attemptMember, rfl, large⟩)))⟩
  · rintro ⟨counters, rows⟩ field (counter | row)
    · obtain ⟨value, member, large⟩ := counter
      exact Nat.not_lt_of_ge (counters (field, value) member) large
    · obtain ⟨row, member, revision | count | events | number | version⟩ := row
      · exact Nat.not_lt_of_ge (rows row member).1 revision.2
      · exact Nat.not_lt_of_ge (rows row member).2.1 count.2
      · exact Nat.not_lt_of_ge (rows row member).2.2.1 events.2
      · exact Nat.not_lt_of_ge (rows row member).2.2.2.1 number.2
      · obtain ⟨attempt, attemptMember, _, large⟩ := version
        exact Nat.not_lt_of_ge ((rows row member).2.2.2.2 attempt attemptMember) large

theorem overflowingNoneFrom (state : State) (command : Command) :
    Fvapi.Store.overflowing (fromState state) (fromCommand command) = none ↔
      (∀ field, ¬ OverflowField state field) ∧
        (∀ admission, command = .admit admission → admission.expected ≠ maxNumber) := by
  rw [overflowFieldsNone]
  -- The runtime captures pre-map state expressions inside its Decidable arguments.
  cases command <;>
    simp +instances [Fvapi.Store.overflowing, fromCommand, Fvapi.Store.counterPairs, counterPairs,
      fromState, fromCounters, fromRow, fromAdmission, fromAttempt,
      FvapiProof.Store.TierB.attemptCount_listMeaning, attemptCount, List.map_map,
      Function.comp_def,
      List.find?_eq_none, imp_and, forall_and, Fvapi.Store.maxNumber, maxNumber]
  all_goals dsimp +instances [Fvapi.Store.maxNumber, fromState, fromCounters, fromRow, fromAttempt]
  all_goals simp only [decide_eq_false_iff_not, Nat.not_lt, and_assoc]
  all_goals try rfl
  all_goals grind

end FvapiProof.Store.Model
