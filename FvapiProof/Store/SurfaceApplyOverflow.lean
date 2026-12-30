import FvapiProof.Store.SurfaceAccepted

open private Fvapi.Store.overflowing from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

private def overflowNames : List String :=
  ["operation", "request", "answer", "change", "catalog", "entry_revision", "row_revision",
    "miss_count", "attempt_event", "attempt_number", "attempt_version"]

private def overflowChecks (state : State) (command : Command) : List (String × Bool) :=
  (counterPairs state).map (fun pair => (pair.1, decide (maxNumber < pair.2))) ++
    [("entry_revision", match command with
      | .admit request => request.expected == maxNumber | _ => false),
     ("row_revision", state.revisions.any (fun row => maxNumber < row.revision)),
     ("miss_count", state.revisions.any (fun row => maxNumber < row.count)),
     ("attempt_event", state.revisions.any (fun row => maxNumber < row.attempts.length)),
     ("attempt_number", state.revisions.any (fun row => maxNumber < attemptCount row.attempts)),
     ("attempt_version", state.revisions.any (fun row =>
       row.attempts.any (fun attempt => maxNumber < attempt.version)))]

/-- Projection of independent overflow causes, including C11b's reserved entry successor. -/
def OverflowCandidate (state : State) (command : Command) (field : String) : Prop :=
  OverflowField state field ∨
    ∃ admission, command = .admit admission ∧ admission.expected = maxNumber ∧
      field = "entry_revision"

private theorem nativeOverflowChecks (state : State) (command : Command) :
    Fvapi.Store.overflowing (fromState state) (fromCommand command) =
      ((overflowChecks state command).find? Prod.snd).map Prod.fst := by
  cases command <;>
    simp +instances [Fvapi.Store.overflowing, overflowChecks, fromCommand,
      Fvapi.Store.counterPairs, counterPairs, fromState, fromCounters, fromRow, fromAdmission,
      fromAttempt, FvapiProof.Store.TierB.attemptCount_listMeaning, attemptCount, List.map_map,
      Function.comp_def]
  all_goals rfl

private theorem overflowCheckNames (state : State) (command : Command) :
    (overflowChecks state command).map Prod.fst = overflowNames := by
  cases command <;> simp [overflowChecks, overflowNames, counterPairs]

private theorem overflowCheckMembership (state : State) (command : Command) (field : String) :
    (field, true) ∈ overflowChecks state command ↔ OverflowCandidate state command field := by
  cases command <;>
    simp [overflowChecks, OverflowCandidate, OverflowField, counterPairs, List.any_eq_true,
      and_or_left, or_and_right, exists_or, exists_and_left, and_assoc, and_comm, and_left_comm,
      or_assoc]
  case admit request =>
    by_cases exhausted : request.expected = maxNumber <;>
      by_cases entryField : field = "entry_revision" <;> simp [exhausted, entryField]

private theorem firstTrueMinimum (checks : List (String × Bool))
    (distinct : (checks.map Prod.fst).Nodup) (field : String)
    (found : (checks.find? Prod.snd).map Prod.fst = some field) :
    (field, true) ∈ checks ∧ ∀ other, (other, true) ∈ checks →
      (checks.map Prod.fst).idxOf field ≤ (checks.map Prod.fst).idxOf other := by
  induction checks with
  | nil => simp at found
  | cons check rest ih =>
    rcases check with ⟨name, enabled⟩
    simp only [List.map_cons, List.nodup_cons] at distinct
    cases enabled with
    | false =>
      have tailFound : (rest.find? Prod.snd).map Prod.fst = some field := by
        simpa using found
      obtain ⟨member, minimum⟩ := ih distinct.2 tailFound
      have different : field ≠ name := by
        intro equal
        exact distinct.1 (equal ▸ List.mem_map.mpr ⟨(field, true), member, rfl⟩)
      refine ⟨by simp [member], ?_⟩
      intro other selected
      have selectedRest : (other, true) ∈ rest := by simpa using selected
      have otherDifferent : other ≠ name := by
        intro equal
        exact distinct.1 (equal ▸ List.mem_map.mpr ⟨(other, true), selectedRest, rfl⟩)
      simpa [List.idxOf_cons, Ne.symm different, Ne.symm otherDifferent] using
        minimum other selectedRest
    | true =>
      have equal : name = field := by simpa using found
      subst field
      exact ⟨by simp, fun other _ => by simp⟩

private theorem firstTrueExists (checks : List (String × Bool)) (field : String)
    (member : (field, true) ∈ checks) :
    ∃ selected, (checks.find? Prod.snd).map Prod.fst = some selected := by
  induction checks with
  | nil => simp at member
  | cons check rest ih =>
    rcases check with ⟨name, enabled⟩
    cases enabled with
    | true => exact ⟨name, by simp⟩
    | false =>
      have selectedRest : (field, true) ∈ rest := by simpa using member
      obtain ⟨selected, computed⟩ := ih selectedRest
      exact ⟨selected, by simpa using computed⟩

theorem overflowingSomeMinimum (state : State) (command : Command) (field : String)
    (candidate : OverflowCandidate state command field) :
    ∃ selected, Fvapi.Store.overflowing (fromState state) (fromCommand command) = some selected ∧
      OverflowCandidate state command selected ∧
      errorOrder (.overflow selected) ≤ errorOrder (.overflow field) := by
  have member := (overflowCheckMembership state command field).mpr candidate
  obtain ⟨selected, computed⟩ := firstTrueExists (overflowChecks state command) field member
  have distinct : ((overflowChecks state command).map Prod.fst).Nodup := by
    rw [overflowCheckNames]
    decide
  obtain ⟨selectedMember, minimum⟩ := firstTrueMinimum (overflowChecks state command)
    distinct selected computed
  have ordered := minimum field member
  rw [overflowCheckNames] at ordered
  refine ⟨selected, (nativeOverflowChecks state command).trans computed,
    (overflowCheckMembership state command selected).mp selectedMember, ?_⟩
  simpa only [errorOrder, overflowNames] using Nat.add_le_add_left ordered 80

#print axioms overflowingSomeMinimum

end FvapiProof.Store.Model
