import FvapiProof.Store.Model.BasisBridge
import FvapiProof.Store.SurfacePrivate
import Fvapi.Store.Apply

open private Fvapi.Store.missing Fvapi.Store.conflicts Fvapi.Store.mismatchedIntent
  from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

private theorem missingEntryCases (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fails policy state command facts .missingEntry ↔
      (match command with
      | .lookup request => ∃ identity, request.selected = some identity ∧
          entryAt state identity = none
      | .check request => entryAt state request.entry = none
      | _ => False) := by
  constructor
  · intro failure
    cases failure with
    | missingLookup equal selected absent => cases equal; exact ⟨_, selected, absent⟩
    | missingCheck equal absent => cases equal; exact absent
  · cases command <;> simp only
    all_goals first | (intro impossible; exact False.elim impossible) | skip
    · rintro ⟨identity, selected, absent⟩
      exact Fails.missingLookup rfl selected absent
    · exact Fails.missingCheck rfl

private theorem missingRowCases (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fails policy state command facts .missingRow ↔
      (match command with
      | .update request => latestRow state request.context.actor.caller request.id = none
      | .admit request => ∃ id revision, request.row = some (id, revision) ∧
          latestRow state request.context.actor.caller id = none
      | _ => False) := by
  constructor
  · intro failure
    cases failure with
    | missingRow equal absent => cases equal; exact absent
    | missingAdmissionRow equal selected absent => cases equal; exact ⟨_, _, selected, absent⟩
  · cases command <;> simp only
    all_goals first | (intro impossible; exact False.elim impossible) | skip
    · exact Fails.missingRow rfl
    · rintro ⟨id, revision, selected, absent⟩
      exact Fails.missingAdmissionRow rfl selected absent

theorem missingEntryFrom (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fvapi.Store.missing (fromState state) (fromCommand command) = some .missingEntry ↔
      Fails policy state command facts .missingEntry := by
  rw [missingEntryCases]
  cases command <;>
    simp [Fvapi.Store.missing, fromCommand, fromLookup, fromCheck, fromUpdate, fromAdmission,
      fromContext, fromActor, entryAtFrom, latestRowFrom, Option.any_map,
      Option.any_eq_true]

theorem missingRowFrom (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fvapi.Store.missing (fromState state) (fromCommand command) = some .missingRow ↔
      Fails policy state command facts .missingRow := by
  rw [missingRowCases]
  cases command <;>
    simp [Fvapi.Store.missing, fromCommand, fromLookup, fromCheck, fromUpdate, fromAdmission,
      fromContext, fromActor, entryAtFrom, latestRowFrom, Option.any_map,
      Option.any_eq_true]

theorem missingNoneFrom (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fvapi.Store.missing (fromState state) (fromCommand command) = none ↔
      ¬ Fails policy state command facts .missingEntry ∧
        ¬ Fails policy state command facts .missingRow := by
  rw [missingEntryCases, missingRowCases]
  cases command <;>
    simp [Fvapi.Store.missing, fromCommand, fromLookup, fromCheck, fromUpdate, fromAdmission,
      fromContext, fromActor, entryAtFrom, latestRowFrom, Option.any_map,
      Option.any_eq_true]

private theorem revisionCases (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fails policy state command facts .revisionConflict ↔
      (match command with
      | .update request => ∃ old,
          latestRow state request.context.actor.caller request.id = some old ∧
            old.revision ≠ request.expected
      | .admit request => latestEntryRevision state request.entry.identity.id ≠ request.expected ∨
          (request.expected < maxNumber ∧ entryAt state request.entry.identity = none ∧
            request.entry.identity.revision ≠ request.expected + 1) ∨
          ∃ id revision old, request.row = some (id, revision) ∧
            latestRow state request.context.actor.caller id = some old ∧ old.revision ≠ revision
      | _ => False) := by
  constructor
  · intro failure
    cases failure with
    | rowCAS equal selected different => cases equal; exact ⟨_, selected, different⟩
    | entryCAS equal different => cases equal; exact different.elim Or.inl (Or.inr ∘ Or.inl)
    | admissionRowCAS equal row selected different =>
      cases equal
      exact Or.inr (Or.inr ⟨_, _, _, row, selected, different⟩)
  · cases command <;> simp only
    all_goals first | (intro impossible; exact False.elim impossible) | skip
    · rintro ⟨old, selected, different⟩
      exact Fails.rowCAS rfl selected different
    · rintro (different | nextDifferent | ⟨id, revision, old, row, selected, different⟩)
      · exact Fails.entryCAS rfl (Or.inl different)
      · exact Fails.entryCAS rfl (Or.inr nextDifferent)
      · exact Fails.admissionRowCAS rfl row selected different

private theorem duplicateCases (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fails policy state command facts .duplicate ↔
      (match command with
      | .admit request => request.expected < maxNumber ∧
          ∃ entry, entryAt state request.entry.identity = some entry
      | .issue _ receipt => ∃ ordinal, (ordinal, receipt) ∈ state.deliveries
      | _ => False) := by
  constructor
  · intro failure
    cases failure with
    | duplicateEntry equal capacity selected => cases equal; exact ⟨capacity, _, selected⟩
    | duplicateReceipt equal member => cases equal; exact ⟨_, member⟩
  · cases command <;> simp only
    all_goals first | (intro impossible; exact False.elim impossible) | skip
    · rintro ⟨capacity, entry, selected⟩
      exact Fails.duplicateEntry rfl capacity selected
    · rintro ⟨ordinal, member⟩
      exact Fails.duplicateReceipt rfl member

private theorem admissionRowsConflictFrom (state : State) (caller : String)
    (row : Option (String × Nat)) :
    row.any (fun selected => (Fvapi.Store.latestRow (fromState state) caller selected.1).any
      (fun old => old.revision != selected.2)) = true ↔
    ∃ id revision old, row = some (id, revision) ∧ latestRow state caller id = some old ∧
      old.revision ≠ revision := by
  cases row with
  | none => simp
  | some pair =>
    rcases pair with ⟨id, revision⟩
    simp only [Option.any_some]
    rw [latestRowFrom]
    cases chosen : latestRow state caller id <;> simp [chosen, fromRow]
    all_goals grind

attribute [local instance] Classical.propDecidable

private theorem conflictsRunFrom (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fvapi.Store.conflicts (fromState state) (fromCommand command) =
      if Fails policy state command facts .revisionConflict then some .revisionConflict
      else if Fails policy state command facts .duplicate then some .duplicate else none := by
  classical
  rw [revisionCases, duplicateCases]
  cases command <;> simp only [fromCommand, Fvapi.Store.conflicts]
  all_goals first | rfl | (simp only [ite_false]) | skip
  case update request =>
    change (if (Fvapi.Store.latestRow (fromState state) request.context.actor.caller request.id).any
      (fun old => old.revision != request.expected) then
        some Fvapi.Store.Error.revisionConflict else none) = _
    rw [latestRowFrom]
    simp [Option.any_map, Option.any_eq_true, fromRow]
  case admit request =>
    change (if Fvapi.Store.latestEntryRevision (fromState state) request.entry.identity.id ≠
          request.expected ∨ request.row.any (fun row =>
            (Fvapi.Store.latestRow (fromState state) request.context.actor.caller row.1).any
              (fun old => old.revision != row.2)) then some Fvapi.Store.Error.revisionConflict
      else if request.expected < maxNumber ∧
        (Fvapi.Store.entryAt (fromState state) (fromEntryId request.entry.identity)).isSome then
          some Fvapi.Store.Error.duplicate
      else if request.expected < maxNumber ∧
        request.entry.identity.revision ≠ request.expected + 1 then
          some Fvapi.Store.Error.revisionConflict else none) = _
    simp only [latestEntryRevisionFrom, entryAtFrom, admissionRowsConflictFrom, Option.isSome_map]
    simp only [Option.isSome_iff_ne_none, ← Option.ne_none_iff_exists']
    by_cases absent : entryAt state request.entry.identity = none <;> simp [absent]
    all_goals repeat' split <;> simp_all
    all_goals grind
  case issue caller receipt =>
    simp [fromState, List.any_eq_true, Prod.exists]

theorem conflictsRevisionFrom (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fvapi.Store.conflicts (fromState state) (fromCommand command) = some .revisionConflict ↔
      Fails policy state command facts .revisionConflict := by
  classical
  rw [conflictsRunFrom policy state command facts]
  by_cases revision : Fails policy state command facts .revisionConflict <;>
    by_cases duplicate : Fails policy state command facts .duplicate <;> simp [revision, duplicate]

theorem conflictsDuplicateFrom (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fvapi.Store.conflicts (fromState state) (fromCommand command) = some .duplicate ↔
      ¬ Fails policy state command facts .revisionConflict ∧
        Fails policy state command facts .duplicate := by
  classical
  rw [conflictsRunFrom policy state command facts]
  by_cases revision : Fails policy state command facts .revisionConflict <;>
    by_cases duplicate : Fails policy state command facts .duplicate <;> simp [revision, duplicate]

theorem conflictsNoneFrom (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fvapi.Store.conflicts (fromState state) (fromCommand command) = none ↔
      ¬ Fails policy state command facts .revisionConflict ∧
        ¬ Fails policy state command facts .duplicate := by
  classical
  rw [conflictsRunFrom policy state command facts]
  by_cases revision : Fails policy state command facts .revisionConflict <;>
    by_cases duplicate : Fails policy state command facts .duplicate <;> simp [revision, duplicate]

private theorem intentCases (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fails policy state command facts .idempotencyMismatch ↔
      (match command with
      | .request context intent key => ∃ selected origin, key = some selected ∧
          idempotentOrigin state context.actor.caller selected = some origin ∧
            origin.intent ≠ some intent
      | _ => False) := by
  constructor
  · intro failure
    cases failure with
    | intent equal selected different => cases equal; exact ⟨_, _, rfl, selected, different⟩
  · cases command <;> simp only
    all_goals first | (intro impossible; exact False.elim impossible) | skip
    rintro ⟨key, origin, equal, selected, different⟩
    cases equal
    exact Fails.intent rfl selected different

theorem mismatchedIntentFrom (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    Fvapi.Store.mismatchedIntent (fromState state) (fromCommand command) = true ↔
      Fails policy state command facts .idempotencyMismatch := by
  rw [intentCases]
  cases command <;> simp [Fvapi.Store.mismatchedIntent, fromCommand, requestReplayFrom,
    requestReplay, Option.any_eq_true]
  case request context intent key =>
    cases key with
    | none => simp
    | some key =>
      cases chosen : idempotentOrigin state context.actor.caller key with
      | none => simp [chosen]
      | some origin =>
        cases value : origin.intent <;> simp [chosen, value, fromOrigin, fromIntentEq]

end FvapiProof.Store.Model
