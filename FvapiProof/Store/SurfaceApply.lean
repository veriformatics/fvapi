import Fvapi.Store.Apply
import FvapiProof.Store.SurfacePrivate
import FvapiSpec.StoreModel
import FvapiProof.Store.Model.Batch
import FvapiProof.Store.Model.GuardBridge

open private Fvapi.Store.typedProposal Fvapi.Store.checkedWith Fvapi.Store.finalizeBatch
  Fvapi.Store.checkedBatch from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

/-- Audit projection only; the production declaration remains private (Q13). -/
def privateApplyProjection (policy : Fvapi.Store.OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) : State × Except Error Result :=
  let output := Fvapi.Store.typedProposal policy (fromState state) (fromCommand command)
    (fromFacts facts)
  (toState output.1, (output.2.1.map toResult).mapError toError)

theorem typedRejectionIdentity (policy : Fvapi.Store.OwnerPolicy) (state : Fvapi.Store.State)
    (command : Fvapi.Store.Command) (facts : Fvapi.Store.Facts) (next : Fvapi.Store.State)
    (error : Fvapi.Store.Error) (remaining : List Fvapi.Store.Entropy)
    (outcome : Fvapi.Store.typedProposal policy state command facts =
      (next, .error error, remaining)) : next = state := by
  unfold Fvapi.Store.typedProposal at outcome
  repeat first | split at outcome | simp_all

theorem typedInvalid (policy : Fvapi.Store.OwnerPolicy) (state : Fvapi.Store.State)
    (command : Fvapi.Store.Command) (facts : Fvapi.Store.Facts)
    (invalid : ¬ facts.Valid ∨ ¬ Fvapi.Store.commandWellFormed facts command ∨
      ¬ Fvapi.Store.commandStructure state facts command) :
    Fvapi.Store.typedProposal policy state command facts =
      (state, .error .invalid, facts.entropy) := by
  unfold Fvapi.Store.typedProposal
  rw [ite_eq_left invalid]
  rfl

theorem decideSemanticError (policy : Fvapi.Store.OwnerPolicy) (hash : Fvapi.Store.Hash)
    (input : Fvapi.Store.CheckedInput) (error : Fvapi.Store.Error)
    (remaining : List Fvapi.Store.Entropy)
    (proposal : Fvapi.Store.typedProposal policy input.before input.command input.facts =
      (input.before, .error error, remaining)) :
    Fvapi.Store.decide policy hash input = ⟨.error (.semantic error), [], remaining⟩ := by
  simp [Fvapi.Store.decide, Fvapi.Store.checkedWith, proposal]

theorem preparedRejectionIdentity :
  ∀ policy hash before command facts base build,
      (Fvapi.Store.decidePrepared policy hash before command facts base build).1.outcome.isOk =
        false →
        (Fvapi.Store.decidePrepared policy hash before command facts base build).2 = base := by
  intro policy hash before command facts base build
  generalize proposed : Fvapi.Store.typedProposal policy before command facts = proposal
  rcases proposal with ⟨candidate, result, remaining⟩
  cases result with
  | error error => simp [Fvapi.Store.decidePrepared, proposed]
  | ok result =>
    cases built : build base candidate result with
    | error error => simp [Fvapi.Store.decidePrepared, proposed, built]
    | ok data =>
      simp only [Fvapi.Store.decidePrepared, proposed, built]
      intro rejected
      simp [rejected]

/-- Serial audit wrapper; every transition is the actual private production proposal. -/
def privateSerialProjection (policy : Fvapi.Store.OwnerPolicy) :
    State → List (Command × Facts) → State × List (Except Error Result)
  | state, [] => (state, [])
  | state, (command, facts) :: rest =>
    let decision := privateApplyProjection policy state command facts
    let suffix := privateSerialProjection policy decision.1 rest
    (suffix.1, decision.2 :: suffix.2)

private def semanticEffect (state : Fvapi.Store.State) (result : Except Error Result) :
    Except Fvapi.Store.DecisionError Fvapi.Store.Effect :=
  ((result.map fromResult).mapError fromError).map (fun value => ⟨state, value⟩)
    |>.mapError Fvapi.Store.DecisionError.semantic

private def semanticResult : Except Fvapi.Store.DecisionError Fvapi.Store.Effect →
    Except Error Result
  | .ok effect => .ok (toResult effect.result)
  | .error (.semantic error) => .error (toError error)
  | .error (.object _) => .error .invalid

/-- The real finalizer is reused; object errors are unreachable in this typed-only wrapper. -/
def privateBatchProjection (policy : Fvapi.Store.OwnerPolicy) (state : State)
    (commands : List (Command × Facts)) : State × List (Except Error Result) :=
  let serial := privateSerialProjection policy state commands
  let nativeState := fromState serial.1
  let finalized := Fvapi.Store.finalizeBatch (fromState state) nativeState
    (serial.2.map (semanticEffect nativeState))
  (toState finalized.1, finalized.2.map semanticResult)

def bindTypedFields (policy : Fvapi.Store.OwnerPolicy) (base : PureSurface) : PureSurface :=
  { base with
    privateApply := privateApplyProjection policy
    privateBatch := privateBatchProjection policy }

private theorem semanticResults (state : Fvapi.Store.State) (results : List (Except Error Result)) :
    (results.map (semanticEffect state)).map semanticResult = results := by
  induction results with
  | nil => rfl
  | cons head tail ih =>
    cases head <;> simp [semanticEffect, semanticResult, Except.map, Except.mapError, ih]

theorem privateBatchEquation (policy : Fvapi.Store.OwnerPolicy) (state : State)
    (commands : List (Command × Facts)) :
    let serial := privateSerialProjection policy state commands
    privateBatchProjection policy state commands =
      if serial.1.counters.operation = state.counters.operation then (state, serial.2)
      else if state.generation < maxNumber then
        ({ serial.1 with generation := state.generation + 1 }, serial.2)
      else (state, abortSuccesses serial.2) := by
  dsimp only
  unfold privateBatchProjection
  generalize computed : privateSerialProjection policy state commands = serial
  rcases serial with ⟨staged, results⟩
  by_cases same : staged.counters.operation = state.counters.operation
  · have nativeSame : (fromState staged).counters.operation =
        (fromState state).counters.operation := same
    simp [Fvapi.Store.finalizeBatch, nativeSame, same]
    simpa only [List.map_map] using semanticResults (fromState staged) results
  · have nativeDifferent : (fromState staged).counters.operation ≠
        (fromState state).counters.operation := same
    by_cases generation : state.generation < maxNumber
    · have nativeGeneration : (fromState state).generation < Fvapi.Store.maxNumber := generation
      simp only [Fvapi.Store.finalizeBatch, ite_eq_right nativeDifferent, ite_eq_right same,
        ite_eq_left nativeGeneration, ite_eq_left generation, semanticResults]
      have updated : toState { fromState staged with generation := state.generation + 1 } =
          { staged with generation := state.generation + 1 } := by
        change { toState (fromState staged) with generation := state.generation + 1 } = _
        rw [stateSpecRoundTrip]
      exact congrArg (fun final => (final, results)) updated
    · have nativeExhausted : ¬ (fromState state).generation < Fvapi.Store.maxNumber := generation
      simp only [Fvapi.Store.finalizeBatch, ite_eq_right nativeDifferent, ite_eq_right same,
        ite_eq_right nativeExhausted, ite_eq_right generation, stateSpecRoundTrip]
      apply congrArg (fun outcomes => (state, outcomes))
      simp only [List.map_map, abortSuccesses]
      apply List.map_congr_left
      intro result _
      cases result <;> simp [semanticEffect, semanticResult, Except.map, Except.mapError]
      rfl

theorem privateSerialConforms
    (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (preserves : ∀ state command facts next result, state.Valid → facts.Valid →
      Apply policy state command facts next result → next.Valid)
    (single : ∀ state command facts, state.Valid → facts.Valid →
      Apply policy state command facts (privateApplyProjection implementation state command facts).1
        (privateApplyProjection implementation state command facts).2)
    (state : State) (commands : List (Command × Facts)) (valid : state.Valid)
    (factsValid : ∀ command ∈ commands, command.2.Valid) :
    Serial policy state commands (privateSerialProjection implementation state commands).1
      (privateSerialProjection implementation state commands).2 := by
  induction commands generalizing state with
  | nil => exact Serial.nil
  | cons command rest ih =>
    have factsHead : command.2.Valid := factsValid command (by simp)
    have applied := single state command.1 command.2 valid factsHead
    have nextValid := preserves state command.1 command.2 _ _ valid factsHead applied
    have suffix := ih _ nextValid (fun input member => factsValid input (by simp [member]))
    exact Serial.cons applied suffix

theorem typedFieldsExactOfApply
    (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy) (base : PureSurface)
    (preserves : ∀ state command facts next result, state.Valid → facts.Valid →
      Apply policy state command facts next result → next.Valid)
    (single : ∀ state command facts next result, state.Valid → facts.Valid →
      (privateApplyProjection implementation state command facts = (next, result) ↔
        Apply policy state command facts next result)) :
    TypedProposalExactFor policy (bindTypedFields implementation base) := by
  refine ⟨single, ?_⟩
  intro state commands next results valid factsValid
  change (privateBatchProjection implementation state commands = (next, results) ↔
    Batch policy state commands next results)
  have singleSound : ∀ state command facts, state.Valid → facts.Valid →
      Apply policy state command facts (privateApplyProjection implementation state command facts).1
        (privateApplyProjection implementation state command facts).2 := by
    intro state command facts valid factsValid
    exact (single _ _ _ _ _ valid factsValid).mp rfl
  have serial := privateSerialConforms implementation policy preserves singleSound
    state commands valid factsValid
  have actual : Batch policy state commands (privateBatchProjection implementation state commands).1
      (privateBatchProjection implementation state commands).2 := by
    rw [privateBatchEquation]
    split
    · exact Batch.noEffects serial (by assumption)
    · rename_i changed
      have advance : state.counters.operation <
          (privateSerialProjection implementation state commands).1.counters.operation := by
        have monotone := serialOperation serial
        omega
      split
      · exact Batch.publish serial advance (by assumption)
      · have exhausted : state.generation = maxNumber := by
          have bound := valid.2.1
          omega
        exact Batch.exhausted serial advance exhausted
  constructor
  · intro equal
    have states := congrArg Prod.fst equal
    have outcomes := congrArg Prod.snd equal
    rw [states, outcomes] at actual
    exact actual
  · intro specified
    exact Prod.ext (batchUnique actual specified).1 (batchUnique actual specified).2

theorem invalidTypedProposalExact (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (state next : State) (command : Command) (facts : Facts) (result : Except Error Result)
    (invalid : ¬ commandWellFormed facts command) :
    privateApplyProjection implementation state command facts = (next, result) ↔
      Apply policy state command facts next result := by
  have nativeInvalid : ¬ Fvapi.Store.commandWellFormed (fromFacts facts) (fromCommand command) := by
    intro wellFormed
    apply invalid
    simpa only [factsSpecRoundTrip, commandSpecRoundTrip] using
      (commandWellFormedExact (fromFacts facts) (fromCommand command)).mp wellFormed
  have actual := typedInvalid implementation (fromState state) (fromCommand command)
    (fromFacts facts) (Or.inr (Or.inl nativeInvalid))
  have actualProjection : privateApplyProjection implementation state command facts =
      (state, .error .invalid) := by
    simp only [privateApplyProjection, actual, stateSpecRoundTrip]
    rfl
  have specified : Apply policy state command facts state (.error .invalid) :=
    Apply.rejected ⟨Fails.invalid (Or.inl invalid), fun error _ => Nat.zero_le (errorOrder error)⟩
  constructor
  · intro equal
    rw [actualProjection] at equal
    have states : state = next := congrArg Prod.fst equal
    have results : (Except.error Error.invalid : Except Error Result) = result :=
      congrArg Prod.snd equal
    cases states
    cases results
    exact specified
  · intro relation
    rw [actualProjection]
    exact Prod.ext (applyUnique specified relation).1 (applyUnique specified relation).2

theorem decideBatchEmpty (policy : Fvapi.Store.OwnerPolicy) (hash : Fvapi.Store.Hash)
    (state : Fvapi.Store.State) :
    Fvapi.Store.decideBatch policy hash state [] = ⟨state, [], [], []⟩ := by
  simp [Fvapi.Store.decideBatch, Fvapi.Store.checkedBatch, Fvapi.Store.finalizeBatch]

end FvapiProof.Store.Model
