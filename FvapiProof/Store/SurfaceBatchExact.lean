import FvapiProof.Store.SurfaceApplyRejections

open private FvapiProof.Store.Model.BatchAccumulator FvapiProof.Store.Model.batchStep
  from FvapiProof.Store.SurfaceBatch
open private Fvapi.Store.finalizeBatch Fvapi.Store.checkedBatch from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel FvapiSpec.Store.Formats

/-- Audit recursion only: every position delegates to the supplied production decision. -/
def checkedSerialProjection (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision) :
    Fvapi.Store.State → List Fvapi.Store.CheckedInput →
      Fvapi.Store.State × List (Except Fvapi.Store.DecisionError Fvapi.Store.Effect)
  | state, [] => (state, [])
  | state, input :: rest =>
    let decision := run { input with before := state }
    let next := match decision.outcome with | .ok effect => effect.state | .error _ => state
    let suffix := checkedSerialProjection run next rest
    (suffix.1, decision.outcome :: suffix.2)

private theorem batchFoldSerial (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision)
    (inputs : List Fvapi.Store.CheckedInput) (acc : FvapiProof.Store.Model.BatchAccumulator) :
    let final := inputs.foldl (fun acc input => FvapiProof.Store.Model.batchStep run input acc) acc
    let serial := checkedSerialProjection run acc.1 inputs
    final.1 = serial.1 ∧ final.2.1.reverse = acc.2.1.reverse ++ serial.2 := by
  induction inputs generalizing acc with
  | nil => simp [checkedSerialProjection]
  | cons input rest ih =>
    have suffix := ih (FvapiProof.Store.Model.batchStep run input acc)
    simp only [List.foldl_cons, checkedSerialProjection]
    cases decided : (run { input with before := acc.1 }).outcome with
    | error error =>
      simpa [FvapiProof.Store.Model.batchStep, decided, List.reverse_cons, List.append_assoc]
        using suffix
    | ok effect =>
      simpa [FvapiProof.Store.Model.batchStep, decided, List.reverse_cons, List.append_assoc]
        using suffix

theorem checkedBatchStateResults (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision)
    (base : Fvapi.Store.State) (inputs : List Fvapi.Store.CheckedInput) :
    ((Fvapi.Store.checkedBatch run base inputs).state,
      (Fvapi.Store.checkedBatch run base inputs).results) =
    let serial := checkedSerialProjection run base inputs
    let final := Fvapi.Store.finalizeBatch base serial.1 serial.2
    (final.1, final.2.map (fun outcome => outcome.map Fvapi.Store.Effect.result)) := by
  rw [checkedBatchEqualsFold]
  have serial := batchFoldSerial run inputs (base, [], [], [])
  simp only [List.reverse_nil, List.nil_append] at serial
  simp only [checkedBatchFold, serial.1, serial.2]

theorem publicDecisionPreserves (policy : OwnerPolicy)
    (preserves : ∀ state command facts next result, state.Valid → facts.Valid →
      Apply policy state command facts next result → next.Valid)
    (hash : Hash) (input : CheckedInput)
    (effect : Effect) (reads : List ObjectKey) (valid : input.before.Valid)
    (factsValid : input.facts.Valid)
    (decided : PublicDecision policy hash input (.ok effect) reads) :
    effect.state.Valid := by
  cases decided with
  | effect applied _ _ =>
    exact preserves input.before input.command input.facts _ _ valid factsValid applied

theorem publicSerialOperation {policy : OwnerPolicy} {hash : Hash} {state next : State}
    {inputs : List CheckedInput} {results : List (Except DecisionError Result)}
    (serial : PublicSerial policy hash state inputs next results) :
    state.counters.operation ≤ next.counters.operation := by
  induction serial with
  | nil => exact Nat.le_refl _
  | rejected _ _ ih => exact ih
  | accepted decided _ ih =>
    cases decided with
    | effect applied _ _ => exact Nat.le_trans (applyOperation applied) ih

theorem checkedSerialConforms
    (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (preserves : ∀ state command facts next result, state.Valid → facts.Valid →
      Apply policy state command facts next result → next.Valid)
    (single : ∀ state command facts next result, state.Valid → facts.Valid →
      (privateApplyProjection implementation state command facts = (next, result) ↔
        Apply policy state command facts next result))
    (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State) (inputs : List Fvapi.Store.CheckedInput)
    (valid : (toState state).Valid) (factsValid : ∀ input ∈ inputs, (toFacts input.facts).Valid) :
    let serial := checkedSerialProjection (Fvapi.Store.decide implementation hash) state inputs
    PublicSerial policy (Convert.hash hash) (toState state) (inputs.map Convert.checkedInput)
      (toState serial.1)
      (serial.2.map (fun outcome => decisionResult (outcome.map Fvapi.Store.Effect.result))) := by
  induction inputs generalizing state with
  | nil => exact PublicSerial.nil
  | cons input rest ih =>
    have factsHead : (toFacts input.facts).Valid := factsValid input (by simp)
    have factsTail : ∀ input ∈ rest, (toFacts input.facts).Valid :=
      fun input member => factsValid input (by simp [member])
    have actual := (decideExactOfPrivateApply implementation policy single hash
      { input with before := state } valid factsHead _ _).mp rfl
    cases decided : (Fvapi.Store.decide implementation hash { input with before := state }).outcome
    with
    | error error =>
      have decision : PublicDecision policy (Convert.hash hash)
          { Convert.checkedInput input with before := toState state }
          (.error (decisionError error))
          ((Fvapi.Store.decide implementation hash { input with before := state }).reads.map
            Convert.key) := by
        simpa only [Convert.checkedInput, decided, decisionOutcome, Except.mapError, Except.map]
          using actual
      have suffix := ih state valid factsTail
      simpa only [checkedSerialProjection, decided, List.map_cons, decisionResult,
        Except.mapError, Except.map] using PublicSerial.rejected decision suffix
    | ok effect =>
      have decision : PublicDecision policy (Convert.hash hash)
          { Convert.checkedInput input with before := toState state } (.ok (decisionEffect effect))
          ((Fvapi.Store.decide implementation hash { input with before := state }).reads.map
            Convert.key) := by
        simpa only [Convert.checkedInput, decided, decisionOutcome, Except.mapError, Except.map]
          using actual
      have nextValid := publicDecisionPreserves policy preserves (Convert.hash hash)
        { Convert.checkedInput input with before := toState state } (decisionEffect effect) _
        valid factsHead decision
      have suffix := ih effect.state nextValid factsTail
      simpa only [checkedSerialProjection, decided, List.map_cons, decisionResult,
        decisionEffect, Except.mapError, Except.map] using PublicSerial.accepted decision suffix

private theorem finalizePublicResults (base state : Fvapi.Store.State)
    (outcomes : List (Except Fvapi.Store.DecisionError Fvapi.Store.Effect)) :
    (toState (Fvapi.Store.finalizeBatch base state outcomes).1,
      (Fvapi.Store.finalizeBatch base state outcomes).2.map
        (fun outcome => decisionResult (outcome.map Fvapi.Store.Effect.result))) =
      if state.counters.operation = base.counters.operation then
        (toState base, outcomes.map (fun outcome =>
          decisionResult (outcome.map Fvapi.Store.Effect.result)))
      else if base.generation < maxNumber then
        ({ toState state with generation := base.generation + 1 },
          outcomes.map (fun outcome => decisionResult (outcome.map Fvapi.Store.Effect.result)))
      else (toState base, abortPublicSuccesses (outcomes.map (fun outcome =>
        decisionResult (outcome.map Fvapi.Store.Effect.result)))) := by
  by_cases same : state.counters.operation = base.counters.operation
  · simp only [Fvapi.Store.finalizeBatch, ite_eq_left same]
  · by_cases capacity : base.generation < maxNumber
    · have nativeCapacity : base.generation < Fvapi.Store.maxNumber := capacity
      simp only [Fvapi.Store.finalizeBatch, ite_eq_right same, ite_eq_left capacity,
        ite_eq_left nativeCapacity]
      rfl
    · have nativeExhausted : ¬ base.generation < Fvapi.Store.maxNumber := capacity
      simp only [Fvapi.Store.finalizeBatch, ite_eq_right same, ite_eq_right capacity,
        ite_eq_right nativeExhausted]
      apply congrArg (fun results => (toState base, results))
      simp only [List.map_map, abortPublicSuccesses]
      apply List.map_congr_left
      intro outcome _
      cases outcome <;> rfl

theorem publicBatchEquation (implementation : Fvapi.Store.OwnerPolicy) (base : PureSurface)
    (hash : Hash) (state : State) (inputs : List CheckedInput) :
    let serial := checkedSerialProjection
      (Fvapi.Store.decide implementation (Convert.hashBack hash)) (fromState state)
      (inputs.map nativeCheckedInput)
    let results := serial.2.map (fun outcome =>
      decisionResult (outcome.map Fvapi.Store.Effect.result))
    (bindPublicFields implementation base).decideBatch hash state inputs =
      if serial.1.counters.operation = state.counters.operation then (state, results)
      else if state.generation < maxNumber then
        ({ toState serial.1 with generation := state.generation + 1 }, results)
      else (state, abortPublicSuccesses results) := by
  dsimp only
  unfold bindPublicFields Fvapi.Store.decideBatch
  dsimp only
  have computed := checkedBatchStateResults
    (Fvapi.Store.decide implementation (Convert.hashBack hash)) (fromState state)
    (inputs.map nativeCheckedInput)
  have projected := congrArg (fun pair => (toState pair.1, pair.2.map decisionResult)) computed
  dsimp only at projected
  simp only [List.map_map] at projected
  rw [projected]
  have operation : (fromState state).counters.operation = state.counters.operation := rfl
  have generation : (fromState state).generation = state.generation := rfl
  simpa only [stateSpecRoundTrip, operation, generation, Function.comp_def] using
    finalizePublicResults (fromState state)
    (checkedSerialProjection (Fvapi.Store.decide implementation (Convert.hashBack hash))
      (fromState state) (inputs.map nativeCheckedInput)).1
    (checkedSerialProjection (Fvapi.Store.decide implementation (Convert.hashBack hash))
      (fromState state) (inputs.map nativeCheckedInput)).2

theorem publicBatchFieldsExactOfPrivateApply
    (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy) (base : PureSurface)
    (preserves : ∀ state command facts next result, state.Valid → facts.Valid →
      Apply policy state command facts next result → next.Valid)
    (single : ∀ state command facts next result, state.Valid → facts.Valid →
      (privateApplyProjection implementation state command facts = (next, result) ↔
        Apply policy state command facts next result)) :
    BatchExactFor policy (bindPublicFields implementation base) := by
  intro hash state inputs next results valid factsValid
  let serial := checkedSerialProjection (Fvapi.Store.decide implementation (Convert.hashBack hash))
    (fromState state) (inputs.map nativeCheckedInput)
  have nativeValid : (toState (fromState state)).Valid := by
    simpa only [stateSpecRoundTrip] using valid
  have nativeFacts : ∀ input ∈ inputs.map nativeCheckedInput, (toFacts input.facts).Valid := by
    intro input member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    simpa only [nativeCheckedInput, factsSpecRoundTrip] using factsValid original found
  have relation := checkedSerialConforms implementation policy preserves single
    (Convert.hashBack hash) (fromState state) (inputs.map nativeCheckedInput)
    nativeValid nativeFacts
  simp only [FvapiProof.Store.Formats.hash_roundtrip_spec, stateSpecRoundTrip,
    checkedInputsSpecRoundTrip] at relation
  have actual : PublicBatch policy hash state inputs
      ((bindPublicFields implementation base).decideBatch hash state inputs).1
      ((bindPublicFields implementation base).decideBatch hash state inputs).2 := by
    rw [publicBatchEquation]
    split
    · exact PublicBatch.noEffects relation (by assumption)
    · rename_i changed
      have advanced : state.counters.operation < (toState serial.1).counters.operation := by
        have monotone := publicSerialOperation relation
        change state.counters.operation ≤ serial.1.counters.operation at monotone
        change serial.1.counters.operation ≠ state.counters.operation at changed
        change state.counters.operation < serial.1.counters.operation
        omega
      split
      · exact PublicBatch.committed relation advanced (by assumption)
      · have exhausted : state.generation = maxNumber := by
          have bound := valid.2.1
          omega
        exact PublicBatch.exhausted relation advanced exhausted
  constructor
  · intro equal
    have states := congrArg Prod.fst equal
    have outcomes := congrArg Prod.snd equal
    rw [states, outcomes] at actual
    exact actual
  · intro specified
    have unique := publicBatchUniqueOfDecision policy hash (fun input _ _ _ _ first second =>
      (publicDecisionUniqueOfVisit policy hash input (fun _ _ _ _ _ left right =>
        FvapiProof.Store.Traversal.visit_list_deterministic _ _ _ _ _ _ _ _ left right)
          first second).1) actual specified
    exact Prod.ext unique.1 unique.2

theorem publicBatchFieldsExactOfPreserves (preserves : FvapiSpec.StoreCoherence.ApplyPreserves)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (base : PureSurface) (laws : policy.Laws) :
    BatchExactFor policy (bindPublicFields implementation base) :=
  publicBatchFieldsExactOfPrivateApply implementation policy base
    (fun state command facts next result => preserves policy state command facts next result laws)
    (privateApplyExact implementation policy bridge)

#print axioms checkedBatchStateResults
#print axioms checkedSerialConforms
#print axioms publicBatchFieldsExactOfPrivateApply
#print axioms publicBatchFieldsExactOfPreserves

end FvapiProof.Store.Model
