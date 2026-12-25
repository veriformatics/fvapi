import FvapiProof.Store.Model.Production
import FvapiProof.Store.Model.Apply
import FvapiProof.Store.Model.GuardBridge

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

private theorem allocationRun (used : List String) (input : List Fvapi.Store.Entropy)
    (valid : EntropyValid (input.map toEntropy)) :
    let outcome := Fvapi.Store.allocate used 8 input
    Allocate used 8 (input.map toEntropy) (outcome.1.mapError toAllocationError)
      (outcome.2.map toEntropy) := by
  apply (allocationExact used input _ _ valid).mp
  unfold allocation
  cases Fvapi.Store.allocate used 8 input with
  | mk result remaining => cases result <;> rfl

theorem commandAllocationRun (state : Fvapi.Store.State) (command : Fvapi.Store.Command)
    (facts : Fvapi.Store.Facts) (valid : (toFacts facts).Valid) :
    let outcome := Fvapi.Store.allocateCommand state command facts
    Allocations (toState state) (toCommand command) (toFacts facts)
      ((outcome.1.mapError toAllocationError).map toSelection) := by
  have entropyValid : EntropyValid (facts.entropy.map toEntropy) :=
    ⟨by simp [maxNumber], valid.2⟩
  have rowNeed := (needsRowExact state command).symm
  have answerNeed := (needsAnswerExact command).symm
  cases row : Fvapi.Store.needsRow state command <;>
    cases answer : Fvapi.Store.needsAnswer command
  · simpa [Fvapi.Store.allocateCommand, row, answer, Except.mapError, Except.map, toSelection,
      toFacts] using Allocations.none (rowNeed.trans row) (answerNeed.trans answer)
  · have first := allocationRun (Fvapi.Store.allocatedIds state) facts.entropy entropyValid
    cases produced : Fvapi.Store.allocate (Fvapi.Store.allocatedIds state) 8 facts.entropy with
    | mk result remaining =>
      rw [produced, allocatedIdsExact] at first
      simp only [allocatedIdsExact] at produced
      cases result with
      | error error =>
        simp only [Except.mapError] at first
        simpa [Fvapi.Store.allocateCommand, row, answer, produced, Except.mapError, Except.map]
          using Allocations.firstFailure (s := toState state) (c := toCommand command)
            (facts := toFacts facts) (Or.inr (answerNeed.trans answer)) first
      | ok id =>
        simp only [Except.mapError] at first
        simpa [Fvapi.Store.allocateCommand, row, answer, produced, Except.mapError, Except.map,
          toSelection] using Allocations.answer (facts := toFacts facts)
            (rowNeed.trans row) (answerNeed.trans answer) first
  · have first := allocationRun (Fvapi.Store.allocatedIds state) facts.entropy entropyValid
    cases produced : Fvapi.Store.allocate (Fvapi.Store.allocatedIds state) 8 facts.entropy with
    | mk result remaining =>
      rw [produced, allocatedIdsExact] at first
      simp only [allocatedIdsExact] at produced
      cases result with
      | error error =>
        simp only [Except.mapError] at first
        simpa [Fvapi.Store.allocateCommand, row, answer, produced, Except.mapError, Except.map]
          using Allocations.firstFailure (s := toState state) (c := toCommand command)
            (facts := toFacts facts) (Or.inl (rowNeed.trans row)) first
      | ok id =>
        simp only [Except.mapError] at first
        simpa [Fvapi.Store.allocateCommand, row, answer, produced, Except.mapError, Except.map,
          toSelection] using Allocations.row (facts := toFacts facts)
            (rowNeed.trans row) (answerNeed.trans answer) first
  · have first := allocationRun (Fvapi.Store.allocatedIds state) facts.entropy entropyValid
    cases produced : Fvapi.Store.allocate (Fvapi.Store.allocatedIds state) 8 facts.entropy with
    | mk result remaining =>
      rw [produced, allocatedIdsExact] at first
      simp only [allocatedIdsExact] at produced
      cases result with
      | error error =>
        simp only [Except.mapError] at first
        simpa [Fvapi.Store.allocateCommand, row, answer, produced, Except.mapError, Except.map]
          using Allocations.firstFailure (s := toState state) (c := toCommand command)
            (facts := toFacts facts) (Or.inl (rowNeed.trans row)) first
      | ok id =>
        simp only [Except.mapError] at first
        have restValid := allocationRestValid entropyValid first
        have second := allocationRun (id :: Fvapi.Store.allocatedIds state) remaining restValid
        cases completed : Fvapi.Store.allocate (id :: Fvapi.Store.allocatedIds state) 8
            remaining with
        | mk answerResult rest =>
          rw [completed, allocatedIdsExact] at second
          simp only [allocatedIdsExact] at completed
          cases answerResult with
          | error error =>
            simp only [Except.mapError] at second
            simpa [Fvapi.Store.allocateCommand, row, answer, produced, completed,
              Except.mapError, Except.map] using Allocations.secondFailure (facts := toFacts facts)
                (rowNeed.trans row) (answerNeed.trans answer) first second
          | ok answerId =>
            simp only [Except.mapError] at second
            simpa [Fvapi.Store.allocateCommand, row, answer, produced, completed,
              Except.mapError, Except.map, toSelection] using
                Allocations.both (facts := toFacts facts) (rowNeed.trans row)
                  (answerNeed.trans answer) first second

theorem commandAllocationExact (state : Fvapi.Store.State) (command : Fvapi.Store.Command)
    (facts : Fvapi.Store.Facts) (valid : (toFacts facts).Valid)
    (result : Except AllocationError Selection) :
    ((Fvapi.Store.allocateCommand state command facts).1.mapError toAllocationError).map
      toSelection = result ↔
        Allocations (toState state) (toCommand command) (toFacts facts) result := by
  have actual := commandAllocationRun state command facts valid
  constructor
  · intro equal
    exact equal ▸ actual
  · intro specified
    exact allocationsUnique actual specified

theorem commandAllocationOfSelection (state : State) (command : Command) (facts : Facts)
    (ids : Selection) (valid : facts.Valid) (selected : Allocations state command facts (.ok ids)) :
    (Fvapi.Store.allocateCommand (fromState state) (fromCommand command) (fromFacts facts)).1 =
      .ok (fromSelection ids) := by
  have nativeValid : (toFacts (fromFacts facts)).Valid := by
    simpa only [factsSpecRoundTrip] using valid
  have nativeRelation : Allocations (toState (fromState state)) (toCommand (fromCommand command))
      (toFacts (fromFacts facts)) (.ok ids) := by simpa only [stateSpecRoundTrip,
        commandSpecRoundTrip, factsSpecRoundTrip] using selected
  have resolved := (commandAllocationExact (fromState state) (fromCommand command) (fromFacts facts)
    nativeValid (.ok ids)).mpr nativeRelation
  cases outcome : (Fvapi.Store.allocateCommand (fromState state) (fromCommand command)
      (fromFacts facts)).1 with
  | error error => simp only [outcome, Except.mapError, Except.map, reduceCtorEq] at resolved
  | ok allocated =>
    have equal : toSelection allocated = ids := by
      simpa only [outcome, Except.mapError, Except.map, Except.ok.injEq] using resolved
    apply congrArg Except.ok
    simpa only [selectionRoundTrip] using congrArg fromSelection equal

end FvapiProof.Store.Model
