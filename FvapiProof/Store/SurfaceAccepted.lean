import FvapiProof.Store.Model.OverflowBridge
import FvapiProof.Store.SurfaceBinding
import FvapiProof.Store.SurfaceProposal
import FvapiProof.Store.Model.CommandAllocation

open private Fvapi.Store.typedProposal Fvapi.Store.missing Fvapi.Store.conflicts
  Fvapi.Store.mismatchedIntent Fvapi.Store.overflowing from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

theorem typedAcceptedOfApply (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (state next : State) (command : Command)
    (facts : Facts) (result : Result) (valid : facts.Valid)
    (relation : Apply policy state command facts next (.ok result)) :
    ∃ remaining, Fvapi.Store.typedProposal implementation (fromState state) (fromCommand command)
      (fromFacts facts) = (fromState next, .ok (fromResult result), remaining) := by
  have guards := acceptedGuards relation
  cases relation with
  | accepted noFailure allocation success =>
    have nativeFacts : (fromFacts facts).Valid := by
      apply (factsValidExact _).mpr
      simpa only [factsSpecRoundTrip] using valid
    have nativeWellFormed : Fvapi.Store.commandWellFormed (fromFacts facts)
        (fromCommand command) := by
      apply (commandWellFormedExact _ _).mpr
      simpa only [factsSpecRoundTrip, commandSpecRoundTrip] using guards.1
    have nativeStructure := (commandStructureFrom state facts command).mpr guards.2.1
    have nativeInitial : ¬ (¬ (fromFacts facts).Valid ∨
        ¬ Fvapi.Store.commandWellFormed (fromFacts facts) (fromCommand command) ∨
        ¬ Fvapi.Store.commandStructure (fromState state) (fromFacts facts)
          (fromCommand command)) := by
      rintro (clock | malformed | structural)
      · exact clock nativeFacts
      · exact malformed nativeWellFormed
      · exact structural nativeStructure
    have nativeBindings := (callerBindingsFrom state command).mpr guards.2.2.1
    have nativeBasis : ¬ Fvapi.Store.basisInvalid (fromState state) (fromCommand command) := by
      intro failure
      exact noFailure _ (Fails.basis ((basisInvalidFrom state command).mp failure))
    have nativeMissing := (missingNoneFrom policy state command facts).mpr
      ⟨noFailure .missingEntry, noFailure .missingRow⟩
    have nativeConflicts := (conflictsNoneFrom policy state command facts).mpr
      ⟨noFailure .revisionConflict, noFailure .duplicate⟩
    have nativeIntent : Fvapi.Store.mismatchedIntent (fromState state) (fromCommand command) =
        false := by
      apply Bool.eq_false_iff.mpr
      intro failure
      exact noFailure _ ((mismatchedIntentFrom policy state command facts).mp failure)
    have nativeOwner := (ownerAllowedFrom implementation policy bridge state command).mpr
      guards.2.2.2.2.1
    have nativeOverflow := (overflowingNoneFrom next command).mpr
      ⟨guards.2.2.2.2.2, fun admission equal exhausted =>
        noFailure _ (Fails.entryExhausted equal exhausted)⟩
    have selected := commandAllocationOfSelection state command facts _ valid allocation
    have proposed := proposeOfSuccess success
    cases allocated : Fvapi.Store.allocateCommand (fromState state) (fromCommand command)
        (fromFacts facts) with
    | mk selectedResult remaining =>
      rw [allocated] at selected
      dsimp only at selected
      cases selected
      refine ⟨remaining, ?_⟩
      unfold Fvapi.Store.typedProposal
      rw [ite_eq_right nativeInitial]
      simp [nativeBindings, nativeBasis, nativeMissing, nativeConflicts, nativeIntent, nativeOwner,
        allocated, proposed, nativeOverflow]

theorem privateApplyAcceptedOfApply (implementation : Fvapi.Store.OwnerPolicy)
    (policy : OwnerPolicy) (bridge : OwnerBridge implementation policy) (state next : State)
    (command : Command) (facts : Facts) (result : Result) (valid : facts.Valid)
    (relation : Apply policy state command facts next (.ok result)) :
    privateApplyProjection implementation state command facts = (next, .ok result) := by
  obtain ⟨remaining, computed⟩ :=
    typedAcceptedOfApply implementation policy bridge state next command facts result valid relation
  simp [privateApplyProjection, computed, Except.map, Except.mapError]

theorem privateApplyRejectedInvalid (implementation : Fvapi.Store.OwnerPolicy)
    (policy : OwnerPolicy) (state : State) (command : Command) (facts : Facts)
    (first : FirstFailure policy state command facts .invalid) :
    privateApplyProjection implementation state command facts = (state, .error .invalid) := by
  cases first.1 with
  | invalid failure =>
    rcases failure with malformed | structural
    · exact (invalidTypedProposalExact implementation policy state state command facts
        (.error .invalid) malformed).mpr (Apply.rejected first)
    · have nativeStructural : ¬ Fvapi.Store.commandStructure (fromState state) (fromFacts facts)
          (fromCommand command) := by
        intro valid
        exact structural ((commandStructureFrom state facts command).mp valid)
      have computed := typedInvalid implementation (fromState state) (fromCommand command)
        (fromFacts facts) (Or.inr (Or.inr nativeStructural))
      simp [privateApplyProjection, computed, Except.map, Except.mapError, toError]

def RejectedProposalComputes (implementation : Fvapi.Store.OwnerPolicy)
    (policy : OwnerPolicy) : Prop :=
  ∀ state command facts error, state.Valid → facts.Valid →
    FirstFailure policy state command facts error →
      privateApplyProjection implementation state command facts = (state, .error error)

theorem privateApplyExactOfRejections (implementation : Fvapi.Store.OwnerPolicy)
    (policy : OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (rejected : RejectedProposalComputes implementation policy) :
    ∀ state command facts next result, state.Valid → facts.Valid →
      (privateApplyProjection implementation state command facts = (next, result) ↔
        Apply policy state command facts next result) := by
  intro state command facts next result stateValid factsValid
  obtain ⟨modelNext, modelResult, model, unique⟩ :=
    applyModelExact policy state command facts stateValid factsValid
  have computed : privateApplyProjection implementation state command facts =
      (modelNext, modelResult) := by
    cases modelResult with
    | ok value =>
      exact privateApplyAcceptedOfApply implementation policy bridge state modelNext command facts
        value factsValid model
    | error error =>
      cases model with
      | rejected first => exact rejected state command facts error stateValid factsValid first
  constructor
  · intro equal
    have pairs := computed.symm.trans equal
    have states := congrArg Prod.fst pairs
    have outputs := congrArg Prod.snd pairs
    dsimp only at states outputs
    rw [states, outputs] at model
    exact model
  · intro specified
    have same := unique next result specified
    exact computed.trans (Prod.ext same.1 same.2)

theorem publicFieldsExactOfRejections (implementation : Fvapi.Store.OwnerPolicy)
    (policy : OwnerPolicy) (bridge : OwnerBridge implementation policy) (base : PureSurface)
    (rejected : RejectedProposalComputes implementation policy) :
    ApplyExactFor policy (bindPublicFields implementation base) :=
  publicFieldsExactOfPrivateApply implementation policy base
    (privateApplyExactOfRejections implementation policy bridge rejected)

end FvapiProof.Store.Model
