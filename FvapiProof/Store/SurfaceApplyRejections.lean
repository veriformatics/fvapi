import FvapiProof.Store.SurfaceApplyOverflow
import FvapiProof.Store.SurfaceApplySuccess

open private Fvapi.Store.typedProposal Fvapi.Store.missing Fvapi.Store.conflicts
  Fvapi.Store.mismatchedIntent Fvapi.Store.overflowing Fvapi.Store.propose
  from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

theorem firstFailureExcludes {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {error other : Error} (first : FirstFailure policy state command facts error)
    (earlier : errorOrder other < errorOrder error) : ¬ Fails policy state command facts other :=
  fun failed => Nat.not_lt_of_ge (first.2 other failed) earlier

private theorem nativeInitialOfFirst {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {error : Error} (valid : facts.Valid)
    (first : FirstFailure policy state command facts error) (later : 0 < errorOrder error) :
    ¬ (¬ (fromFacts facts).Valid ∨
      ¬ Fvapi.Store.commandWellFormed (fromFacts facts) (fromCommand command) ∨
      ¬ Fvapi.Store.commandStructure (fromState state) (fromFacts facts)
        (fromCommand command)) := by
  have excluded := firstFailureExcludes first (other := .invalid) later
  have wellFormed : commandWellFormed facts command := by
    by_cases good : commandWellFormed facts command
    · exact good
    · exact False.elim (excluded (Fails.invalid (Or.inl good)))
  have structural : commandStructure state facts command := by
    by_cases good : commandStructure state facts command
    · exact good
    · exact False.elim (excluded (Fails.invalid (Or.inr good)))
  have nativeFacts : (fromFacts facts).Valid := by
    apply (factsValidExact _).mpr
    simpa only [factsSpecRoundTrip] using valid
  have nativeWellFormed : Fvapi.Store.commandWellFormed (fromFacts facts)
      (fromCommand command) := by
    apply (commandWellFormedExact _ _).mpr
    simpa only [factsSpecRoundTrip, commandSpecRoundTrip] using wellFormed
  exact fun failure => failure.elim (fun failed => failed nativeFacts)
    (fun failure => failure.elim (fun failed => failed nativeWellFormed)
      (fun failed => failed ((commandStructureFrom state facts command).mpr structural)))

private theorem nativeBindingOfFirst {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {error : Error} (first : FirstFailure policy state command facts error)
    (later : 10 < errorOrder error) :
    Fvapi.Store.callerBindings (fromState state) (fromCommand command) := by
  apply (callerBindingsFrom state command).mpr
  by_cases bound : callerBindings state command
  · exact bound
  · exact False.elim (firstFailureExcludes first (other := .callerReference) later
      (Fails.binding bound))

private theorem nativeBasisOfFirst {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {error : Error} (first : FirstFailure policy state command facts error)
    (later : 20 < errorOrder error) :
    ¬ Fvapi.Store.basisInvalid (fromState state) (fromCommand command) :=
  fun failed => firstFailureExcludes first (other := .staleBasis) later
    (Fails.basis ((basisInvalidFrom state command).mp failed))

private theorem nativeMissingOfFirst {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {error : Error} (first : FirstFailure policy state command facts error)
    (later : 31 < errorOrder error) :
    Fvapi.Store.missing (fromState state) (fromCommand command) = none := by
  apply (missingNoneFrom policy state command facts).mpr
  exact ⟨firstFailureExcludes first (by change 30 < _; omega), firstFailureExcludes first later⟩

private theorem nativeConflictsOfFirst {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {error : Error} (first : FirstFailure policy state command facts error)
    (later : 41 < errorOrder error) :
    Fvapi.Store.conflicts (fromState state) (fromCommand command) = none := by
  apply (conflictsNoneFrom policy state command facts).mpr
  exact ⟨firstFailureExcludes first (by change 40 < _; omega), firstFailureExcludes first later⟩

private theorem nativeIntentOfFirst {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {error : Error} (first : FirstFailure policy state command facts error)
    (later : 50 < errorOrder error) :
    Fvapi.Store.mismatchedIntent (fromState state) (fromCommand command) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun failed => firstFailureExcludes first (other := .idempotencyMismatch) later
    ((mismatchedIntentFrom policy state command facts).mp failed)

private theorem nativeOwnerOfFirst (implementation : Fvapi.Store.OwnerPolicy)
    {policy : OwnerPolicy} (bridge : OwnerBridge implementation policy) {state : State}
    {command : Command} {facts : Facts} {error : Error}
    (first : FirstFailure policy state command facts error) (later : 60 < errorOrder error) :
    Fvapi.Store.ownerAllowed implementation (fromState state) (fromCommand command) := by
  apply (ownerAllowedFrom implementation policy bridge state command).mpr
  by_cases allowed : ownerAllowed policy state command
  · exact allowed
  · exact False.elim (firstFailureExcludes first (other := .ownerRejected) later
      (Fails.owner allowed))

private theorem commandAllocationOfFailure (state : State) (command : Command) (facts : Facts)
    (error : AllocationError) (valid : facts.Valid)
    (failed : Allocations state command facts (.error error)) :
    (Fvapi.Store.allocateCommand (fromState state) (fromCommand command) (fromFacts facts)).1 =
      .error (fromAllocationError error) := by
  have nativeValid : (toFacts (fromFacts facts)).Valid := by
    simpa only [factsSpecRoundTrip] using valid
  have nativeRelation : Allocations (toState (fromState state)) (toCommand (fromCommand command))
      (toFacts (fromFacts facts)) (.error error) := by
    simpa only [stateSpecRoundTrip, commandSpecRoundTrip, factsSpecRoundTrip] using failed
  have resolved := (commandAllocationExact (fromState state) (fromCommand command) (fromFacts facts)
    nativeValid (.error error)).mpr nativeRelation
  cases outcome : (Fvapi.Store.allocateCommand (fromState state) (fromCommand command)
      (fromFacts facts)).1 with
  | error allocated =>
    have equal : toAllocationError allocated = error := by
      simpa only [outcome, Except.mapError, Except.map, Except.error.injEq] using resolved
    apply congrArg Except.error
    simpa only [allocationErrorRoundTrip] using congrArg fromAllocationError equal
  | ok allocated => simp only [outcome, Except.mapError, Except.map, reduceCtorEq] at resolved

theorem rejectedProposalComputes (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) :
    RejectedProposalComputes implementation policy := by
  intro state command facts error stateValid factsValid first
  cases error
  case invalid => exact privateApplyRejectedInvalid implementation policy state command facts first
  all_goals
    have initial := nativeInitialOfFirst factsValid first
      (by simp only [errorOrder, errorRank]; omega)
    unfold privateApplyProjection Fvapi.Store.typedProposal
    rw [ite_eq_right initial]
  case callerReference =>
    have binding : ¬ Fvapi.Store.callerBindings (fromState state) (fromCommand command) := by
      intro bound
      cases first.1 with
      | binding failed => exact failed ((callerBindingsFrom state command).mp bound)
    simp [binding, Except.map, Except.mapError, toError]
  all_goals have binding := nativeBindingOfFirst first (by simp only [errorOrder, errorRank]; omega)
  all_goals rw [ite_eq_right (fun failed => failed binding)]
  case staleBasis =>
    have basis : Fvapi.Store.basisInvalid (fromState state) (fromCommand command) := by
      apply (basisInvalidFrom state command).mpr
      cases first.1 with
      | basis failed => exact failed
    simp [basis, Except.map, Except.mapError, toError]
  all_goals have basis := nativeBasisOfFirst first (by simp only [errorOrder, errorRank]; omega)
  all_goals rw [ite_eq_right basis]
  case missingEntry =>
    have missing := (missingEntryFrom policy state command facts).mpr first.1
    simp [missing, Except.map, Except.mapError, toError]
  case missingRow =>
    have missing := (missingRowFrom policy state command facts).mpr first.1
    simp [missing, Except.map, Except.mapError, toError]
  all_goals have missing := nativeMissingOfFirst first (by simp only [errorOrder, errorRank]; omega)
  all_goals rw [missing]
  case revisionConflict =>
    have conflicts := (conflictsRevisionFrom policy state command facts).mpr first.1
    simp [conflicts, Except.map, Except.mapError, toError]
  case duplicate =>
    have conflicts := (conflictsDuplicateFrom policy state command facts).mpr
      ⟨firstFailureExcludes first (by decide), first.1⟩
    simp [conflicts, Except.map, Except.mapError, toError]
  all_goals
    have conflicts := nativeConflictsOfFirst first (by simp only [errorOrder, errorRank]; omega)
    simp only [conflicts]
  case idempotencyMismatch =>
    have intent := (mismatchedIntentFrom policy state command facts).mpr first.1
    simp [intent, Except.map, Except.mapError, toError]
  all_goals have intent := nativeIntentOfFirst first (by simp only [errorOrder, errorRank]; omega)
  all_goals simp only [intent, Bool.false_eq_true, ite_false]
  case ownerRejected =>
    have owner : ¬ Fvapi.Store.ownerAllowed implementation (fromState state)
        (fromCommand command) := by
      intro allowed
      cases first.1 with
      | owner failed =>
        apply failed
        exact (ownerAllowedFrom implementation policy bridge state command).mp allowed
    simp [owner, Except.map, Except.mapError, toError]
  all_goals
    have owner := nativeOwnerOfFirst implementation bridge first
      (by simp only [errorOrder, errorRank]; omega)
    rw [ite_eq_right (fun failed => failed owner)]
  case entropyUnavailable =>
    have allocated : (Fvapi.Store.allocateCommand (fromState state) (fromCommand command)
        (fromFacts facts)).1 = .error .entropyUnavailable := by
      apply commandAllocationOfFailure state command facts .entropyUnavailable factsValid
      cases first.1 with
      | entropy failed => exact failed
    cases allocation : Fvapi.Store.allocateCommand (fromState state) (fromCommand command)
        (fromFacts facts) with
    | mk result remaining =>
      rw [allocation] at allocated
      simp only at allocated
      simp [allocated, Fvapi.Store.allocationError, Except.map, Except.mapError, toError]
  case collisionExhausted =>
    have allocated : (Fvapi.Store.allocateCommand (fromState state) (fromCommand command)
        (fromFacts facts)).1 = .error .collisionExhausted := by
      apply commandAllocationOfFailure state command facts .collisionExhausted factsValid
      cases first.1 with
      | collision failed => exact failed
    cases allocation : Fvapi.Store.allocateCommand (fromState state) (fromCommand command)
        (fromFacts facts) with
    | mk result remaining =>
      rw [allocation] at allocated
      simp only at allocated
      simp [allocated, Fvapi.Store.allocationError, Except.map, Except.mapError, toError]
  case overflow field =>
    have before (error : Error) (earlier : errorOrder error < 80) :
        ¬ Fails policy state command facts error := by
      apply firstFailureExcludes first
      apply Nat.lt_of_lt_of_le earlier
      simp only [errorOrder]
      omega
    have wellFormed : commandWellFormed facts command := by
      by_cases good : commandWellFormed facts command
      · exact good
      · exact False.elim (before .invalid (by decide) (Fails.invalid (Or.inl good)))
    obtain ⟨selection, allocation⟩ := allocationsTotal state command facts factsValid
    cases selection with
    | error error =>
      cases error with
      | entropyUnavailable =>
        exact False.elim (before .entropyUnavailable (by decide) (Fails.entropy allocation))
      | collisionExhausted =>
        exact False.elim (before .collisionExhausted (by decide) (Fails.collision allocation))
    | ok ids =>
      obtain ⟨next, result, success⟩ := successTotalBeforeOverflow stateValid allocation wellFormed
        (before .idempotencyMismatch (by decide)) (before .missingRow (by decide))
      have candidate : OverflowCandidate next command field := by
        cases first.1 with
        | entryExhausted equal exhausted => exact Or.inr ⟨_, equal, exhausted, rfl⟩
        | overflow otherAllocation otherSuccess overflow =>
          have idsEqual := Except.ok.inj (allocationsUnique allocation otherAllocation)
          cases idsEqual
          have same := (successUnique success otherSuccess).1
          exact Or.inl (same.symm ▸ overflow)
      obtain ⟨selected, overflowing, selectedCandidate, minimum⟩ :=
        overflowingSomeMinimum next command field candidate
      have selectedFailure : Fails policy state command facts (.overflow selected) := by
        rcases selectedCandidate with overflow | ⟨admission, equal, exhausted, fieldEqual⟩
        · exact Fails.overflow allocation success overflow
        · rw [fieldEqual]
          exact Fails.entryExhausted equal exhausted
      have fieldsEqual : field = selected := Error.overflow.inj
        (failureOrderInjective first.1 selectedFailure
          (Nat.le_antisymm (first.2 _ selectedFailure) minimum))
      subst selected
      have allocated := commandAllocationOfSelection state command facts ids factsValid allocation
      have proposed := proposeOfSuccess success
      cases allocationRun : Fvapi.Store.allocateCommand (fromState state) (fromCommand command)
          (fromFacts facts) with
      | mk chosen remaining =>
        rw [allocationRun] at allocated
        simp only at allocated
        cases allocated
        simp [proposed, overflowing, Except.map, Except.mapError, toError]

theorem privateApplyExact (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) :
    ∀ state command facts next result, state.Valid → facts.Valid →
      (privateApplyProjection implementation state command facts = (next, result) ↔
        Apply policy state command facts next result) :=
  privateApplyExactOfRejections implementation policy bridge
    (rejectedProposalComputes implementation policy bridge)

theorem publicFieldsExact (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (base : PureSurface) :
    ApplyExactFor policy (bindPublicFields implementation base) :=
  publicFieldsExactOfRejections implementation policy bridge base
    (rejectedProposalComputes implementation policy bridge)

theorem typedFieldsExactOfPreserves (preserves : FvapiSpec.StoreCoherence.ApplyPreserves)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (laws : policy.Laws) (base : PureSurface) :
    TypedProposalExactFor policy (bindPublicFields implementation (bindTypedFields implementation
      base)) :=
  typedFieldsExactOfApply implementation policy base
    (fun state command facts next result => preserves policy state command facts next result laws)
    (privateApplyExact implementation policy bridge)

#print axioms rejectedProposalComputes
#print axioms privateApplyExact
#print axioms publicFieldsExact
#print axioms typedFieldsExactOfPreserves

end FvapiProof.Store.Model
