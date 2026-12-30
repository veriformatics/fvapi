import FvapiProof.Store.SurfaceApply
import FvapiProof.Store.SurfacePublic
import FvapiProof.Store.Formats.Construction
import FvapiProof.Store.TraversalTotal

open private Fvapi.Store.typedProposal Fvapi.Store.checkedWith from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel FvapiSpec.Store.Formats

def decisionError : Fvapi.Store.DecisionError → DecisionError
  | .semantic error => .semantic (toError error)
  | .object error => .object (Convert.error error)

def decisionEffect (effect : Fvapi.Store.Effect) : Effect :=
  ⟨toState effect.state, toResult effect.result⟩

def decisionOutcome (outcome : Except Fvapi.Store.DecisionError Fvapi.Store.Effect) :
    Except DecisionError Effect := (outcome.mapError decisionError).map decisionEffect

/-- Actual pipeline composition: one typed relation + the two named independent refinements. -/
theorem decideSoundOfProposal (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (hash : Fvapi.Store.Hash) (input : Fvapi.Store.CheckedInput) (proposal : Fvapi.Store.State)
    (result : Except Fvapi.Store.Error Fvapi.Store.Result) (remaining : List Fvapi.Store.Entropy)
    (computed : Fvapi.Store.typedProposal implementation input.before input.command input.facts =
      (proposal, result, remaining))
    (specified : Apply policy (toState input.before) (toCommand input.command) (toFacts input.facts)
      (toState proposal) ((result.mapError toError).map toResult)) :
    PublicDecision policy (Convert.hash hash) (Convert.checkedInput input)
      (decisionOutcome (Fvapi.Store.decide implementation hash input).outcome)
      ((Fvapi.Store.decide implementation hash input).reads.map Convert.key) := by
  unfold Convert.checkedInput
  unfold Fvapi.Store.decide Fvapi.Store.checkedWith
  rw [computed]
  cases result with
  | error error =>
    have relation : Apply policy (toState input.before) (toCommand input.command)
        (toFacts input.facts)
        (toState proposal) (.error (toError error)) := by
      simpa only [Except.mapError, Except.map] using specified
    have identity := FvapiProof.Store.rejectionIdentity _ _ _ _ _ _ relation
    apply PublicDecision.semanticError
    simpa only [identity] using relation
  | ok result =>
    have relation : Apply policy (toState input.before) (toCommand input.command)
        (toFacts input.facts)
        (toState proposal) (.ok (toResult result)) := by
      simpa only [Except.mapError, Except.map] using specified
    cases traversed : Fvapi.Store.visitList hash input.objects []
        (Fvapi.Store.candidateRoots input proposal) with
    | mk loaded reads =>
      have visited := (FvapiProof.Store.Traversal.visit_list_exact hash input.objects []
        (Fvapi.Store.candidateRoots input proposal) loaded reads).mp traversed
      rw [← FvapiProof.Store.Formats.candidate_roots_exact] at visited
      dsimp only
      cases loaded with
      | error error =>
        simp only [traversed]
        apply PublicDecision.objectError relation
        simpa only [Convert.checkedInput, Convert.cache, List.map_nil, Except.mapError, Except.map]
          using visited
      | ok cache =>
        simp only [traversed]
        by_cases accepted : Fvapi.Store.constructionValid hash input proposal cache = true
        · simp only [ite_eq_left accepted]
          apply PublicDecision.effect relation
          · simpa only [Convert.checkedInput, Convert.cache, List.map_nil, Except.mapError,
              Except.map] using visited
          · simpa only [Convert.checkedInput, Convert.cache] using
              (FvapiProof.Store.Formats.construction_exact hash input proposal cache).mp accepted
        · simp only [ite_eq_right accepted]
          apply PublicDecision.constructionError relation
          · simpa only [Convert.checkedInput, Convert.cache, List.map_nil, Except.mapError,
              Except.map] using visited
          · intro valid
            apply accepted
            apply (FvapiProof.Store.Formats.construction_exact hash input proposal cache).mpr
            simpa only [Convert.checkedInput, Convert.cache] using valid

theorem actualPublicDecisionUnique (policy : OwnerPolicy) (hash : Fvapi.Store.Hash)
    (input : Fvapi.Store.CheckedInput)
    {left right : Except DecisionError Effect} {leftReads rightReads : List ObjectKey}
    (first : PublicDecision policy (Convert.hash hash) (Convert.checkedInput input) left leftReads)
    (second : PublicDecision policy (Convert.hash hash) (Convert.checkedInput input)
      right rightReads) :
    left = right ∧ leftReads = rightReads := by
  apply publicDecisionUniqueOfVisit policy (Convert.hash hash) (Convert.checkedInput input) ?_
    first second
  intro roots left leftReads right rightReads firstVisit secondVisit
  exact FvapiProof.Store.Traversal.visit_list_deterministic _ _ _ _ _ _ _ _ firstVisit secondVisit

theorem decideExactOfProposal (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (hash : Fvapi.Store.Hash) (input : Fvapi.Store.CheckedInput) (proposal : Fvapi.Store.State)
    (result : Except Fvapi.Store.Error Fvapi.Store.Result) (remaining : List Fvapi.Store.Entropy)
    (computed : Fvapi.Store.typedProposal implementation input.before input.command input.facts =
      (proposal, result, remaining))
    (specified : Apply policy (toState input.before) (toCommand input.command) (toFacts input.facts)
      (toState proposal) ((result.mapError toError).map toResult))
    (outcome : Except DecisionError Effect) (reads : List ObjectKey) :
    (decisionOutcome (Fvapi.Store.decide implementation hash input).outcome,
      (Fvapi.Store.decide implementation hash input).reads.map Convert.key) = (outcome, reads) ↔
      PublicDecision policy (Convert.hash hash) (Convert.checkedInput input) outcome reads := by
  have actual := decideSoundOfProposal implementation policy hash input proposal result remaining
    computed specified
  constructor
  · intro equal
    have outcomes : decisionOutcome (Fvapi.Store.decide implementation hash input).outcome =
        outcome := congrArg Prod.fst equal
    have traces : (Fvapi.Store.decide implementation hash input).reads.map Convert.key = reads :=
      congrArg Prod.snd equal
    rw [outcomes, traces] at actual
    exact actual
  · intro specifiedDecision
    have same := actualPublicDecisionUnique policy hash input actual specifiedDecision
    exact Prod.ext same.1 same.2

theorem decideExactOfPrivateApply (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (single : ∀ state command facts next result, state.Valid → facts.Valid →
      (privateApplyProjection implementation state command facts = (next, result) ↔
        Apply policy state command facts next result))
    (hash : Fvapi.Store.Hash) (input : Fvapi.Store.CheckedInput)
    (beforeValid : (toState input.before).Valid) (factsValid : (toFacts input.facts).Valid)
    (outcome : Except DecisionError Effect) (reads : List ObjectKey) :
    (decisionOutcome (Fvapi.Store.decide implementation hash input).outcome,
      (Fvapi.Store.decide implementation hash input).reads.map Convert.key) = (outcome, reads) ↔
      PublicDecision policy (Convert.hash hash) (Convert.checkedInput input) outcome reads := by
  cases computed : Fvapi.Store.typedProposal implementation input.before input.command
      input.facts with
  | mk proposal tail =>
    rcases tail with ⟨result, remaining⟩
    have calculation : privateApplyProjection implementation (toState input.before)
        (toCommand input.command) (toFacts input.facts) =
        (toState proposal, (result.map toResult).mapError toError) := by
      simp only [privateApplyProjection, stateRoundTrip, commandRoundTrip, factsRoundTrip, computed]
    have specified := (single _ _ _ _ _ beforeValid factsValid).mp calculation
    have commute : (result.map toResult).mapError toError =
        (result.mapError toError).map toResult := by cases result <;> rfl
    rw [commute] at specified
    exact decideExactOfProposal implementation policy hash input proposal result remaining
      computed specified outcome reads

end FvapiProof.Store.Model
