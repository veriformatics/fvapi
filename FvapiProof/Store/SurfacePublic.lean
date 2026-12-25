import FvapiProof.Store.Model.Batch

namespace FvapiProof.Store.Model

open FvapiSpec.Store

theorem publicDecisionUniqueOfVisit (policy : OwnerPolicy) (hash : Hash) (input : CheckedInput)
    (visitUnique : ∀ roots first firstReads second secondReads,
      VisitList hash input.objects [] roots first firstReads →
      VisitList hash input.objects [] roots second secondReads →
      first = second ∧ firstReads = secondReads)
    {first second : Except DecisionError Effect} {firstReads secondReads : List ObjectKey}
    (left : PublicDecision policy hash input first firstReads)
    (right : PublicDecision policy hash input second secondReads) :
    first = second ∧ firstReads = secondReads := by
  cases left <;> cases right <;> grind [applyUnique]

theorem publicSerialUniqueOfDecision (policy : OwnerPolicy) (hash : Hash)
    (decisionUnique : ∀ input first firstReads second secondReads,
      PublicDecision policy hash input first firstReads →
      PublicDecision policy hash input second secondReads → first = second)
    {state first second : State} {inputs : List CheckedInput}
    {firstResults secondResults : List (Except DecisionError Result)}
    (left : PublicSerial policy hash state inputs first firstResults)
    (right : PublicSerial policy hash state inputs second secondResults) :
    first = second ∧ firstResults = secondResults := by
  induction left generalizing second secondResults with
  | nil => cases right; exact ⟨rfl, rfl⟩
  | rejected decision serial ih =>
    cases right with
    | rejected otherDecision otherSerial =>
      have errors := decisionUnique _ _ _ _ _ decision otherDecision
      cases errors
      rcases ih otherSerial with ⟨states, results⟩
      exact ⟨states, congrArg (fun tail => _ :: tail) results⟩
    | accepted otherDecision _ =>
      have impossible := decisionUnique _ _ _ _ _ decision otherDecision
      cases impossible
  | accepted decision serial ih =>
    cases right with
    | rejected otherDecision _ =>
      have impossible := decisionUnique _ _ _ _ _ decision otherDecision
      cases impossible
    | accepted otherDecision otherSerial =>
      have effects := decisionUnique _ _ _ _ _ decision otherDecision
      cases effects
      rcases ih otherSerial with ⟨states, results⟩
      exact ⟨states, congrArg (fun tail => _ :: tail) results⟩

theorem publicBatchUniqueOfDecision (policy : OwnerPolicy) (hash : Hash)
    (decisionUnique : ∀ input first firstReads second secondReads,
      PublicDecision policy hash input first firstReads →
      PublicDecision policy hash input second secondReads → first = second)
    {state first second : State} {inputs : List CheckedInput}
    {firstResults secondResults : List (Except DecisionError Result)}
    (left : PublicBatch policy hash state inputs first firstResults)
    (right : PublicBatch policy hash state inputs second secondResults) :
    first = second ∧ firstResults = secondResults := by
  cases left <;> cases right <;> grind [publicSerialUniqueOfDecision]

end FvapiProof.Store.Model
