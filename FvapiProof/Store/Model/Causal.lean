import FvapiProof.Store.Model.AuthorityExtend

namespace FvapiProof.Store.Model

open FvapiSpec.Store Fvapi.Json

theorem issueCausalBindings (state : State) (caller : String) (receipt : Value)
    (valid : state.Valid) (callerMatch : textAt receipt "caller_id" = caller) :
    CausalBindings (extend state "issue-reference" caller [] [] [] [] [] [] [receipt] []) := by
  have causal := valid.2.2.2.1
  have selectedFresh : ∀ event ∈ state.authority,
      LogicalRef.delivery (state.counters.operation + 1) ∉ event.roots := by
    intro event member rooted
    exact Authority.deliveryRootFresh valid (List.mem_flatMap.mpr ⟨event, member, rooted⟩)
  have receiptFresh : ∀ old ∈ state.deliveries, old.1 ≠ state.counters.operation + 1 := by
    intro old member
    exact Authority.freshDeliveryOperation valid member
  simp_all [CausalBindings, extend, List.mem_append, or_imp, forall_and]
  grind

theorem issueCounterBounds (state : State) (caller : String) (receipt : Value)
    (valid : state.Valid) (capacity : state.counters.operation < maxNumber) :
    ∀ pair ∈ counterPairs (extend state "issue-reference" caller [] [] [] [] [] [] [receipt] []),
      pair.2 ≤ maxNumber := by
  have bounds := valid.2.2.2.2.1
  simp only [counterPairs] at bounds
  simp [counterPairs, extend]
  simp at bounds
  omega

theorem issuePreserves (state : State) (caller : String) (receipt : Value)
    (valid : state.Valid) (callerValid : ScalarDenotes .token (.str caller))
    (callerMatch : textAt receipt "caller_id" = caller)
    (receiptValid : PayloadAdmissible .deliveryReceipt receipt)
    (capacity : state.counters.operation < maxNumber) :
    (extend state "issue-reference" caller [] [] [] [] [] [] [receipt] []).Valid := by
  have authority := Authority.issueAuthorityExact state caller receipt valid callerValid
  have causal := issueCausalBindings state caller receipt valid callerMatch
  have bounds := issueCounterBounds state caller receipt valid capacity
  simp_all [State.Valid, OpenMissHistoryUnique, OpenMissUnique, extend, currentRows,
    latestRow, allocatedIds, rowIds, answerIds,
    List.mem_append, or_imp, forall_and]
  grind

end FvapiProof.Store.Model
