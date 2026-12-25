import FvapiProof.Store.Model.PreservesAdmit

namespace FvapiProof.Store.Model

open FvapiSpec.Store Fvapi.Json

theorem selectionPairFresh {state : State} {command : Command} {facts : Facts} {ids : Selection}
    (allocation : Allocations state command facts (.ok ids)) {row answer : String}
    (rowAt : ids.row = some row) (answerAt : ids.answer = some answer) :
    answer ∉ row :: allocatedIds state := by
  cases allocation with
  | none _ _ => cases rowAt
  | row _ _ _ => cases answerAt
  | answer _ _ _ => cases rowAt
  | both _ _ _ allocated =>
    cases rowAt
    cases answerAt
    obtain ⟨_, _, _, fresh⟩ := allocationConsumes allocated
    exact (fresh _ rfl).2

theorem applyPreservesWithoutLaws :
    ∀ policy state command facts next result, state.Valid → facts.Valid →
      Apply policy state command facts next result → next.Valid := by
  intro policy state command facts next result valid factsValid relation
  have original := relation
  cases relation with
  | rejected => exact valid
  | accepted noFailure allocation success =>
    obtain ⟨wellFormed, structural, bindings, basisGuard, ownerGuard, overflow⟩ :=
      acceptedGuards original
    have history := applyOpenMissHistory valid original
    cases success with
    | requestNew rowAt unusedKey originAt rowAtDef =>
      rename_i ids context intent key id origin row
      subst origin row
      obtain ⟨contextValid, intentValid, keyValid, nowBound⟩ := wellFormed
      have fresh := selectionRowFresh allocation rowAt
      have replayNone : requestReplay state context key = none := by
        cases key with
        | none => rfl
        | some key => simpa [requestReplay] using unusedKey key (by simp)
      have time := structural (by simp [replayNone])
      have requestBound : state.counters.request + 1 ≤ maxNumber :=
        noOverflowCounters overflow ("request", state.counters.request + 1)
          (by simp [counterPairs, extend])
      have originValid : (newOrigin state context id .request (intentKeys intent)
          (some intent) key).Valid := by
        refine ⟨fresh.1, ?_, contextCallerValid contextValid, contextValid.2.1,
          by simp [newOrigin], requestBound, ?_⟩
        · simpa [Keys.Valid, intentKeys, newOrigin] using intentValid.2.1
        · exact ⟨intent, rfl, intentValid, rfl, keyValid⟩
      apply createPreserves state valid "request-created" context "request" 202 "queued"
        (newOrigin state context id .request (intentKeys intent) (some intent) key) facts.now none
        contextValid bindings (by simp [AuditAllowed]) originValid rfl rfl
        (by simp [newOrigin]) (by decide) time factsValid.1 fresh.2
      · intro old member k caller oldRequest _ oldKey newKey
        change key = some k at newKey
        change old.caller = context.actor.caller at caller
        have found := requestOriginSelected state valid old member oldRequest k oldKey
        have absent := unusedKey k (by simp [newKey])
        rw [caller, absent] at found
        cases found
      · simp
      · intro event member
        simp [extend, auditFor, newOrigin, firstRow] at member
        subst event
        exact ⟨by simp, contextCallerValid contextValid, rfl⟩
      · exact overflow
      · exact history
    | requestReplay found sameIntent selected =>
      exact auditOnlyPreserves state valid "request-replay" _ "request" 202 "replay"
        wellFormed.1 bindings (by simp [AuditAllowed]) (Or.inl rfl) overflow
    | lookupHit selected receiptAt answerAt answerDef =>
      rename_i ids request entry id receipt answer
      subst answer
      have fresh := selectionAnswerFresh allocation answerAt
      exact answerDeliveryPreserves state valid "lookup-hit" request.context "lookup" 200 "hit"
        _ receipt wellFormed.1 bindings.1 (by simp [AuditAllowed]) (Or.inl rfl) rfl rfl fresh.1
        fresh.2
        (wellFormed.2.2.2.2.2.1 receipt (by simp [receiptAt]))
        (bindings.2.1 receipt (by simp [receiptAt])).1.1 overflow
    | missNew selected absent rowAt answerAt originDef rowDef answerDef =>
      rename_i ids request rowId answerId origin row answer
      subst origin row answer
      have rowFresh := selectionRowFresh allocation rowAt
      have answerFresh := selectionAnswerFresh allocation answerAt
      have pairFresh := selectionPairFresh allocation rowAt answerAt
      have contextValid := wellFormed.1
      have requestBound : state.counters.request + 1 ≤ maxNumber :=
        noOverflowCounters overflow ("request", state.counters.request + 1)
          (by simp [counterPairs, extend])
      have originValid :
          (newOrigin state request.context rowId .miss request.keys none none).Valid :=
        ⟨rowFresh.1, wellFormed.2.1, contextCallerValid contextValid, contextValid.2.1,
          by simp [newOrigin], requestBound, rfl, rfl, wellFormed.2.2.1⟩
      apply createPreserves state valid "lookup-miss-new" request.context "lookup" 404 "miss"
        (newOrigin state request.context rowId .miss request.keys none none) facts.now (some _)
        contextValid bindings.1 (by simp [AuditAllowed]) originValid rfl rfl
        (by simp [newOrigin]) (by decide) structural.1 factsValid.1 rowFresh.2
      · intro old member key caller oldRequest impossible
        cases impossible
      · intro answer member
        have same : answer = Answer.mk request.context.actor.caller answerId
            (state.counters.request + 1) facts.now request.basis (.lookup request.keys none) := by
          simpa [eq_comm] using member
        subst answer
        exact ⟨answerFresh.1, pairFresh, rfl, rfl⟩
      · intro event member
        simp [extend, auditFor, newOrigin, firstRow] at member
        subst event
        exact ⟨by simp, contextCallerValid contextValid, rfl⟩
      · exact overflow
      · exact history
    | missCoalesce selected found answerAt rowDef answerDef =>
      rename_i ids request old row id answer
      subst row answer
      have properties := List.find?_some found
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at properties
      have oldCurrent := List.mem_of_find?_eq_some found
      have oldMember := (List.mem_filter.mp oldCurrent).1
      have oldValid := rowValid valid oldMember
      have selectedOld := currentRowSelected state valid old oldCurrent
      have time := structural.2 old (by simp [found])
      have nowBound := factsValid.1
      have shape : (incrementMiss state old facts.now).Shape := by
        have oldShape := oldValid.1
        have miss := properties.1.1.2
        simp_all [Row.Shape, incrementMiss]
        grind
      have seqBound : state.counters.change + 1 ≤ maxNumber :=
        noOverflowCounters overflow ("change", state.counters.change + 1)
          (by simp [counterPairs, extend])
      have newRowValid := successorRowValid oldValid shape seqBound
        (after := _) (extra := none) (by simp [extend]) overflow
        (by simp [incrementMiss]) (by simp)
      have fresh := selectionAnswerFresh allocation answerAt
      apply revisePreserves state valid "lookup-miss-coalesce" request.context "lookup" 404 "miss"
        old (incrementMiss state old facts.now) (some _) wellFormed.1 bindings.1
        (by simp [AuditAllowed])
        (by decide) selectedOld rfl rfl properties.1.1.1 rfl rfl rfl newRowValid
        (by simp [incrementMiss]) (fun _ => rfl)
      · intro res member none
        simp [incrementMiss, none] at member
      · intro answer member
        have same : answer = Answer.mk request.context.actor.caller id
            (state.counters.request + 1) facts.now request.basis (.lookup request.keys none) := by
          simpa [eq_comm] using member
        subst answer
        exact ⟨fresh.1, fresh.2, rfl, rfl⟩
      · intro event member
        simp [extend, auditFor, incrementMiss] at member
        subst event
        exact ⟨by simp, contextCallerValid wellFormed.1, rfl⟩
      · exact overflow
      · exact history
    | check answerAt answerDef outcomeDef =>
      rename_i ids request id answer outcome
      subst answer outcome
      have fresh := selectionAnswerFresh allocation answerAt
      apply answerDeliveryPreserves state valid "check-answer" request.context "check" 200 _
        _ request.issuance wellFormed.1 bindings.1 _ (Or.inr rfl) rfl rfl fresh.1 fresh.2
        wellFormed.2.2.2.2.2.2.1 bindings.2.1.1 overflow
      by_cases failed : request.verification = .failed <;> cases accepted : request.accept <;>
        simp [failed, AuditAllowed]
    | update selected rowDef =>
      rename_i ids request old row
      subst row
      obtain ⟨oldCurrent, oldCaller, oldId⟩ := selectedCurrentRow state
        request.context.actor.caller request.id old selected
      have oldMember := (List.mem_filter.mp oldCurrent).1
      have oldValid := rowValid valid oldMember
      have selectedOld := currentRowSelected state valid old oldCurrent
      obtain ⟨_, retained, _, evolution, resolution, _, shape, resolveOnce⟩ :=
        structural.2 old (by simp [selected])
      have seqBound : state.counters.change + 1 ≤ maxNumber :=
        noOverflowCounters overflow ("change", state.counters.change + 1)
          (by simp [counterPairs, extend])
      have newRowValid := successorRowValid oldValid shape seqBound
        (after := _) (by simp [extend]) overflow rfl evolution
      apply revisePreserves state valid "row-update" request.context request.action 200
        "row_updated"
        old (updateRow state old request facts.now) none wellFormed.1 bindings
        (by simp [AuditAllowed, wellFormed.2.2.1]) (by decide) selectedOld rfl rfl oldCaller
        rfl rfl rfl
        newRowValid (List.prefix_append _ _) (fun someResolution => (retained someResolution).symm)
        resolution (by simp)
      · intro event member
        simp [extend, auditFor, updateRow] at member
        subst event
        exact ⟨by simp, contextCallerValid wellFormed.1, rfl⟩
      · exact overflow
      · exact history
    | admit joined => exact admissionPreserves valid noFailure allocation joined
    | issue =>
      apply issuePreserves state _ _ valid wellFormed.1 wellFormed.2.2 wellFormed.2.1
      have bound := noOverflowCounters overflow ("operation", state.counters.operation + 1)
        (by simp [counterPairs, extend])
      omega
    | failure =>
      exact auditOnlyPreserves state valid "semantic-failure" _ _ _ _ wellFormed.1
        bindings wellFormed.2.1 (Or.inr rfl) overflow
    | provisionNew absent =>
      exact provisionPreserves state valid _ _ wellFormed.1 wellFormed.2.1 wellFormed.2.2
        bindings absent overflow
    | provisionExisting => exact valid
    | noop => exact valid

theorem applyPreserves : FvapiSpec.StoreCoherence.ApplyPreserves := by
  intro policy state command facts next result _ valid factsValid relation
  exact applyPreservesWithoutLaws policy state command facts next result valid factsValid relation

theorem batchModelExact : FvapiSpec.StoreCoherence.BatchModelExact :=
  batchModelExactOfPreserves applyPreserves

end FvapiProof.Store.Model
