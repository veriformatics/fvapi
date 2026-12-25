import FvapiProof.Store.Model.PreservesAuthority

namespace FvapiProof.Store.Model

open FvapiSpec.Store Fvapi.Json

theorem nodupAppendOne {α : Type} (items : List α) (value : α) (unique : items.Nodup)
    (fresh : value ∉ items) : (items ++ [value]).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨unique, by simp, ?_⟩
  intro old member added addedMember same
  have equal := List.mem_singleton.mp addedMember
  exact fresh ((same.trans equal) ▸ member)

theorem deliveryLogicalFresh {state : State} (valid : state.Valid) :
    LogicalRef.delivery (state.counters.operation + 1) ∉ logicalRefs state := by
  intro member
  exact Authority.deliveryRootFresh valid (valid.2.2.1.2.2.1.subset member)

theorem answerDeliveryAuthority (state : State) (valid : state.Valid) (tag : String)
    (context : Context) (route : String) (status : Nat) (outcome : String)
    (answer : Answer) (receipt : Value) (contextValid : context.Valid route)
    (tagValid : tag = "lookup-hit" ∨ tag = "check-answer")
    (unused : answer.id ∉ allocatedIds state) :
    AuthorityExact (extend state tag context.actor.caller
      [auditFor state context route status outcome] [] [] [] [answer] [] [receipt] []) := by
  apply extendAuthorityOfNewRoots state valid
  · simp [extend]
  · intro root member
    simp [extend, auditFor] at member
    rcases member with rfl | rfl | rfl
    · exact auditRootFresh valid
    · exact answerRootFresh unused
    · exact deliveryLogicalFresh valid
  · intro event member
    have same : event = ⟨state.counters.operation + 1, state.generation + 1, tag,
        context.actor.caller, [.audit (state.counters.request + 1),
          .answer answer.caller answer.id, .delivery (state.counters.operation + 1)]⟩ := by
      simpa [extend, auditFor] using member
    subst event
    refine ⟨by simp, contextCallerValid contextValid, ?_⟩
    rcases tagValid with rfl | rfl <;> rfl

theorem answerDeliveryCausal (state : State) (valid : state.Valid) (tag : String)
    (context : Context) (route : String) (status : Nat) (outcome : String)
    (answer : Answer) (receipt : Value) (caller : answer.caller = context.actor.caller)
    (request : answer.request = state.counters.request + 1)
    (unused : answer.id ∉ allocatedIds state)
    (receiptCaller : textAt receipt "caller_id" = context.actor.caller) :
    CausalBindings (extend state tag context.actor.caller
      [auditFor state context route status outcome] [] [] [] [answer] [] [receipt] []) := by
  have causal := valid.2.2.2.1
  have auditFresh : ∀ event ∈ state.authority,
      LogicalRef.audit (state.counters.request + 1) ∉ event.roots := by
    intro event member rooted
    exact logicalRootFresh valid (auditRootFresh valid)
      (List.mem_flatMap.mpr ⟨event, member, rooted⟩)
  have answerFresh : ∀ event ∈ state.authority,
      LogicalRef.answer answer.caller answer.id ∉ event.roots := by
    intro event member rooted
    exact logicalRootFresh valid (answerRootFresh unused)
      (List.mem_flatMap.mpr ⟨event, member, rooted⟩)
  have deliveryFresh : ∀ event ∈ state.authority,
      LogicalRef.delivery (state.counters.operation + 1) ∉ event.roots := by
    intro event member rooted
    exact Authority.deliveryRootFresh valid (List.mem_flatMap.mpr ⟨event, member, rooted⟩)
  have ordinalFresh : ∀ audit ∈ state.audits,
      audit.ordinal ≠ state.counters.request + 1 := by
    intro audit member
    have bound := auditOrdinalBound valid member
    omega
  have answerAbsent : ∀ old ∈ state.answers, old.id ≠ answer.id := by
    intro old member same
    exact unused (List.mem_append_right _ (List.mem_map.mpr ⟨old, member, same⟩))
  have receiptFresh : ∀ old ∈ state.deliveries, old.1 ≠ state.counters.operation + 1 := by
    intro old member
    exact Authority.freshDeliveryOperation valid member
  simp_all [CausalBindings, extend, auditFor, List.mem_append, or_imp, forall_and]
  grind

theorem answerDeliveryPreserves (state : State) (valid : state.Valid) (tag : String)
    (context : Context) (route : String) (status : Nat) (outcome : String)
    (answer : Answer) (receipt : Value) (contextValid : context.Valid route)
    (callerBound : context.CallerBound) (allowed : AuditAllowed route status outcome)
    (tagValid : tag = "lookup-hit" ∨ tag = "check-answer")
    (caller : answer.caller = context.actor.caller)
    (request : answer.request = state.counters.request + 1) (idValid : Hex 32 answer.id)
    (unused : answer.id ∉ allocatedIds state)
    (receiptValid : PayloadAdmissible .deliveryReceipt receipt)
    (receiptCaller : textAt receipt "caller_id" = context.actor.caller)
    (overflow : ∀ field, ¬ OverflowField (extend state tag context.actor.caller
      [auditFor state context route status outcome] [] [] [] [answer] [] [receipt] []) field) :
    (extend state tag context.actor.caller [auditFor state context route status outcome]
      [] [] [] [answer] [] [receipt] []).Valid := by
  have authority := answerDeliveryAuthority state valid tag context route status outcome
    answer receipt contextValid tagValid unused
  have causal := answerDeliveryCausal state valid tag context route status outcome answer receipt
    caller request unused receiptCaller
  have bounds := noOverflowCounters overflow
  have requestCount := valid.2.2.1.2.2.2.2.2.2.1
  obtain ⟨store, generation, _, _, _, originUnique, answerUnique, idsUnique, entriesUnique,
    rowSequence, auditSequence, idempotent, origins, rows, evolution, entries, admissions,
    deliveries, descriptors, audits, answers, history, founder, provision⟩ := valid
  refine ⟨store, generation, authority, causal, bounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, founder, ?_⟩
  all_goals simp only [extend, List.length_singleton, List.length_nil, Nat.add_zero,
    List.append_nil, List.map_nil]
  · exact originUnique
  · rw [List.map_append]
    apply nodupAppendOne _ _ answerUnique
    intro member
    obtain ⟨old, member, equal⟩ := List.mem_map.mp member
    exact unused (List.mem_append_right _ (List.mem_map.mpr
      ⟨old, member, (congrArg Prod.snd equal)⟩))
  · simpa [allocatedIds, rowIds, answerIds, List.map_append, List.append_assoc] using
      nodupAppendOne (allocatedIds state) answer.id idsUnique unused
  · exact entriesUnique
  · exact rowSequence
  · simp [List.map_append, auditFor, auditSequence, requestCount, List.range'_1_concat,
      Nat.add_comm]
  · exact idempotent
  · intro origin member
    obtain ⟨originValid, latest, audit, versions⟩ := origins origin member
    refine ⟨originValid, latest, ?_, versions⟩
    obtain ⟨witness, inside, ordinal, caller⟩ := audit
    exact ⟨witness, List.mem_append_left _ inside, ordinal, caller⟩
  · exact rows
  · exact evolution
  · exact entries
  · exact admissions
  · intro delivery member
    rcases List.mem_append.mp member with member | member
    · exact deliveries delivery member
    · have same : delivery = (state.counters.operation + 1, receipt) := by simpa using member
      subst delivery
      exact receiptValid
  · exact descriptors
  · intro audit member
    rcases List.mem_append.mp member with member | member
    · exact audits audit member
    · have same := List.mem_singleton.mp member
      subst audit
      exact ⟨contextValid, callerBound, allowed⟩
  · intro observed member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨idValid, audit, inside, ordinal, caller⟩ := answers observed member
      exact ⟨idValid, audit, List.mem_append_left _ inside, ordinal, caller⟩
    · have same := List.mem_singleton.mp member
      subst observed
      exact ⟨idValid, auditFor state context route status outcome,
        List.mem_append_right _ (by simp), request.symm, caller.symm⟩
  · exact history
  · intro event member isProvision
    rcases List.mem_append.mp member with member | member
    · exact provision event member isProvision
    · have same := List.mem_singleton.mp member
      subst event
      change tag = "provision" at isProvision
      have notProvision : tag ≠ "provision" := by rcases tagValid with rfl | rfl <;> decide
      exact False.elim (notProvision isProvision)

end FvapiProof.Store.Model
