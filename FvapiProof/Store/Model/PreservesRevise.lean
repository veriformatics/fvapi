import FvapiProof.Store.Model.PreservesRevision

namespace FvapiProof.Store.Model

open FvapiSpec.Store Fvapi.Json

theorem revisePreserves (state : State) (valid : state.Valid) (tag : String) (context : Context)
    (route : String) (status : Nat) (outcome : String) (old row : Row)
    (answersOption : Option Answer) (contextValid : context.Valid route)
    (callerBound : context.CallerBound)
    (allowed : AuditAllowed route status outcome) (tagNotProvision : tag ≠ "provision")
    (selected : latestRow state old.caller old.id = some old)
    (caller : row.caller = old.caller) (id : row.id = old.id)
    (rowCaller : row.caller = context.actor.caller)
    (revision : row.revision = old.revision + 1) (origin : row.origin = old.origin)
    (rowSeq : row.seq = state.counters.change + 1) (rowValidNew : row.Valid)
    (attempts : old.attempts <+: row.attempts)
    (resolved : old.resolved.isSome = true → old.resolved = row.resolved)
    (newResolution : ∀ res ∈ row.resolved, old.resolved = none →
      res.request = state.counters.request + 1)
    (newAnswers : ∀ answer ∈ answersOption, Hex 32 answer.id ∧
      answer.id ∉ allocatedIds state ∧ answer.caller = context.actor.caller ∧
        answer.request = state.counters.request + 1) :
    let next := extend state tag context.actor.caller [auditFor state context route status outcome]
      [] [row] [] answersOption.toList [] [] []
    (∀ event ∈ next.authority.drop state.authority.length, event.Valid) →
      (∀ field, ¬ OverflowField next field) → OpenMissHistoryUnique next → next.Valid := by
  intro next eventValid overflow history
  have oldMember := List.mem_reverse.mp (List.mem_of_find?_eq_some selected)
  have freshRow := rowRootFresh (rowSuccessorFresh valid selected caller id revision)
  have freshAudit := auditRootFresh valid
  have freshAnswers : ∀ answer ∈ answersOption,
      LogicalRef.answer answer.caller answer.id ∉ logicalRefs state := by
    intro answer member
    exact answerRootFresh (newAnswers answer member).2.1
  have authority : AuthorityExact next := by
    apply extendAuthorityOfNewRoots state valid
    · cases answersOption <;> simp [extend]
    · intro root member
      cases answersOption with
      | none =>
        simp [extend, auditFor] at member
        rcases member with rfl | rfl
        · exact freshAudit
        · exact freshRow
      | some answer =>
        simp [extend, auditFor] at member
        rcases member with rfl | rfl | rfl
        · exact freshAudit
        · exact freshRow
        · exact freshAnswers answer (by simp)
    · exact eventValid
  have causal : CausalBindings next := by
    have causal := valid.2.2.2.1
    have rootFresh : ∀ root, root ∉ logicalRefs state →
        ∀ event ∈ state.authority, root ∉ event.roots := by
      intro root fresh event member rooted
      exact logicalRootFresh valid fresh (List.mem_flatMap.mpr ⟨event, member, rooted⟩)
    have oldAuditFresh := rootFresh _ freshAudit
    have oldRowFresh := rootFresh _ freshRow
    have oldAnswerFresh : ∀ answer ∈ answersOption, ∀ event ∈ state.authority,
        LogicalRef.answer answer.caller answer.id ∉ event.roots := by
      intro answer member
      exact rootFresh _ (freshAnswers answer member)
    have ordinalFresh : ∀ audit ∈ state.audits,
        audit.ordinal ≠ state.counters.request + 1 := by
      intro audit member
      have bound := auditOrdinalBound valid member
      omega
    have versionFresh := rowSuccessorFresh valid selected caller id revision
    have answerAbsent : ∀ answer ∈ answersOption, ∀ old ∈ state.answers,
        old.id ≠ answer.id := by
      intro answer selected old member same
      exact (newAnswers answer selected).2.1
        (List.mem_append_right _ (List.mem_map.mpr ⟨old, member, same⟩))
    have resolutionCausal : ∀ res ∈ row.resolved,
        (∀ previous ∈ state.revisions ++ [row], previous.caller = row.caller →
          previous.id = row.id → previous.revision + 1 = row.revision →
            previous.resolved = none) → res.request = state.counters.request + 1 := by
      intro res member previous
      exact newResolution res member (previous old (List.mem_append_left _ oldMember)
        caller.symm id.symm revision.symm)
    cases answersOption <;>
      simp_all [next, CausalBindings, extend, auditFor, List.mem_append, or_imp, forall_and]
    all_goals grind
  have bounds := noOverflowCounters overflow
  obtain ⟨originHistory, rowHistory, evolutionHistory⟩ := successorRowHistory state valid old row
    selected caller id revision origin rowValidNew attempts resolved
  have requestCount := valid.2.2.1.2.2.2.2.2.2.1
  have changeCount := valid.2.2.1.2.2.2.2.2.2.2.2.1
  obtain ⟨store, generation, _, _, _, originUnique, answerUnique, idsUnique, entriesUnique,
    rowSequence, auditSequence, idempotent, origins, _, _, entries, admissions,
    deliveries, descriptors, audits, answers, _, founder, provision⟩ := valid
  refine ⟨store, generation, authority, causal, bounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, history, founder, ?_⟩
  all_goals simp only [next, extend, List.length_singleton, List.length_nil, Nat.add_zero,
    List.append_nil, List.map_nil]
  · exact originUnique
  · rw [List.map_append]
    apply List.nodup_append.mpr
    refine ⟨answerUnique, ?_, ?_⟩
    · cases answersOption <;> simp
    · intro old member added selected same
      obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
      obtain ⟨added, addedMember, rfl⟩ := List.mem_map.mp selected
      exact (newAnswers added (by simpa using addedMember)).2.1
        (List.mem_append_right _ (List.mem_map.mpr
          ⟨old, oldMember, congrArg Prod.snd same⟩))
  · cases answersOption with
    | none => simpa [allocatedIds, rowIds, answerIds] using idsUnique
    | some answer =>
      simpa [allocatedIds, rowIds, answerIds, List.map_append, List.append_assoc] using
        nodupAppendOne (allocatedIds state) answer.id idsUnique (newAnswers answer (by simp)).2.1
  · exact entriesUnique
  · simp [List.map_append, rowSeq, rowSequence, changeCount, List.range'_1_concat, Nat.add_comm]
  · simp [List.map_append, auditFor, auditSequence, requestCount,
      List.range'_1_concat, Nat.add_comm]
  · exact idempotent
  · intro observed member
    obtain ⟨originValid, _, audit, _⟩ := origins observed member
    obtain ⟨latest, versions⟩ := originHistory observed member
    refine ⟨originValid, latest, ?_, versions⟩
    obtain ⟨witness, inside, ordinal, caller⟩ := audit
    exact ⟨witness, List.mem_append_left _ inside, ordinal, caller⟩
  · exact rowHistory
  · exact evolutionHistory
  · exact entries
  · exact admissions
  · exact deliveries
  · exact descriptors
  · intro audit member
    rcases List.mem_append.mp member with member | member
    · exact audits audit member
    · have same := List.mem_singleton.mp member
      subst audit
      exact ⟨contextValid, callerBound, allowed⟩
  · intro answer member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨idValid, audit, inside, ordinal, caller⟩ := answers answer member
      exact ⟨idValid, audit, List.mem_append_left _ inside, ordinal, caller⟩
    · obtain ⟨idValid, _, caller, request⟩ := newAnswers answer (by simpa using member)
      exact ⟨idValid, auditFor state context route status outcome,
        List.mem_append_right _ (by simp), request.symm, caller.symm⟩
  · intro event member isProvision
    rcases List.mem_append.mp member with member | member
    · exact provision event member isProvision
    · have same := List.mem_singleton.mp member
      subst event
      exact False.elim (tagNotProvision isProvision)

end FvapiProof.Store.Model
