import FvapiProof.Store.Model.PreservesAnswer

namespace FvapiProof.Store.Model

open FvapiSpec.Store Fvapi.Json

theorem rangeAppendOne (count : Nat) :
    List.range' 1 count ++ [1 + count] = List.range' 1 (1 + count) := by
  simpa only [Nat.add_comm] using (List.range'_1_concat (s := 1) (n := count)).symm

theorem firstRowValid (state : State) (origin : Origin) (now : Nat)
    (valid : origin.Valid) (time : origin.created ≤ now) (nowBound : now ≤ maxNumber)
    (change : state.counters.change + 1 ≤ maxNumber) :
    (firstRow state origin now).Valid := by
  obtain ⟨idValid, _, _, _, _, _, _⟩ := valid
  have oneBound : 1 ≤ maxNumber := by decide
  simp [Row.Valid, Row.Shape, firstRow, idValid, time, nowBound, change,
    AttemptHistoryFrom, oneBound]

theorem nodupInsertOne {α : Type} [DecidableEq α] (left right : List α) (value : α)
    (unique : (left ++ right).Nodup) (fresh : value ∉ left ++ right) :
    (left ++ [value] ++ right).Nodup := by
  have permutation : (left ++ [value] ++ right).Perm ((left ++ right) ++ [value]) := by
    apply List.perm_iff_count.mpr
    intro item
    by_cases equal : value = item <;>
      simp [List.count_append, equal]
  exact (nodupAppendOne _ _ unique fresh).perm permutation.symm

theorem unusedOriginId {state : State} {id : String} (fresh : id ∉ allocatedIds state) :
    ∀ origin ∈ state.origins, origin.id ≠ id := by
  intro origin member equal
  exact fresh (List.mem_append_left _ (List.mem_map.mpr ⟨origin, member, equal⟩))

theorem unusedRowId {state : State} {id : String} (valid : state.Valid)
    (fresh : id ∉ allocatedIds state) : ∀ row ∈ state.revisions, row.id ≠ id := by
  intro row member equal
  have shape := (rowValid valid member).1
  exact unusedOriginId fresh row.origin (rowOriginMember valid member)
    (shape.2.1.symm.trans equal)

theorem createPreserves (state : State) (valid : state.Valid) (tag : String) (context : Context)
    (route : String) (status : Nat) (outcome : String) (origin : Origin) (now : Nat)
    (answersOption : Option Answer) (contextValid : context.Valid route)
    (callerBound : context.CallerBound)
    (allowed : AuditAllowed route status outcome) (originValid : origin.Valid)
    (originCaller : origin.caller = context.actor.caller)
    (originRequest : origin.request = state.counters.request + 1)
    (originTag : origin.kind = .request ↔ tag = "request-created")
    (tagNotProvision : tag ≠ "provision") (time : origin.created ≤ now)
    (nowBound : now ≤ maxNumber) (unused : origin.id ∉ allocatedIds state)
    (idempotentFresh : ∀ old ∈ state.origins, ∀ key, old.caller = origin.caller →
      old.kind = .request → origin.kind = .request → old.idempotency = some key →
        origin.idempotency = some key → False)
    (newAnswers : ∀ answer ∈ answersOption, Hex 32 answer.id ∧
      answer.id ∉ origin.id :: allocatedIds state ∧ answer.caller = context.actor.caller ∧
        answer.request = state.counters.request + 1) :
    let row := firstRow state origin now
    let next := extend state tag context.actor.caller [auditFor state context route status outcome]
      [origin] [row] [] answersOption.toList [] [] []
    (∀ event ∈ next.authority.drop state.authority.length, event.Valid) →
      (∀ field, ¬ OverflowField next field) → OpenMissHistoryUnique next → next.Valid := by
  intro row next eventValid overflow history
  have originAbsent := unusedOriginId unused
  have rowAbsent := unusedRowId valid unused
  have freshOrigin := originRootFresh (caller := origin.caller) unused
  have freshRow := rowRootFresh (newRowFresh (row := row) valid unused)
  have freshAudit := auditRootFresh valid
  have freshAnswers : ∀ answer ∈ answersOption,
      LogicalRef.answer answer.caller answer.id ∉ logicalRefs state := by
    intro answer member
    exact answerRootFresh (fun inside => (newAnswers answer member).2.1
      (List.mem_cons_of_mem _ inside))
  have authority : AuthorityExact next := by
    apply extendAuthorityOfNewRoots state valid
    · cases answersOption <;> simp [extend]
    · intro root member
      cases answersOption with
      | none =>
        simp [extend, auditFor, row, firstRow] at member
        rcases member with rfl | rfl | rfl
        · exact freshAudit
        · exact freshOrigin
        · exact freshRow
      | some answer =>
        simp [extend, auditFor, row, firstRow] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact freshAudit
        · exact freshOrigin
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
    have oldOriginFresh := rootFresh _ freshOrigin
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
    have answerAbsent : ∀ answer ∈ answersOption, ∀ old ∈ state.answers,
        old.id ≠ answer.id := by
      intro answer selected old member same
      exact (newAnswers answer selected).2.1 (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.mpr ⟨old, member, same⟩)))
    cases answersOption <;>
      simp_all [next, row, CausalBindings, extend, auditFor, firstRow,
        List.mem_append, or_imp, forall_and]
    all_goals grind
  have bounds := noOverflowCounters overflow
  have changeBound : state.counters.change + 1 ≤ maxNumber := by
    exact bounds ("change", state.counters.change + 1) (by simp [next, extend, counterPairs])
  have newRowValid := firstRowValid state origin now originValid time nowBound changeBound
  have noRows : (state.revisions.filter fun r =>
      r.caller == origin.caller && r.id == origin.id) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r member
    simp [rowAbsent r member]
  have requestCount := valid.2.2.1.2.2.2.2.2.2.1
  have changeCount := valid.2.2.1.2.2.2.2.2.2.2.2.1
  obtain ⟨store, generation, _, _, _, originUnique, answerUnique, idsUnique, entriesUnique,
    rowSequence, auditSequence, idempotent, origins, rows, evolution, entries, admissions,
    deliveries, descriptors, audits, answers, _, founder, provision⟩ := valid
  refine ⟨store, generation, authority, causal, bounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, history, founder, ?_⟩
  all_goals simp only [next, extend, List.length_singleton, List.length_nil, Nat.add_zero,
    List.append_nil, List.map_nil]
  · rw [List.map_append]
    apply nodupAppendOne _ _ originUnique
    intro member
    obtain ⟨old, inside, same⟩ := List.mem_map.mp member
    exact originAbsent old inside (congrArg Prod.snd same)
  · rw [List.map_append]
    apply List.nodup_append.mpr
    refine ⟨answerUnique, ?_, ?_⟩
    · cases answersOption <;> simp
    · intro old member added selected same
      obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
      obtain ⟨added, addedMember, rfl⟩ := List.mem_map.mp selected
      have fresh := (newAnswers added (by simpa using addedMember)).2.1
      exact fresh (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨old, oldMember, congrArg Prod.snd same⟩)))
  · have inserted := nodupInsertOne (rowIds state) (answerIds state) origin.id idsUnique unused
    have combined : ((rowIds state ++ [origin.id] ++ answerIds state) ++
        answersOption.toList.map Answer.id).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨inserted, ?_, ?_⟩
      · cases answersOption <;> simp
      · intro old member added selected same
        obtain ⟨answer, answerMember, rfl⟩ := List.mem_map.mp selected
        have fresh := (newAnswers answer (by simpa using answerMember)).2.1
        apply fresh
        rw [same] at member
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with (old | equal) | old
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ old)
        · exact List.mem_cons.mpr (Or.inl equal)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ old)
    simpa [allocatedIds, rowIds, answerIds, List.map_append, List.append_assoc] using combined
  · exact entriesUnique
  · simp [List.map_append, row, firstRow, rowSequence, changeCount,
      List.range'_1_concat, Nat.add_comm]
  · simp [List.map_append, auditFor, auditSequence, requestCount,
      List.range'_1_concat, Nat.add_comm]
  · intro a aMember b bMember key caller aRequest bRequest aKey bKey
    rcases List.mem_append.mp aMember with aMember | aMember <;>
      rcases List.mem_append.mp bMember with bMember | bMember
    · exact idempotent a aMember b bMember key caller aRequest bRequest aKey bKey
    · have same := List.mem_singleton.mp bMember
      subst b
      exact False.elim (idempotentFresh a aMember key caller aRequest bRequest aKey bKey)
    · have same := List.mem_singleton.mp aMember
      subst a
      exact False.elim (idempotentFresh b bMember key caller.symm bRequest aRequest bKey aKey)
    · exact (List.mem_singleton.mp aMember).trans (List.mem_singleton.mp bMember).symm
  · intro observed member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨originValid, latest, audit, versions⟩ := origins observed member
      have different : origin.id ≠ observed.id := (originAbsent observed member).symm
      refine ⟨originValid, ?_, ?_, ?_⟩
      · simpa [latestRow, List.reverse_append, row, firstRow, different] using latest
      · obtain ⟨witness, inside, ordinal, caller⟩ := audit
        exact ⟨witness, List.mem_append_left _ inside, ordinal, caller⟩
      · simpa [List.filter_append, row, firstRow, different] using versions
    · have same := List.mem_singleton.mp member
      subst observed
      refine ⟨originValid, ?_, ?_, ?_⟩
      · exact ⟨row, by simp [latestRow, List.reverse_append, row, firstRow]⟩
      · exact ⟨auditFor state context route status outcome,
          List.mem_append_right _ (by simp), originRequest.symm, originCaller.symm⟩
      · simp [List.filter_append, row, firstRow, noRows]
  · intro observed member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨valid, originMember, first⟩ := rows observed member
      exact ⟨valid, List.mem_append_left _ originMember, first⟩
    · have same := List.mem_singleton.mp member
      subst observed
      exact ⟨newRowValid, List.mem_append_right _ (by simp [row, firstRow]), by
        simp [row, firstRow]⟩
  · intro earlier left later right caller id revision
    rcases List.mem_append.mp left with left | left <;>
      rcases List.mem_append.mp right with right | right
    · exact evolution earlier left later right caller id revision
    · have same := List.mem_singleton.mp right
      subst later
      exact False.elim (rowAbsent earlier left id)
    · have same := List.mem_singleton.mp left
      subst earlier
      exact False.elim (rowAbsent later right id.symm)
    · have a := List.mem_singleton.mp left
      have b := List.mem_singleton.mp right
      subst earlier later
      omega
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
