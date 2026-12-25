import FvapiProof.Store.Model.PreservesOpenMiss

namespace FvapiProof.Store.Model

open FvapiSpec.Store Fvapi.Json

theorem logicalRootFresh {state : State} {root : LogicalRef} (valid : state.Valid)
    (absent : root ∉ logicalRefs state) : root ∉ state.authority.flatMap Event.roots :=
  fun member => absent (valid.2.2.1.2.2.1.symm.subset member)

theorem auditOrdinalBound {state : State} {audit : Audit} (valid : state.Valid)
    (member : audit ∈ state.audits) : audit.ordinal ≤ state.counters.request := by
  have count := valid.2.2.1.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sequence, _⟩ := valid
  have ordinal : audit.ordinal ∈ state.audits.map Audit.ordinal := List.mem_map.mpr
    ⟨audit, member, rfl⟩
  rw [sequence] at ordinal
  obtain ⟨index, bound, equal⟩ := List.mem_range'.mp ordinal
  omega

theorem auditRootFresh {state : State} (valid : state.Valid) :
    LogicalRef.audit (state.counters.request + 1) ∉ logicalRefs state := by
  have absent : ∀ audit ∈ state.audits, audit.ordinal ≠ state.counters.request + 1 := by
    intro audit member
    have bound := auditOrdinalBound valid member
    omega
  simp only [logicalRefs, List.mem_append, List.mem_map]
  grind

theorem originRootFresh {state : State} {caller id : String}
    (unused : id ∉ allocatedIds state) : LogicalRef.origin caller id ∉ logicalRefs state := by
  have absent : ∀ origin ∈ state.origins, origin.id ≠ id := by
    intro origin member same
    exact unused (List.mem_append_left _ (List.mem_map.mpr ⟨origin, member, same⟩))
  simp only [logicalRefs, List.mem_append, List.mem_map]
  grind

theorem answerRootFresh {state : State} {caller id : String}
    (unused : id ∉ allocatedIds state) : LogicalRef.answer caller id ∉ logicalRefs state := by
  have absent : ∀ answer ∈ state.answers, answer.id ≠ id := by
    intro answer member same
    exact unused (List.mem_append_right _ (List.mem_map.mpr ⟨answer, member, same⟩))
  simp only [logicalRefs, List.mem_append, List.mem_map]
  grind

theorem rowRootFresh {state : State} {row : Row}
    (fresh : ∀ old ∈ state.revisions, old.caller = row.caller → old.id = row.id →
      old.revision ≠ row.revision) :
    LogicalRef.row row.caller row.id row.revision ∉ logicalRefs state := by
  simp only [logicalRefs, List.mem_append, List.mem_map]
  grind

theorem extendAuthorityOfNewRoots (state : State) (valid : state.Valid) (tag caller : String)
    (audits : List Audit) (origins : List Origin) (rows : List Row) (entries : List Entry)
    (answers : List Answer) (admissions : List (EntryId × Value)) (deliveries : List Value)
    (descriptors : List AnyRecordRef) :
    let next := extend state tag caller audits origins rows entries answers admissions deliveries
      descriptors
    let roots := (next.authority.drop state.authority.length).flatMap Event.roots
    roots.Nodup → (∀ root ∈ roots, root ∉ logicalRefs state) →
      (∀ event ∈ next.authority.drop state.authority.length, event.Valid) →
        AuthorityExact next := by
  intro next roots unique fresh eventValid
  apply Authority.extendAuthorityExactOfFresh valid.2.2.1
  · have disjoint : ∀ root ∈ state.authority.flatMap Event.roots,
        ∀ added ∈ roots, root ≠ added := by
      intro root member added addedMember same
      exact logicalRootFresh valid (fresh added addedMember) (same ▸ member)
    have both := List.nodup_append.mpr ⟨valid.2.2.1.2.1, unique, disjoint⟩
    simpa [next, roots, extend] using both
  · exact eventValid

theorem noOverflowCounters {state : State} (overflow : ∀ field, ¬ OverflowField state field) :
    ∀ pair ∈ counterPairs state, pair.2 ≤ maxNumber := by
  intro pair member
  by_cases bound : pair.2 ≤ maxNumber
  · exact bound
  · exact False.elim (overflow pair.1 (Or.inl ⟨pair.2, by simpa using member, by omega⟩))

theorem contextCallerValid {context : Context} {route : String} (valid : context.Valid route) :
    ScalarDenotes .token (.str context.actor.caller) := valid.1.1 _ (by simp)

theorem auditOnlyAuthority (state : State) (valid : state.Valid) (tag : String) (context : Context)
    (route : String) (status : Nat) (outcome : String) (contextValid : context.Valid route)
    (tagValid : tag = "request-replay" ∨ tag = "semantic-failure") :
    AuthorityExact (extend state tag context.actor.caller
      [auditFor state context route status outcome] [] [] [] [] [] [] []) := by
  apply extendAuthorityOfNewRoots state valid
  · simp [extend]
  · intro root member
    have same : root = .audit (state.counters.request + 1) := by
      simpa [extend, auditFor] using member
    subst root
    exact auditRootFresh valid
  · intro event member
    have same : event = ⟨state.counters.operation + 1, state.generation + 1, tag,
        context.actor.caller, [.audit (state.counters.request + 1)]⟩ := by
      simpa [extend, auditFor] using member
    subst event
    refine ⟨by simp, contextCallerValid contextValid, ?_⟩
    rcases tagValid with rfl | rfl <;> rfl

theorem auditOnlyCausal (state : State) (valid : state.Valid) (tag : String) (context : Context)
    (route : String) (status : Nat) (outcome : String) :
    CausalBindings (extend state tag context.actor.caller
      [auditFor state context route status outcome] [] [] [] [] [] [] []) := by
  have causal := valid.2.2.2.1
  have fresh : ∀ event ∈ state.authority,
      LogicalRef.audit (state.counters.request + 1) ∉ event.roots := by
    intro event member rooted
    exact logicalRootFresh valid (auditRootFresh valid)
      (List.mem_flatMap.mpr ⟨event, member, rooted⟩)
  have ordinalFresh : ∀ audit ∈ state.audits,
      audit.ordinal ≠ state.counters.request + 1 := by
    intro audit member
    have bound := auditOrdinalBound valid member
    omega
  simp_all [CausalBindings, extend, auditFor, List.mem_append, or_imp, forall_and]
  grind

theorem auditOnlyPreserves (state : State) (valid : state.Valid) (tag : String) (context : Context)
    (route : String) (status : Nat) (outcome : String) (contextValid : context.Valid route)
    (callerBound : context.CallerBound) (allowed : AuditAllowed route status outcome)
    (tagValid : tag = "request-replay" ∨ tag = "semantic-failure")
    (overflow : ∀ field, ¬ OverflowField (extend state tag context.actor.caller
      [auditFor state context route status outcome] [] [] [] [] [] [] []) field) :
    (extend state tag context.actor.caller [auditFor state context route status outcome]
      [] [] [] [] [] [] []).Valid := by
  have authority := auditOnlyAuthority state valid tag context route status outcome
    contextValid tagValid
  have causal := auditOnlyCausal state valid tag context route status outcome
  have bounds := noOverflowCounters overflow
  have requestCount := valid.2.2.1.2.2.2.2.2.2.1
  obtain ⟨store, generation, _, _, _, originUnique, answerUnique, idsUnique, entriesUnique,
    rowSequence, auditSequence, idempotent, origins, rows, evolution, entries, admissions,
    deliveries, descriptors, audits, answers, history, founder, provision⟩ := valid
  refine ⟨store, generation, authority, causal, bounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, founder, ?_⟩
  all_goals simp only [extend, List.length_nil, Nat.add_zero, List.append_nil, List.map_nil]
  all_goals try simp only [List.length_singleton]
  · exact originUnique
  · exact answerUnique
  · exact idsUnique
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
  · exact deliveries
  · exact descriptors
  · intro audit member
    rcases List.mem_append.mp member with member | member
    · exact audits audit member
    · have same := List.mem_singleton.mp member
      subst audit
      exact ⟨contextValid, callerBound, allowed⟩
  · intro answer member
    obtain ⟨idValid, audit, inside, ordinal, caller⟩ := answers answer member
    exact ⟨idValid, audit, List.mem_append_left _ inside, ordinal, caller⟩
  · exact history
  · intro event member isProvision
    rcases List.mem_append.mp member with member | member
    · exact provision event member isProvision
    · have same := List.mem_singleton.mp member
      subst event
      change tag = "provision" at isProvision
      have notProvision : tag ≠ "provision" := by rcases tagValid with rfl | rfl <;> decide
      exact False.elim (notProvision isProvision)

theorem provisionPreserves (state : State) (valid : state.Valid) (caller : String)
    (ref : AnyRecordRef) (callerValid : ScalarDenotes .token (.str caller))
    (referenceValid : ref.Valid) (kind : ref.kind ∈ [.challenge, .verificationProfile])
    (founder : caller = state.founder) (absent : ref ∉ state.descriptors)
    (overflow : ∀ field, ¬ OverflowField
      (extend state "provision" caller [] [] [] [] [] [] [] [ref]) field) :
    (extend state "provision" caller [] [] [] [] [] [] [] [ref]).Valid := by
  have authority : AuthorityExact (extend state "provision" caller [] [] [] [] [] [] [] [ref]) := by
    apply extendAuthorityOfNewRoots state valid
    · simp [extend]
    · intro root member
      have same : root = .descriptor ref := by simpa [extend] using member
      subst root
      simp only [logicalRefs, List.mem_append, List.mem_map]
      grind
    · intro event member
      have same : event = ⟨state.counters.operation + 1, state.generation + 1,
          "provision", caller, [.descriptor ref]⟩ := by simpa [extend] using member
      subst event
      exact ⟨by simp, callerValid, rfl⟩
  have causal : CausalBindings (extend state "provision" caller [] [] [] [] [] [] [] [ref]) := by
    have causal := valid.2.2.2.1
    simpa [CausalBindings, extend, or_imp, forall_and] using causal
  have bounds := noOverflowCounters overflow
  obtain ⟨store, generation, _, _, _, originUnique, answerUnique, idsUnique, entriesUnique,
    rowSequence, auditSequence, idempotent, origins, rows, evolution, entries, admissions,
    deliveries, descriptors, audits, answers, history, founderValid, provision⟩ := valid
  refine ⟨store, generation, authority, causal, bounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, founderValid, ?_⟩
  all_goals simp only [extend, List.length_nil, Nat.add_zero, List.append_nil, List.map_nil]
  all_goals try simp only [List.length_singleton]
  all_goals first | assumption | skip
  · intro descriptor member
    rcases List.mem_append.mp member with member | member
    · exact descriptors descriptor member
    · have same := List.mem_singleton.mp member
      subst descriptor
      exact ⟨referenceValid, kind⟩
  · intro event member isProvision
    rcases List.mem_append.mp member with member | member
    · exact provision event member isProvision
    · have same := List.mem_singleton.mp member
      subst event
      exact founder

end FvapiProof.Store.Model
