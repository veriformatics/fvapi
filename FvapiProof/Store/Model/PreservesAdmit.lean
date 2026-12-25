import FvapiProof.Store.Model.PreservesRevise

namespace FvapiProof.Store.Model

open FvapiSpec.Store Fvapi.Json

theorem entrySequenceForId (state : State) (valid : state.Valid) (id : String) :
    ((state.entries.filter fun entry => entry.identity.id == id).map
      fun entry => entry.identity.revision) =
      List.range' 1 (state.entries.filter fun entry => entry.identity.id == id).length := by
  by_cases empty : (state.entries.filter fun entry => entry.identity.id == id) = []
  · simp [empty]
  · have existsMember : ∃ entry,
        entry ∈ state.entries.filter (fun entry => entry.identity.id == id) := by
      cases selected : state.entries.filter (fun entry => entry.identity.id == id) with
      | nil => exact False.elim (empty selected)
      | cons head tail => exact ⟨head, by simp⟩
    obtain ⟨entry, member⟩ := existsMember
    obtain ⟨member, sameId⟩ := List.mem_filter.mp member
    have sameId : entry.identity.id = id := by simpa using sameId
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, entries, _⟩ := valid
    simpa only [sameId] using (entries entry member).2.2.2.2

theorem foldMaxRange (count : Nat) : (List.range' 1 count).foldl max 0 = count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_1_concat, List.foldl_append, ih]
    simp [Nat.add_comm]

theorem latestEntryRevisionLength (state : State) (valid : state.Valid) (id : String) :
    latestEntryRevision state id =
      (state.entries.filter fun entry => entry.identity.id == id).length := by
  rw [latestEntryRevision, entrySequenceForId state valid id, foldMaxRange]

theorem acceptedAdmissionData {policy : OwnerPolicy} {state : State} {facts : Facts}
    {request : Admission} (wellFormed : commandWellFormed facts (.admit request))
    (noFailure : ∀ error, ¬ Fails policy state (.admit request) facts error) :
    request.expected < maxNumber ∧ entryAt state request.entry.identity = none ∧
      latestEntryRevision state request.entry.identity.id = request.expected ∧
        request.entry.identity.revision = request.expected + 1 := by
  have expectedBound := wellFormed.2.2.2.2.2.2.1
  have expectedNotMax : request.expected ≠ maxNumber := fun same =>
    noFailure _ (Fails.entryExhausted rfl same)
  have expected : request.expected < maxNumber := by omega
  have absent : entryAt state request.entry.identity = none := by
    cases selected : entryAt state request.entry.identity with
    | none => rfl
    | some entry => exact False.elim (noFailure _ (Fails.duplicateEntry rfl expected selected))
  have current : latestEntryRevision state request.entry.identity.id = request.expected := by
    by_cases same : latestEntryRevision state request.entry.identity.id = request.expected
    · exact same
    · exact False.elim (noFailure _ (Fails.entryCAS rfl (Or.inl same)))
  have successor : request.entry.identity.revision = request.expected + 1 := by
    by_cases same : request.entry.identity.revision = request.expected + 1
    · exact same
    · exact False.elim (noFailure _ (Fails.entryCAS rfl (Or.inr ⟨expected, absent, same⟩)))
  exact ⟨expected, absent, current, successor⟩

theorem admissionPreserves {policy : OwnerPolicy} {state : State} {facts : Facts} {ids : Selection}
    {request : Admission} {rows : List Row} (valid : state.Valid)
    (noFailure : ∀ error, ¬ Fails policy state (.admit request) facts error)
    (allocation : Allocations state (.admit request) facts (.ok ids))
    (joined : request.row = none ∧ rows = [] ∨ ∃ id expected old,
      request.row = some (id, expected) ∧
      latestRow state request.context.actor.caller id = some old ∧
      rows = [{ old with
        revision := old.revision + 1, state := .added,
        entry := some request.entry.identity, reason := none,
        attempts := old.attempts ++ request.attempt.toList,
        seq := state.counters.change + 1, updated := facts.now }]) :
    (extend state "admit" request.context.actor.caller
      [auditFor state request.context "admit" 200 "admitted"] [] rows [request.entry] []
      [(request.entry.identity, request.receipt)] [] []).Valid := by
  let next := extend state "admit" request.context.actor.caller
    [auditFor state request.context "admit" 200 "admitted"] [] rows [request.entry] []
    [(request.entry.identity, request.receipt)] [] []
  have relation : Apply policy state (.admit request) facts next
      (.ok (.admitted request.entry.identity rows.head?)) :=
    Apply.accepted noFailure allocation (Success.admit joined)
  obtain ⟨wellFormed, structural, bindings, _, _, overflow⟩ := acceptedGuards relation
  obtain ⟨_, absent, current, successor⟩ := acceptedAdmissionData wellFormed noFailure
  have history := applyOpenMissHistory valid relation
  have noEntry : ∀ entry ∈ state.entries, entry.identity ≠ request.entry.identity := by
    simpa only [entryAt, List.find?_eq_none, beq_iff_eq] using absent
  have freshEntry : LogicalRef.entry request.entry.identity ∉ logicalRefs state := by
    simp only [logicalRefs, List.mem_append, List.mem_map]
    grind
  have freshAdmission : LogicalRef.admission request.entry.identity ∉ logicalRefs state := by
    intro member
    exact Authority.admissionRootFresh valid absent (valid.2.2.1.2.2.1.subset member)
  have freshAudit := auditRootFresh valid
  have freshRows : ∀ row ∈ rows,
      LogicalRef.row row.caller row.id row.revision ∉ logicalRefs state := by
    rcases joined with ⟨_, rfl⟩ | ⟨id, expected, old, rowAt, found, rfl⟩
    · simp
    · intro row member
      have same := List.mem_singleton.mp member
      subst row
      obtain ⟨member, caller, sameId⟩ := selectedCurrentRow state
        request.context.actor.caller id old found
      exact rowRootFresh (rowSuccessorFresh valid
        (currentRowSelected state valid old member) rfl rfl rfl)
  have authority : AuthorityExact next := by
    apply extendAuthorityOfNewRoots state valid
    · rcases joined with ⟨_, rfl⟩ | ⟨id, expected, old, rowAt, found, rfl⟩ <;> simp [extend]
    · intro root member
      simp [extend, auditFor] at member
      rcases member with rfl | member | rfl | rfl
      · exact freshAudit
      · obtain ⟨row, inside, same⟩ := member
        exact same ▸ freshRows row inside
      · exact freshEntry
      · exact freshAdmission
    · intro event member
      have callerValid := contextCallerValid wellFormed.1
      rcases joined with ⟨_, rfl⟩ | ⟨id, expected, old, rowAt, found, rfl⟩ <;>
        simp [extend, auditFor] at member <;> subst event <;>
        exact ⟨by simp, callerValid, by simp [logicalFamily]⟩
  have causal : CausalBindings next := by
    have causal := valid.2.2.2.1
    have rootFresh : ∀ root, root ∉ logicalRefs state →
        ∀ event ∈ state.authority, root ∉ event.roots := by
      intro root fresh event member rooted
      exact logicalRootFresh valid fresh (List.mem_flatMap.mpr ⟨event, member, rooted⟩)
    have oldAuditFresh := rootFresh _ freshAudit
    have oldEntryFresh := rootFresh _ freshEntry
    have oldAdmissionFresh := rootFresh _ freshAdmission
    have oldRowsFresh : ∀ row ∈ rows, ∀ event ∈ state.authority,
        LogicalRef.row row.caller row.id row.revision ∉ event.roots := by
      intro row member
      exact rootFresh _ (freshRows row member)
    have ordinalFresh : ∀ audit ∈ state.audits,
        audit.ordinal ≠ state.counters.request + 1 := by
      intro audit member
      have bound := auditOrdinalBound valid member
      omega
    have admissionAbsent : ∀ receipt ∈ state.admissions,
        receipt.1 ≠ request.entry.identity := by
      intro receipt member
      exact Authority.freshAdmissionIdentity valid absent member
    have entryCaller := bindings.2.2.1
    have receiptCaller := bindings.2.2.2.1
    rcases joined with ⟨_, rfl⟩ | ⟨id, expected, old, rowAt, found, rfl⟩
    · simp_all [next, CausalBindings, extend, auditFor, List.mem_append, or_imp, forall_and]
      grind
    · obtain ⟨oldCurrent, oldCaller, oldId⟩ := selectedCurrentRow state
        request.context.actor.caller id old found
      have oldMember := (List.mem_filter.mp oldCurrent).1
      have versionFresh := rowSuccessorFresh valid (currentRowSelected state valid old oldCurrent)
        (row := { old with
          revision := old.revision + 1, state := .added,
          entry := some request.entry.identity, reason := none,
          attempts := old.attempts ++ request.attempt.toList,
          seq := state.counters.change + 1, updated := facts.now }) rfl rfl rfl
      simp_all [next, CausalBindings, extend, auditFor, List.mem_append, or_imp, forall_and]
      grind
  have bounds := noOverflowCounters overflow
  let rowState : State := { state with revisions := state.revisions ++ rows }
  have rowParts :
      (rowState.revisions.map Row.seq = List.range' 1 rowState.revisions.length) ∧
      (∀ observed ∈ state.origins,
        (∃ r, latestRow rowState observed.caller observed.id = some r) ∧
        (rowState.revisions.filter fun r => r.caller == observed.caller && r.id == observed.id).map
          Row.revision = List.range' 1 (rowState.revisions.filter fun r =>
            r.caller == observed.caller && r.id == observed.id).length) ∧
      (∀ r ∈ rowState.revisions, r.Valid ∧ r.origin ∈ state.origins ∧
        (r.revision = 1 → r.state = .queued ∧ r.count = 1 ∧ r.resolved = none ∧
          r.attempts = [] ∧ r.entry = none ∧ r.reason = none)) ∧
      (∀ earlier ∈ rowState.revisions, ∀ later ∈ rowState.revisions,
        earlier.caller = later.caller → earlier.id = later.id → earlier.revision < later.revision →
          earlier.origin = later.origin ∧ earlier.attempts <+: later.attempts ∧
            (earlier.resolved.isSome = true → earlier.resolved = later.resolved)) := by
    rcases joined with ⟨_, rfl⟩ | ⟨id, expected, old, rowAt, found, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, sequence, _, _, origins, rows, evolution, _⟩ := valid
      simp only [rowState, List.append_nil]
      exact ⟨sequence, fun origin member => ⟨(origins origin member).2.1,
        (origins origin member).2.2.2⟩, rows, evolution⟩
    · let row : Row := { old with
        revision := old.revision + 1, state := .added,
        entry := some request.entry.identity, reason := none,
        attempts := old.attempts ++ request.attempt.toList,
        seq := state.counters.change + 1, updated := facts.now }
      obtain ⟨oldCurrent, oldCaller, oldId⟩ := selectedCurrentRow state
        request.context.actor.caller id old found
      have oldMember := (List.mem_filter.mp oldCurrent).1
      obtain ⟨attemptEvolution, shape⟩ := structural.2.2.2.2 (id, expected)
        (by simp [rowAt]) old (by simp [found])
      have seqBound : row.seq ≤ maxNumber :=
        bounds ("change", row.seq) (by simp [next, extend, row, counterPairs])
      have rowValidNew : row.Valid := successorRowValid (rowValid valid oldMember) shape seqBound
        (after := next) (by simp [next, extend, row]) overflow rfl attemptEvolution
      have retained := successorRowHistory state valid old row
        (currentRowSelected state valid old oldCurrent) rfl rfl rfl rfl rowValidNew
        (List.prefix_append _ _) (fun _ => rfl)
      refine ⟨?_, retained⟩
      have count := valid.2.2.1.2.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, _, _, _, _, _, _, sequence, _⟩ := valid
      simp [rowState, List.map_append, sequence, count, List.range'_1_concat, Nat.add_comm]
  have entryVersions := entrySequenceForId state valid request.entry.identity.id
  have entryCount : request.entry.identity.revision =
      (state.entries.filter fun entry =>
        entry.identity.id == request.entry.identity.id).length + 1 := by
    rw [successor, ← current, latestEntryRevisionLength state valid]
  have requestCount := valid.2.2.1.2.2.2.2.2.2.1
  obtain ⟨store, generation, _, _, _, originUnique, answerUnique, idsUnique, entriesUnique,
    _, auditSequence, idempotent, origins, _, _, entries, admissions,
    deliveries, descriptors, audits, answers, _, founder, provision⟩ := valid
  refine ⟨store, generation, authority, causal, bounds, ?_, ?_, ?_, ?_, rowParts.1, ?_, ?_, ?_,
    ?_, rowParts.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, history, founder, ?_⟩
  all_goals simp only [extend, List.length_singleton, List.length_nil, Nat.add_zero,
    List.append_nil, List.map_nil]
  · exact originUnique
  · exact answerUnique
  · exact idsUnique
  · rw [List.map_append]
    exact nodupAppendOne _ _ entriesUnique (by
      simpa only [List.mem_map, not_exists, not_and] using noEntry)
  · simp [List.map_append, auditFor, auditSequence, requestCount,
      List.range'_1_concat, Nat.add_comm]
  · exact idempotent
  · intro observed member
    obtain ⟨originValid, _, audit, _⟩ := origins observed member
    obtain ⟨latest, versions⟩ := rowParts.2.1 observed member
    refine ⟨originValid, latest, ?_, versions⟩
    obtain ⟨witness, inside, ordinal, caller⟩ := audit
    exact ⟨witness, List.mem_append_left _ inside, ordinal, caller⟩
  · simpa only [rowState] using rowParts.2.2.1
  · intro observed member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨identityValid, payloadValid, idEqual, revisionEqual, versions⟩ :=
        entries observed member
      refine ⟨identityValid, payloadValid, idEqual, revisionEqual, ?_⟩
      by_cases sameId : request.entry.identity.id = observed.identity.id
      · simp [List.filter_append, sameId, List.map_append, versions, entryCount, Nat.add_comm]
        exact rangeAppendOne _
      · simpa [List.filter_append, sameId] using versions
    · have same := List.mem_singleton.mp member
      subst observed
      refine ⟨wellFormed.2.1, wellFormed.2.2.1, wellFormed.2.2.2.1,
        wellFormed.2.2.2.2.1, ?_⟩
      simp [List.filter_append, List.map_append, entryVersions, entryCount, Nat.add_comm]
      exact rangeAppendOne _
  · intro receipt member
    rcases List.mem_append.mp member with member | member
    · exact admissions receipt member
    · have same := List.mem_singleton.mp member
      subst receipt
      exact ⟨wellFormed.2.2.2.2.2.1, wellFormed.2.1, structural.2.2.2.1⟩
  · exact deliveries
  · exact descriptors
  · intro audit member
    rcases List.mem_append.mp member with member | member
    · exact audits audit member
    · have same := List.mem_singleton.mp member
      subst audit
      exact ⟨wellFormed.1, bindings.1, by simp [auditFor, AuditAllowed]⟩
  · intro answer member
    obtain ⟨idValid, audit, inside, ordinal, caller⟩ := answers answer member
    exact ⟨idValid, audit, List.mem_append_left _ inside, ordinal, caller⟩
  · intro event member isProvision
    rcases List.mem_append.mp member with member | member
    · exact provision event member isProvision
    · have same := List.mem_singleton.mp member
      subst event
      have impossible : ("admit" : String) ≠ "provision" := by decide
      exact False.elim (impossible isProvision)

end FvapiProof.Store.Model
