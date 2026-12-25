import FvapiProof.Store.Model.PreservesRows

namespace FvapiProof.Store.Model

open FvapiSpec.Store

theorem latestRowAppend (state : State) (row : Row) (caller id : String) :
    latestRow { state with revisions := state.revisions ++ [row] } caller id =
      if row.caller = caller ∧ row.id = id then some row else latestRow state caller id := by
  by_cases sameCaller : row.caller = caller <;> by_cases sameId : row.id = id <;>
    simp [latestRow, List.reverse_append, sameCaller, sameId]

theorem currentRowsAppend (state : State) (row candidate : Row)
    (fresh : ∀ old ∈ state.revisions, old.caller = row.caller → old.id = row.id →
      old.revision ≠ row.revision) :
    candidate ∈ currentRows { state with revisions := state.revisions ++ [row] } ↔
      candidate = row ∨ candidate ∈ currentRows state ∧
        ¬ (row.caller = candidate.caller ∧ row.id = candidate.id) := by
  simp only [currentRows, List.mem_filter, List.mem_append, List.mem_singleton,
    latestRowAppend]
  by_cases keyMatch : row.caller = candidate.caller ∧ row.id = candidate.id
  · rw [ite_eq_left keyMatch]
    simp only [Option.map_some, Option.getD_some, beq_iff_eq]
    constructor
    · rintro ⟨member | equal, version⟩
      · exact False.elim (fresh candidate member keyMatch.1.symm keyMatch.2.symm version.symm)
      · exact Or.inl equal
    · rintro (equal | ⟨_, different⟩)
      · subst candidate
        simp
      · exact False.elim (different keyMatch)
  · rw [ite_eq_right keyMatch]
    constructor
    · rintro ⟨member | equal, selected⟩
      · exact Or.inr ⟨⟨member, selected⟩, keyMatch⟩
      · exact Or.inl equal
    · rintro (equal | ⟨⟨member, selected⟩, _⟩)
      · subst candidate
        exact False.elim (keyMatch ⟨rfl, rfl⟩)
      · exact ⟨Or.inl member, selected⟩

theorem openMissUniqueAppend (state : State) (row : Row) (valid : state.Valid)
    (fresh : ∀ old ∈ state.revisions, old.caller = row.caller → old.id = row.id →
      old.revision ≠ row.revision)
    (compatible : row.origin.kind = .miss → row.Open →
      ∀ other ∈ currentRows state, other.origin.kind = .miss → other.Open →
        other.caller = row.caller → other.origin.keys = row.origin.keys → other.id = row.id) :
    OpenMissUnique { state with revisions := state.revisions ++ [row] } := by
  intro a b left right aMiss bMiss aOpen bOpen caller keys
  rcases (currentRowsAppend state row a fresh).mp left with rfl | ⟨aMember, _⟩
  · rcases (currentRowsAppend state a b fresh).mp right with rfl | ⟨bMember, _⟩
    · rfl
    · exact (compatible aMiss aOpen b bMember bMiss bOpen caller.symm keys.symm).symm
  · rcases (currentRowsAppend state row b fresh).mp right with rfl | ⟨bMember, _⟩
    · exact compatible bMiss bOpen a aMember aMiss aOpen caller keys
    · exact stateOpenMissUnique state valid a b aMember bMember aMiss bMiss aOpen bOpen caller keys

theorem rowSuccessorFresh {state : State} {old row : Row} (valid : state.Valid)
    (selected : latestRow state old.caller old.id = some old)
    (caller : row.caller = old.caller) (id : row.id = old.id)
    (revision : row.revision = old.revision + 1) :
    ∀ other ∈ state.revisions, other.caller = row.caller → other.id = row.id →
      other.revision ≠ row.revision := by
  intro other member sameCaller sameId equal
  have bound := (latestRowRevision valid selected).2 other member
    (sameCaller.trans caller) (sameId.trans id)
  omega

theorem newRowFresh {state : State} {row : Row} (valid : state.Valid)
    (fresh : row.id ∉ allocatedIds state) :
    ∀ old ∈ state.revisions, old.caller = row.caller → old.id = row.id →
      old.revision ≠ row.revision := by
  intro old member _ sameId _
  have origin := rowOriginMember valid member
  have shape := (rowValid valid member).1
  exact fresh (List.mem_append_left _ (List.mem_map.mpr
    ⟨old.origin, origin, shape.2.1.symm.trans sameId⟩))

theorem applyOpenMissUnique {policy : OwnerPolicy} {state after : State} {command : Command}
    {facts : Facts} {result : Except Error Result} (valid : state.Valid)
    (relation : Apply policy state command facts after result) : OpenMissUnique after := by
  have original := relation
  cases relation with
  | rejected => exact stateOpenMissUnique state valid
  | accepted noFailure allocation success =>
    obtain ⟨wellFormed, structural, bindings, basis, owner, overflow⟩ := acceptedGuards original
    cases success
    all_goals first
      | solve
        | apply (openMissUniqueRows state _ ?_).mp (stateOpenMissUnique state valid)
          simp [extend]
      | skip
    case requestNew ctx intent key id origin row rowAt unused originAt rowAtDef =>
      subst origin row
      change OpenMissUnique { state with revisions := state.revisions ++
        [firstRow state (newOrigin state ctx id .request (intentKeys intent) (some intent) key)
          facts.now] }
      apply openMissUniqueAppend state _ valid
      · exact newRowFresh valid (selectionRowFresh allocation rowAt).2
      · intro impossible
        cases impossible
    case missNew request rowId answerId origin row answer selected absent rowAt answerAt
        originAt rowAtDef answerAtDef =>
      subst origin row
      change OpenMissUnique { state with revisions := state.revisions ++
        [firstRow state (newOrigin state request.context rowId .miss request.keys none none)
          facts.now] }
      apply openMissUniqueAppend state _ valid
      · exact newRowFresh valid (selectionRowFresh allocation rowAt).2
      · intro _ _ other member miss opened caller keys
        have found := currentMissSelected state valid other member miss opened
        change other.caller = request.context.actor.caller at caller
        change other.origin.keys = request.keys at keys
        rw [caller, keys, absent] at found
        cases found
    case missCoalesce request old row id answer selected found answerAt rowAt answerAtDef =>
      subst row
      have properties := List.find?_some found
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at properties
      have current := List.mem_of_find?_eq_some found
      have selectedOld := currentRowSelected state valid old current
      change OpenMissUnique { state with revisions := state.revisions ++
        [incrementMiss state old facts.now] }
      apply openMissUniqueAppend state _ valid
      · exact rowSuccessorFresh valid selectedOld rfl rfl rfl
      · intro _ opened other member miss otherOpen caller keys
        exact stateOpenMissUnique state valid other old member current miss properties.1.1.2
          otherOpen opened caller keys
    case update request old row selected rowAt =>
      subst row
      obtain ⟨current, oldCaller, oldId⟩ := selectedCurrentRow state
        request.context.actor.caller request.id old selected
      have selectedOld := currentRowSelected state valid old current
      have binding := (structural.2 old (by simp [selected])).1
      change OpenMissUnique { state with revisions := state.revisions ++
        [updateRow state old request facts.now] }
      apply openMissUniqueAppend state _ valid
      · exact rowSuccessorFresh valid selectedOld rfl rfl rfl
      · intro miss opened other member otherMiss otherOpen caller keys
        have allowed := List.all_eq_true.mp binding other member
        simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true] at allowed
        change old.origin.kind = .miss at miss
        change request.state = .queued ∨ request.state = .beingProved at opened
        change other.caller = old.caller at caller
        change other.origin.keys = old.origin.keys at keys
        rcases opened with opened | opened <;> rcases otherOpen with otherOpen | otherOpen <;>
          simpa [miss, opened, caller, otherMiss, keys, otherOpen, updateRow] using allowed
    case admit request rows joined =>
      rcases joined with ⟨_, rfl⟩ | ⟨id, revision, old, rowAt, selected, rfl⟩
      · exact (openMissUniqueRows state _ (by simp [extend])).mp
          (stateOpenMissUnique state valid)
      · obtain ⟨current, caller, rowId⟩ := selectedCurrentRow state
          request.context.actor.caller id old selected
        have selectedOld := currentRowSelected state valid old current
        change OpenMissUnique { state with revisions := state.revisions ++ [{ old with
          revision := old.revision + 1, state := .added, entry := some request.entry.identity,
          reason := none, attempts := old.attempts ++ request.attempt.toList,
          seq := state.counters.change + 1, updated := facts.now }] }
        apply openMissUniqueAppend state _ valid
        · exact rowSuccessorFresh valid selectedOld rfl rfl rfl
        · intro _ impossible
          cases impossible with
          | inl impossible => cases impossible
          | inr impossible => cases impossible

theorem applyOpenMissHistory {policy : OwnerPolicy} {state after : State} {command : Command}
    {facts : Facts} {result : Except Error Result} (valid : state.Valid)
    (relation : Apply policy state command facts after result) : OpenMissHistoryUnique after :=
  applyHistoryUniqueOfFinal (stateOpenMissHistory state valid) relation
    (applyOpenMissUnique valid relation)

end FvapiProof.Store.Model
