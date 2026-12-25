import FvapiProof.Store.Model.PreservesCreate

namespace FvapiProof.Store.Model

open FvapiSpec.Store

theorem foldMaxInitial (items : List Nat) (initial : Nat) : initial ≤ items.foldl max initial := by
  induction items generalizing initial with
  | nil => exact Nat.le_refl _
  | cons head tail ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldMaxMember (items : List Nat) (initial value : Nat) (member : value ∈ items) :
    value ≤ items.foldl max initial := by
  induction items generalizing initial with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldMaxInitial tail _)
    · exact ih _ member

theorem rowOverflowBounds {state : State} {row : Row} (member : row ∈ state.revisions)
    (overflow : ∀ field, ¬ OverflowField state field) :
    row.revision ≤ maxNumber ∧ row.count ≤ maxNumber ∧ row.attempts.length ≤ maxNumber ∧
      attemptCount row.attempts ≤ maxNumber ∧ ∀ attempt ∈ row.attempts,
        attempt.version ≤ maxNumber := by
  have bounded : ∀ name amount, ((name = "row_revision" ∧ amount = row.revision) ∨
      (name = "miss_count" ∧ amount = row.count) ∨
      (name = "attempt_event" ∧ amount = row.attempts.length) ∨
      (name = "attempt_number" ∧ amount = attemptCount row.attempts) ∨
      ∃ attempt ∈ row.attempts, name = "attempt_version" ∧ amount = attempt.version) →
        amount ≤ maxNumber := by
    intro name amount selected
    by_cases bound : amount ≤ maxNumber
    · exact bound
    · apply False.elim (overflow name (Or.inr ⟨row, member, ?_⟩))
      rcases selected with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨attempt, inside, rfl, rfl⟩
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨attempt, inside, rfl, by omega⟩)))
  exact ⟨bounded "row_revision" _ (Or.inl ⟨rfl, rfl⟩),
    bounded "miss_count" _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    bounded "attempt_event" _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    bounded "attempt_number" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    fun attempt inside => bounded "attempt_version" _
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨attempt, inside, rfl, rfl⟩))))⟩

theorem rowAttemptValid {state : State} {row : Row} (shape : row.Shape)
    (member : row ∈ state.revisions) (overflow : ∀ field, ¬ OverflowField state field) :
    ∀ attempt ∈ row.attempts, attempt.Valid := by
  obtain ⟨_, _, length, count, versions⟩ := rowOverflowBounds member overflow
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, shapes, events⟩ := shape
  intro attempt inside
  have number := foldMaxMember (row.attempts.map Attempt.number) 0 attempt.number
    (List.mem_map.mpr ⟨attempt, inside, rfl⟩)
  change attempt.number ≤ attemptCount row.attempts at number
  have event : attempt.event ∈ row.attempts.map Attempt.event := List.mem_map.mpr
    ⟨attempt, inside, rfl⟩
  rw [events] at event
  obtain ⟨index, bound, equal⟩ := List.mem_range'.mp event
  exact ⟨shapes attempt inside, by omega, versions attempt inside, by omega⟩

theorem attemptHistoryAppend (past items : List Attempt) (next : Attempt)
    (history : AttemptHistoryFrom past items) (valid : next.Valid)
    (evolution : AttemptEvolution (past ++ items) next) :
    AttemptHistoryFrom past (items ++ [next]) := by
  induction items generalizing past with
  | nil => exact ⟨valid, by simpa using evolution, trivial⟩
  | cons head tail ih =>
    obtain ⟨headValid, headEvolution, tailHistory⟩ := history
    exact ⟨headValid, headEvolution, ih (past ++ [head]) tailHistory
      (by simpa [List.append_assoc] using evolution)⟩

theorem successorRowValid {after : State} {old row : Row} {extra : Option Attempt}
    (oldValid : old.Valid) (shape : row.Shape) (seq : row.seq ≤ maxNumber)
    (member : row ∈ after.revisions) (overflow : ∀ field, ¬ OverflowField after field)
    (attempts : row.attempts = old.attempts ++ extra.toList)
    (evolution : ∀ attempt ∈ extra, AttemptEvolution old.attempts attempt) : row.Valid := by
  have bounds := rowOverflowBounds member overflow
  have newAttempts := rowAttemptValid shape member overflow
  refine ⟨shape, bounds.1, seq, bounds.2.1, ?_⟩
  rw [attempts]
  cases extra with
  | none => simpa using oldValid.2.2.2.2
  | some next =>
    apply attemptHistoryAppend [] old.attempts next oldValid.2.2.2.2
    · apply newAttempts next
      simp [attempts]
    · simpa using evolution next (by simp)

theorem successorRowHistory (state : State) (valid : state.Valid) (old row : Row)
    (selected : latestRow state old.caller old.id = some old)
    (caller : row.caller = old.caller) (id : row.id = old.id)
    (revision : row.revision = old.revision + 1) (origin : row.origin = old.origin)
    (rowValidNew : row.Valid) (attempts : old.attempts <+: row.attempts)
    (resolved : old.resolved.isSome = true → old.resolved = row.resolved) :
    let next := { state with revisions := state.revisions ++ [row] }
    (∀ observed ∈ state.origins,
        (∃ r, latestRow next observed.caller observed.id = some r) ∧
        (next.revisions.filter fun r => r.caller == observed.caller && r.id == observed.id).map
          Row.revision = List.range' 1 (next.revisions.filter fun r =>
            r.caller == observed.caller && r.id == observed.id).length) ∧
      (∀ r ∈ next.revisions, r.Valid ∧ r.origin ∈ state.origins ∧
        (r.revision = 1 → r.state = .queued ∧ r.count = 1 ∧ r.resolved = none ∧
          r.attempts = [] ∧ r.entry = none ∧ r.reason = none)) ∧
      (∀ earlier ∈ next.revisions, ∀ later ∈ next.revisions,
        earlier.caller = later.caller → earlier.id = later.id → earlier.revision < later.revision →
          earlier.origin = later.origin ∧ earlier.attempts <+: later.attempts ∧
            (earlier.resolved.isSome = true → earlier.resolved = later.resolved)) := by
  intro next
  have oldMember := List.mem_reverse.mp (List.mem_of_find?_eq_some selected)
  have maxRevision := latestRowRevision valid selected
  have oldPositive := (rowValid valid oldMember).1.2.2.2.1
  have originalValid := valid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, origins, rows, evolution, _⟩ := valid
  refine ⟨?_, ?_, ?_⟩
  · intro observed member
    have previous := origins observed member
    by_cases keyMatch : row.caller = observed.caller ∧ row.id = observed.id
    · have oldCaller : old.caller = observed.caller := caller.symm.trans keyMatch.1
      have oldId : old.id = observed.id := id.symm.trans keyMatch.2
      refine ⟨⟨row, ?_⟩, ?_⟩
      · exact (latestRowAppend state row observed.caller observed.id).trans
          (ite_eq_left keyMatch)
      · have count : old.revision = (state.revisions.filter fun r =>
            r.caller == observed.caller && r.id == observed.id).length := by
          simpa only [oldCaller, oldId] using maxRevision.1
        simp [next, List.filter_append, keyMatch.1, keyMatch.2, List.map_append, previous.2.2.2,
          revision, count, Nat.add_comm]
        simpa only [Nat.add_comm] using (List.range'_1_concat (s := 1)
          (n := (state.revisions.filter fun r =>
            r.caller == observed.caller && r.id == observed.id).length)).symm
    · refine ⟨?_, ?_⟩
      · obtain ⟨r, found⟩ := previous.2.1
        exact ⟨r, (latestRowAppend state row observed.caller observed.id).trans
          ((ite_eq_right keyMatch).trans found)⟩
      · have absent : (row.caller == observed.caller && row.id == observed.id) = false := by
          apply Bool.eq_false_iff.mpr
          intro truth
          exact keyMatch (by simpa only [Bool.and_eq_true, beq_iff_eq] using truth)
        simpa [next, List.filter_append, absent] using previous.2.2.2
  · intro r member
    rcases List.mem_append.mp member with member | member
    · exact rows r member
    · have same := List.mem_singleton.mp member
      subst r
      refine ⟨rowValidNew, origin ▸ (rows old oldMember).2.1, ?_⟩
      intro impossible
      omega
  · intro earlier left later right sameCaller sameId less
    rcases List.mem_append.mp left with left | left <;>
      rcases List.mem_append.mp right with right | right
    · exact evolution earlier left later right sameCaller sameId less
    · have same := List.mem_singleton.mp right
      subst later
      have bound := maxRevision.2 earlier left (sameCaller.trans caller) (sameId.trans id)
      by_cases equal : earlier.revision = old.revision
      · have same := rowVersionUnique state originalValid earlier old left oldMember
          (sameCaller.trans caller) (sameId.trans id) equal
        subst earlier
        exact ⟨origin.symm, attempts, resolved⟩
      · have earlierLess : earlier.revision < old.revision := by omega
        obtain ⟨sameOrigin, attemptPrefix, retained⟩ := evolution earlier left old oldMember
          (sameCaller.trans caller) (sameId.trans id) earlierLess
        refine ⟨sameOrigin.trans origin.symm, attemptPrefix.trans attempts, ?_⟩
        intro hadResolution
        have retained := retained hadResolution
        exact retained.trans (resolved (by simpa only [← retained] using hadResolution))
    · have same := List.mem_singleton.mp left
      subst earlier
      have bound := maxRevision.2 later right (sameCaller.symm.trans caller)
        (sameId.symm.trans id)
      omega
    · have a := List.mem_singleton.mp left
      have b := List.mem_singleton.mp right
      subst earlier later
      omega

end FvapiProof.Store.Model
