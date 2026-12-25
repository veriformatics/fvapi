import FvapiProof.Store.N6Index
import Fvapi.Store.AttemptPositions

/-! Store walks SW-A3 (A3b): the attempt-position sidecar is exact for its chronological
revisions (`PositionsFor`): each positive position's lookup = the revision the frozen `.attempts`
arm's `find?` selects, and each row's count is reached exactly when some revision of that row
holds that many attempts (= the largest count). `push` + `extend` keep it for ANY revision list
(no attempt-growth premise: the checker's tentative proposal is unvalidated); `ofState` + the empty
state have it. Over an exact sidecar the generation twin = the N6a indexed oracle. -/
namespace FvapiProof.Store.A3Positions

open Fvapi.Store FvapiProof.Store.N6Index

/-- The frozen `.attempts` arm's revision test. -/
abbrev Holds (caller id : String) (position : Nat) (row : Row) : Bool :=
  row.caller == caller && row.id == id && decide (position ≤ row.attempts.length)

abbrev countOf (positions : PositionIndex) (caller id : String) : Nat :=
  (positions.counts.get? (caller, id)).getD 0

structure PositionsFor (positions : PositionIndex) (revisions : List Row) : Prop where
  first : ∀ caller id position, 0 < position →
    positions.first? caller id position = (revisions.find? (Holds caller id position)).map
      Row.revision
  count : ∀ caller id position, 0 < position →
    (position ≤ countOf positions caller id ↔ ∃ row ∈ revisions, Holds caller id position row)

def PositionsExact (positions : PositionIndex) (state : State) : Prop :=
  PositionsFor positions state.revisions.toList

theorem positionKey_eq {caller id c i : String} {position p : Nat} :
    positionKey caller id position = positionKey c i p ↔
      caller = c ∧ id = i ∧ position = p := by
  simp [positionKey]

theorem cross_get (caller id : String) (revision : Nat) :
    ∀ (count seen : Nat) (firsts : Std.TreeMap GenKey Nat genCompare) (c i : String) (p : Nat),
      (crossPositions caller id revision count seen firsts).get? (positionKey c i p) =
        if c = caller ∧ i = id ∧ seen < p ∧ p ≤ seen + count then some revision
        else firsts.get? (positionKey c i p)
  | 0, seen, firsts, c, i, p => by
    have no : ¬ (c = caller ∧ i = id ∧ seen < p ∧ p ≤ seen + 0) := by omega
    simp only [crossPositions, no, ↓reduceIte]
  | count + 1, seen, firsts, c, i, p => by
    simp only [crossPositions]
    rw [cross_get caller id revision count (seen + 1)]
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, genCompare_eq,
      positionKey_eq]
    by_cases key : c = caller ∧ i = id
    · obtain ⟨rfl, rfl⟩ := key
      by_cases low : p = seen + 1
      · subst low
        simp
      · by_cases range : seen + 1 < p ∧ p ≤ seen + 1 + count
        · have wide : seen < p ∧ p ≤ seen + (count + 1) := by omega
          simp [range, wide]
        · have narrow : ¬ (seen < p ∧ p ≤ seen + (count + 1)) := by omega
          have other : ¬ (seen + 1 = p) := by omega
          simp [range, narrow, other]
    · have outer : ¬ (c = caller ∧ i = id ∧ seen + 1 < p ∧ p ≤ seen + 1 + count) :=
        fun h => key ⟨h.1, h.2.1⟩
      have whole : ¬ (c = caller ∧ i = id ∧ seen < p ∧ p ≤ seen + (count + 1)) :=
        fun h => key ⟨h.1, h.2.1⟩
      have inserted : ¬ (caller = c ∧ id = i ∧ seen + 1 = p) :=
        fun h => key ⟨h.1.symm, h.2.1.symm⟩
      rw [ite_eq_right outer, ite_eq_right inserted, ite_eq_right whole]

theorem holds_true {caller id : String} {position : Nat} {row : Row} :
    Holds caller id position row = true ↔
      row.caller = caller ∧ row.id = id ∧ position ≤ row.attempts.length := by
  simp [Holds, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

theorem find_none_of {revisions : List Row} {caller id : String} {position : Nat}
    (none : ¬ ∃ row ∈ revisions, Holds caller id position row) :
    revisions.find? (Holds caller id position) = Option.none := by
  rw [List.find?_eq_none]
  intro row mem holds
  exact none ⟨row, mem, holds⟩

theorem exists_of_find {revisions : List Row} {caller id : String} {position : Nat} {row : Row}
    (found : revisions.find? (Holds caller id position) = some row) :
    ∃ row ∈ revisions, Holds caller id position row :=
  ⟨row, List.mem_of_find?_eq_some found, List.find?_some found⟩

theorem empty_for : PositionsFor {} [] where
  first _ _ _ _ := by
    simp [PositionIndex.first?, Std.TreeMap.get?_eq_getElem?]
  count _ _ _ positive := by
    simp only [countOf, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_emptyc,
      Option.getD_none, List.not_mem_nil, false_and, exists_false, iff_false]
    omega

theorem push_for {positions : PositionIndex} {revisions : List Row}
    (exact : PositionsFor positions revisions) (row : Row) :
    PositionsFor (positions.push row) (revisions ++ [row]) := by
  obtain ⟨seen, hseen⟩ : ∃ seen, countOf positions row.caller row.id = seen := ⟨_, rfl⟩
  have counted := exact.count row.caller row.id
  rw [hseen] at counted
  -- an unselected position of this row lies above `seen`
  have above : ∀ {c i : String} {p : Nat}, 0 < p → revisions.find? (Holds c i p) = none →
      Holds c i p row = true → seen < p := by
    intro c i p positive found holds
    obtain ⟨rc, ri, -⟩ := holds_true.1 holds
    subst rc ri
    apply Classical.byContradiction
    intro below
    obtain ⟨r, mem, holdsR⟩ := (counted p positive).1 (by omega)
    have some := List.find?_isSome.2 ⟨r, mem, holdsR⟩
    rw [found] at some
    cases some
  have unfolded : positions.push row = if seen < row.attempts.length then
      { firsts := crossPositions row.caller row.id row.revision (row.attempts.length - seen) seen
          positions.firsts
        counts := positions.counts.insert (row.caller, row.id) row.attempts.length }
      else positions := by
    rw [← hseen]
    rfl
  rw [unfolded]
  by_cases crosses : seen < row.attempts.length
  · rw [ite_eq_left crosses]
    constructor
    · intro c i p positive
      show (crossPositions row.caller row.id row.revision (row.attempts.length - seen) seen
        positions.firsts).get? (positionKey c i p) = _
      rw [cross_get, List.find?_append, List.find?_cons, List.find?_nil]
      by_cases hit : c = row.caller ∧ i = row.id ∧ seen < p ∧
          p ≤ seen + (row.attempts.length - seen)
      · rw [ite_eq_left hit]
        obtain ⟨rfl, rfl, over, upto⟩ := hit
        have none : revisions.find? (Holds row.caller row.id p) = Option.none := by
          apply find_none_of
          intro found
          have := (counted p positive).2 found
          omega
        have holds : Holds row.caller row.id p row = true := holds_true.2 ⟨rfl, rfl, by omega⟩
        rw [none, holds]
        rfl
      · rw [ite_eq_right hit]
        show positions.first? c i p = _
        rw [exact.first c i p positive]
        cases found : revisions.find? (Holds c i p) with
        | some r => rfl
        | none =>
          have skip : Holds c i p row = false := by
            cases holdsRow : Holds c i p row with
            | false => rfl
            | true =>
              have over := above positive found holdsRow
              obtain ⟨rc, ri, enough⟩ := holds_true.1 holdsRow
              exact absurd ⟨rc.symm, ri.symm, over, by omega⟩ hit
          rw [skip]
          rfl
    · intro c i p positive
      show p ≤ ((positions.counts.insert (row.caller, row.id) row.attempts.length).get?
        (c, i)).getD 0 ↔ _
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, rowCompare_eq]
      by_cases same : (row.caller, row.id) = (c, i)
      · rw [ite_eq_left same]
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        rw [Option.getD_some]
        constructor
        · intro upto
          by_cases old : p ≤ seen
          · obtain ⟨r, mem, holds⟩ := (counted p positive).1 old
            exact ⟨r, List.mem_append_left _ mem, holds⟩
          · exact ⟨row, List.mem_append_right _ (List.mem_singleton_self _),
              holds_true.2 ⟨rfl, rfl, upto⟩⟩
        · rintro ⟨r, mem, holds⟩
          rcases List.mem_append.1 mem with mem | mem
          · have := (counted p positive).2 ⟨r, mem, holds⟩
            omega
          · rw [List.mem_singleton] at mem
            subst mem
            exact (holds_true.1 holds).2.2
      · rw [ite_eq_right same]
        have unchanged := exact.count c i p positive
        simp only [countOf, Std.TreeMap.get?_eq_getElem?] at unchanged
        rw [unchanged]
        constructor
        · rintro ⟨r, mem, holds⟩
          exact ⟨r, List.mem_append_left _ mem, holds⟩
        · rintro ⟨r, mem, holds⟩
          rcases List.mem_append.1 mem with mem | mem
          · exact ⟨r, mem, holds⟩
          · rw [List.mem_singleton] at mem
            subst mem
            obtain ⟨rc, ri, -⟩ := holds_true.1 holds
            exact absurd (by rw [rc, ri]) same
  · rw [ite_eq_right crosses]
    constructor
    · intro c i p positive
      rw [exact.first c i p positive, List.find?_append, List.find?_cons, List.find?_nil]
      cases found : revisions.find? (Holds c i p) with
      | some r => rfl
      | none =>
        have skip : Holds c i p row = false := by
          cases holdsRow : Holds c i p row with
          | false => rfl
          | true =>
            have over := above positive found holdsRow
            exact absurd (Nat.lt_of_lt_of_le over (holds_true.1 holdsRow).2.2) crosses
        rw [skip]
        rfl
    · intro c i p positive
      rw [exact.count c i p positive]
      constructor
      · rintro ⟨r, mem, holds⟩
        exact ⟨r, List.mem_append_left _ mem, holds⟩
      · rintro ⟨r, mem, holds⟩
        rcases List.mem_append.1 mem with mem | mem
        · exact ⟨r, mem, holds⟩
        · rw [List.mem_singleton] at mem
          subst mem
          obtain ⟨rc, ri, enough⟩ := holds_true.1 holds
          subst rc ri
          exact (counted p positive).1 (by omega)

theorem extend_for {positions : PositionIndex} {revisions : List Row}
    (exact : PositionsFor positions revisions) :
    ∀ more : List Row, PositionsFor (positions.extend more) (revisions ++ more)
  | [] => by simpa [PositionIndex.extend] using exact
  | row :: rest => by
    have next := extend_for (push_for exact row) rest
    simpa [PositionIndex.extend, List.foldl_cons] using next

/-! ### States -/

theorem positionsExact_ofState (state : State) :
    PositionsExact (PositionIndex.ofState state) state := by
  have built := extend_for empty_for state.revisions.toList
  simpa [PositionsExact, PositionIndex.ofState, FvapiProof.Store.Hist.drop_eq] using built

theorem positionsExact_empty {state : State} (empty : state.revisions.toList = []) :
    PositionsExact {} state := by
  unfold PositionsExact
  rw [empty]
  exact empty_for

theorem positionsExact_extend {positions : PositionIndex} {base state : State}
    (exact : PositionsExact positions base)
    (grown : base.revisions.toList <+: state.revisions.toList) :
    PositionsExact (positions.extend (state.revisions.drop base.revisions.length)) state := by
  obtain ⟨fresh, same⟩ := grown
  have dropped : state.revisions.drop base.revisions.length = fresh := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← same]
    simp
  unfold PositionsExact
  rw [dropped, ← same]
  exact extend_for exact fresh

/-! ### Lookups -/

theorem first?_eq {positions : PositionIndex} {state : State} (exact : PositionsExact positions
    state) {caller id : String} {position : Nat} (positive : 0 < position) :
    positions.first? caller id position =
      (state.revisions.find? (Holds caller id position)).map Row.revision := by
  rw [FvapiProof.Store.Hist.find?_eq]
  exact exact.first caller id position positive

/-- Over an exact sidecar (`first`) for `state`, the generation twin with the N6a generation
lookup = the N6a indexed oracle: every stream arm, position zero + misses included. -/
theorem expectedStreamGenerationBy_eq {gens : GenIndex} {rows : RowIndex} {base state : State}
    {positions : PositionIndex} (rowExact : RowExact rows base)
    (grown : base.revisions.toList <+: state.revisions.toList)
    (exact : PositionsExact positions state) :
    expectedStreamGenerationBy positions.first? (introducedGenerationIdx gens base state) state =
      expectedStreamGenerationIdx gens rows base state := by
  funext stream position
  unfold expectedStreamGenerationBy expectedStreamGenerationIdx
  by_cases zero : position = 0
  · simp [zero]
  simp only [zero, ↓reduceIte]
  cases stream with
  | attempts caller id =>
    dsimp only
    rw [first?_eq exact (Nat.pos_of_ne_zero zero), attemptsRevisionIdx_eq rowExact grown]
    cases state.revisions.find? (Holds caller id position) <;> rfl
  | _ => rfl

end FvapiProof.Store.A3Positions
