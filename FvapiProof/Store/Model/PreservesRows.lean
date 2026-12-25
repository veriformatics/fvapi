import FvapiProof.Store.SurfaceIndex
import FvapiProof.Store.Model.Causal

namespace FvapiProof.Store.Model

open FvapiSpec.Store

theorem rowOriginMember {state : State} (valid : state.Valid) {row : Row}
    (member : row ∈ state.revisions) : row.origin ∈ state.origins := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := valid
  exact (rows row member).2.1

theorem rowValid {state : State} (valid : state.Valid) {row : Row}
    (member : row ∈ state.revisions) : row.Valid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := valid
  exact (rows row member).1

theorem rowSequence {state : State} (valid : state.Valid) {row : Row}
    (member : row ∈ state.revisions) :
    ((state.revisions.filter fun r => r.caller == row.caller && r.id == row.id).map Row.revision) =
      List.range' 1 (state.revisions.filter fun r => r.caller == row.caller &&
        r.id == row.id).length := by
  have shape := (rowValid valid member).1
  have origin := rowOriginMember valid member
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, origins, _⟩ := valid
  simpa only [← shape.1, ← shape.2.1] using (origins row.origin origin).2.2.2

theorem findReverseLastFilter {α : Type} (items : List α) (predicate : α → Bool) :
    items.reverse.find? predicate = (items.filter predicate).getLast? := by
  induction items with
  | nil => simp
  | cons head tail ih =>
    rw [List.reverse_cons, List.find?_append, ih]
    cases selected : predicate head
    · simp only [List.find?_cons, selected, List.find?_nil, List.filter_cons,
        Bool.false_eq_true, ↓reduceIte, Option.or_none]
    · simp only [List.find?_cons, selected, List.filter_cons, ↓reduceIte]
      cases tail.filter predicate with
      | nil => rfl
      | cons first rest => simp [List.getLast?_cons, Option.or]

theorem rangeLast (count : Nat) : (List.range' 1 (count + 1)).getLast? = some (count + 1) := by
  rw [List.range'_1_concat]
  simp [Nat.add_comm]

theorem latestRowRevision {state : State} (valid : state.Valid) {caller id : String} {old : Row}
    (selected : latestRow state caller id = some old) :
    old.revision = (state.revisions.filter fun row => row.caller == caller && row.id == id).length ∧
      ∀ row ∈ state.revisions, row.caller = caller → row.id = id → row.revision ≤ old.revision := by
  obtain ⟨current, callerEqual, idEqual⟩ := selectedCurrentRow state caller id old selected
  have member := (List.mem_filter.mp current).1
  have sequence := rowSequence valid member
  rw [callerEqual, idEqual] at sequence
  have last := congrArg (Option.map Row.revision) selected
  rw [latestRow, findReverseLastFilter] at last
  rw [← List.getLast?_map, sequence] at last
  have positive : 0 < (state.revisions.filter fun row =>
      row.caller == caller && row.id == id).length := by
    apply List.length_pos_iff.mpr
    exact List.ne_nil_of_mem (by simp [member, callerEqual, idEqual] : old ∈
      state.revisions.filter fun row => row.caller == caller && row.id == id)
  have lastAt : old.revision = (state.revisions.filter fun row =>
      row.caller == caller && row.id == id).length := by
    obtain ⟨count, length⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
      (state.revisions.filter fun row => row.caller == caller && row.id == id).length ≠ 0)
    rw [length, rangeLast] at last
    simpa only [Option.map_some, Option.some.injEq, length] using last.symm
  refine ⟨lastAt, ?_⟩
  intro row present sameCaller sameId
  have included : row.revision ∈ (state.revisions.filter fun r =>
      r.caller == caller && r.id == id).map Row.revision :=
    List.mem_map.mpr ⟨row, by simp [present, sameCaller, sameId], rfl⟩
  rw [sequence] at included
  obtain ⟨index, bound, equal⟩ := List.mem_range'.mp included
  omega

theorem selectionRowFresh {state : State} {command : Command} {facts : Facts} {ids : Selection}
    (allocation : Allocations state command facts (.ok ids)) {id : String}
    (selected : ids.row = some id) : Hex 32 id ∧ id ∉ allocatedIds state := by
  cases allocation with
  | none _ _ => cases selected
  | answer _ _ _ => cases selected
  | row _ _ allocated =>
    cases selected
    obtain ⟨_, _, _, fresh⟩ := allocationConsumes allocated
    exact fresh _ rfl
  | both _ _ allocated _ =>
    cases selected
    obtain ⟨_, _, _, fresh⟩ := allocationConsumes allocated
    exact fresh _ rfl

theorem selectionAnswerFresh {state : State} {command : Command} {facts : Facts} {ids : Selection}
    (allocation : Allocations state command facts (.ok ids)) {id : String}
    (selected : ids.answer = some id) : Hex 32 id ∧ id ∉ allocatedIds state := by
  cases allocation with
  | none _ _ => cases selected
  | row _ _ _ => cases selected
  | answer _ _ allocated =>
    cases selected
    obtain ⟨_, _, _, fresh⟩ := allocationConsumes allocated
    exact fresh _ rfl
  | both _ _ _ allocated =>
    cases selected
    obtain ⟨_, _, _, fresh⟩ := allocationConsumes allocated
    have result := fresh _ rfl
    exact ⟨result.1, fun member => result.2 (List.mem_cons_of_mem _ member)⟩

end FvapiProof.Store.Model
