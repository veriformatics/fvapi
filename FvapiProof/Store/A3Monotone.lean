import FvapiProof.Store.K2Index
import FvapiProof.Store.A3Positions

/-! Store walks SW-A3 (A3b), attempt-length monotonic prefix (contract acceptance): in a valid state
each row's chronological revisions carry prefix-growing attempts (spec `State.Valid`: a row's
revisions are numbered 1…n chronologically, an earlier revision's attempts are a prefix of a later
one's), so their attempt counts never decrease. Over an exact sidecar a row's count is then its
latest revision's attempt count: each revision inserts exactly the positions its own appended
attempts cross (the "previous count" of `| SW-A3 |`). -/
namespace FvapiProof.Store.A3Monotone

open Fvapi.Store FvapiProof.Store.A3Positions

theorem toRow_mem {state : State} {row : Row} (mem : row ∈ state.revisions.toList) :
    FvapiSpec.StoreModel.toRow row ∈ (FvapiSpec.StoreModel.toState state).revisions := by
  simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq]
  exact List.mem_map_of_mem mem

/-- Chronological attempt counts never decrease along a row's revisions. -/
theorem attempts_mono {state : State} (valid : (FvapiSpec.StoreModel.toState state).Valid) :
    state.revisions.toList.Pairwise fun a b => a.caller = b.caller → a.id = b.id →
      a.attempts.length ≤ b.attempts.length := by
  have parts := valid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, originFacts, rows, evolution, _⟩ := parts
  rw [List.pairwise_iff_forall_sublist]
  intro a b sub sameCaller sameId
  have memA := toRow_mem (sub.subset (List.mem_cons_self ..))
  have memB := toRow_mem (sub.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have shape := (rows _ memA).1.1
  have numbered := ((originFacts _ (rows _ memA).2.1).2.2.2)
  -- both revisions lie in their origin's chronologically numbered revisions
  have mapped : List.Sublist [FvapiSpec.StoreModel.toRow a, FvapiSpec.StoreModel.toRow b]
      (FvapiSpec.StoreModel.toState state).revisions := by
    simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq]
    exact sub.map FvapiSpec.StoreModel.toRow
  have filtered := mapped.filter fun r =>
    r.caller == (FvapiSpec.StoreModel.toRow a).origin.caller &&
      r.id == (FvapiSpec.StoreModel.toRow a).origin.id
  have keepA : ((FvapiSpec.StoreModel.toRow a).caller ==
      (FvapiSpec.StoreModel.toRow a).origin.caller &&
      (FvapiSpec.StoreModel.toRow a).id == (FvapiSpec.StoreModel.toRow a).origin.id) = true := by
    simp [shape.1, shape.2.1]
  have keepB : ((FvapiSpec.StoreModel.toRow b).caller ==
      (FvapiSpec.StoreModel.toRow a).origin.caller &&
      (FvapiSpec.StoreModel.toRow b).id == (FvapiSpec.StoreModel.toRow a).origin.id) = true := by
    have callerB : (FvapiSpec.StoreModel.toRow b).caller =
        (FvapiSpec.StoreModel.toRow a).caller := sameCaller.symm
    have idB : (FvapiSpec.StoreModel.toRow b).id = (FvapiSpec.StoreModel.toRow a).id :=
      sameId.symm
    simp [callerB, idB, shape.1, shape.2.1]
  simp only [List.filter_cons, keepA, keepB, ↓reduceIte, List.filter_nil] at filtered
  have increasing := List.pairwise_lt_range' (s := 1)
    (n := ((FvapiSpec.StoreModel.toState state).revisions.filter fun r =>
      r.caller == (FvapiSpec.StoreModel.toRow a).origin.caller &&
        r.id == (FvapiSpec.StoreModel.toRow a).origin.id).length)
  rw [← numbered, List.pairwise_map] at increasing
  have lt := List.pairwise_pair.1 (increasing.sublist filtered)
  have older := (evolution _ memA _ memB sameCaller sameId lt).2.1
  have lengths := older.length_le
  simpa [FvapiSpec.StoreModel.toRow, FvapiProof.Store.Hist.length_eq] using lengths

/-- Over an exact sidecar of a valid state, a row's count = its latest revision's attempt count. -/
theorem count_latest {positions : PositionIndex} {state : State}
    (exact : PositionsExact positions state) (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (caller id : String) :
    countOf positions caller id =
      ((latestRow state caller id).map fun row => row.attempts.length).getD 0 := by
  have mono : ∀ a b : Row, List.Sublist [a, b] state.revisions.toList → a.caller = b.caller →
      a.id = b.id → a.attempts.length ≤ b.attempts.length :=
    fun _ _ sub => List.pairwise_iff_forall_sublist.1 (attempts_mono valid) sub
  -- the latest matching revision bounds every matching revision's count
  have bound : ∀ row ∈ state.revisions.toList, row.caller = caller → row.id = id →
      ∃ latest, latestRow state caller id = some latest ∧
        row.attempts.length ≤ latest.attempts.length := by
    intro row mem rc ri
    have reversed : row ∈ state.revisions.toList.reverse := List.mem_reverse.2 mem
    have hitsRow : (row.caller == caller && row.id == id) = true := by simp [rc, ri]
    cases found : state.revisions.toList.reverse.find? (fun r => r.caller == caller && r.id == id)
      with
    | none =>
      exact absurd hitsRow (List.find?_eq_none.1 found row reversed)
    | some latest =>
      refine ⟨latest, by simp [latestRow, FvapiProof.Store.Hist.findNewest?_eq, found], ?_⟩
      obtain ⟨hit, before, after, split, misses⟩ := List.find?_eq_some_iff_append.1 found
      have both : latest.caller = caller ∧ latest.id = id := by simpa using hit
      obtain ⟨lc, li⟩ := both
      rw [split] at reversed
      rcases List.mem_append.1 reversed with early | late
      · have miss := misses row early
        simp [hitsRow] at miss
      · rcases List.mem_cons.1 late with same | later
        · subst same
          exact Nat.le_refl _
        · have pair : List.Sublist [latest, row] state.revisions.toList.reverse := by
            rw [split]
            exact (List.Sublist.cons_cons _ (List.singleton_sublist.2 later)).trans
              (List.sublist_append_right _ _)
          have chron := List.reverse_sublist.2 (by simpa using pair)
          exact mono row latest (by simpa using chron) (rc.trans lc.symm) (ri.trans li.symm)
  have characterized : ∀ p, 0 < p → (p ≤ countOf positions caller id ↔
      p ≤ ((latestRow state caller id).map fun row => row.attempts.length).getD 0) := by
    intro p positive
    rw [exact.count caller id p positive]
    constructor
    · rintro ⟨row, mem, holds⟩
      obtain ⟨rc, ri, enough⟩ := holds_true.1 holds
      obtain ⟨latest, latestIs, le⟩ := bound row mem rc ri
      rw [latestIs]
      exact Nat.le_trans enough le
    · intro le
      cases latestIs : latestRow state caller id with
      | none =>
        rw [latestIs] at le
        simp at le
        omega
      | some latest =>
        rw [latestIs] at le
        simp only [Option.map_some, Option.getD_some] at le
        have found : state.revisions.toList.reverse.find? (fun r => r.caller == caller &&
            r.id == id) = some latest := by
          simpa [latestRow, FvapiProof.Store.Hist.findNewest?_eq] using latestIs
        have mem := List.mem_reverse.1 (List.mem_of_find?_eq_some found)
        have hit := List.find?_some found
        have both : latest.caller = caller ∧ latest.id = id := by simpa using hit
        exact ⟨latest, mem, holds_true.2 ⟨both.1, both.2, le⟩⟩
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro over
    have key := (characterized (countOf positions caller id) (by omega)).1 (Nat.le_refl _)
    omega
  · apply Classical.byContradiction
    intro under
    have key := (characterized (((latestRow state caller id).map fun row =>
      row.attempts.length).getD 0) (by omega)).2 (Nat.le_refl _)
    omega

end FvapiProof.Store.A3Monotone
