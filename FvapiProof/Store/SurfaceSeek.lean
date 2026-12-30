import FvapiProof.Store.SurfaceStreams
import FvapiProof.Store.SurfaceIndex

open private Fvapi.Store.seekNode from FvapiRef.Store.History
open private FvapiProof.Store.Model.findUnique from FvapiProof.Store.SurfaceIndex

namespace FvapiProof.Store.History

open FvapiSpec.StoreModel FvapiProof.Store.Formats

private theorem adjacentOrdered (ranges : List Fvapi.Store.Range)
    (valid : ∀ range ∈ ranges, range.Valid) (adjacent : Fvapi.Store.AdjacentRanges ranges) :
    ranges.Pairwise (fun a b => a.last < b.first) := by
  induction ranges with
  | nil => exact .nil
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons second tail =>
      have neighbors : first.last + 1 = second.first := adjacent.1
      have ordered := ih (fun range member => valid range (by simp [member])) adjacent.2
      apply List.pairwise_cons.mpr
      refine ⟨?_, ordered⟩
      intro range member
      rcases List.mem_cons.mp member with rfl | later
      · omega
      · have after := (List.pairwise_cons.mp ordered).1 range later
        have nonempty := valid second (by simp)
        have lower := nonempty.2.1
        omega

private theorem intervalUnique {α : Type} (range : α → Fvapi.Store.Range) (items : List α)
    (ordered : items.Pairwise (fun a b => (range a).last < (range b).first))
    (a b : α) (left : a ∈ items) (right : b ∈ items) (position : Nat)
    (aFirst : (range a).first ≤ position) (aLast : position ≤ (range a).last)
    (bFirst : (range b).first ≤ position) (bLast : position ≤ (range b).last) : a = b := by
  induction items with
  | nil => simp at left
  | cons head tail ih =>
    obtain ⟨after, ordered⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp left with leftHead | leftTail
    · rcases List.mem_cons.mp right with rightHead | rightTail
      · exact leftHead.trans rightHead.symm
      · have lower := after b rightTail
        rw [← leftHead] at lower
        omega
    · rcases List.mem_cons.mp right with rightHead | rightTail
      · have lower := after a leftTail
        rw [← rightHead] at lower
        omega
      · exact ih ordered leftTail rightTail

private theorem selectedInterval {α : Type} (range : α → Fvapi.Store.Range) (items : List α)
    (ordered : items.Pairwise (fun a b => (range a).last < (range b).first))
    (item : α) (member : item ∈ items) (position : Nat)
    (first : (range item).first ≤ position) (last : position ≤ (range item).last) :
    items.find? (fun candidate => (range candidate).first ≤ position &&
      position ≤ (range candidate).last) = some item := by
  apply FvapiProof.Store.Model.findUnique items _ item member
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨first, last⟩
  · intro candidate present selected
    simp only [Bool.and_eq_true, decide_eq_true_eq] at selected
    exact intervalUnique range items ordered candidate item present member position
      selected.1 selected.2 first last

private theorem mappedRangesOrdered {α : Type} (range : α → Fvapi.Store.Range)
    (items : List α) (parent : Fvapi.Store.Range)
    (exactness : Fvapi.Store.RangesExact parent (items.map range)) :
    items.Pairwise (fun a b => (range a).last < (range b).first) := by
  exact List.pairwise_map.mp
    (adjacentOrdered _ exactness.2.2.1 exactness.2.2.2.2.2.2)

theorem seekNodeExact (fuel : Nat) (directory : Fvapi.Store.Directory) (position : Nat)
    (valid : directory.Valid) (adequate : directory.level + 1 ≤ fuel)
    (path : List (Fvapi.Store.RecordRef .historyNode)) (block : Fvapi.Store.Block) :
    Fvapi.Store.seekNode fuel directory position = some (path, block) ↔
      Fvapi.Store.Seek position directory path block := by
  induction fuel generalizing directory path block with
  | zero => omega
  | succ fuel ih =>
    cases directory with
    | leaf reference stream summary blocks =>
      cases valid with
      | leaf referenceValid positive cap ranges elements =>
        have ordered := mappedRangesOrdered Fvapi.Store.Block.range blocks summary ranges
        constructor
        · intro observed
          obtain ⟨selected, selectedAt, selectedValue⟩ := Option.map_eq_some_iff.mp observed
          have member := List.mem_of_find?_eq_some selectedAt
          have bounds := List.find?_some selectedAt
          simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
          cases selectedValue
          exact .leaf member bounds.1 bounds.2
        · intro trace
          cases trace with
          | leaf member first last =>
            have selected := selectedInterval Fvapi.Store.Block.range blocks ordered block member
              position first last
            simp only [Fvapi.Store.seekNode, selected, Option.map_some]
    | branch reference stream summary level blocks children =>
      cases valid with
      | branch referenceValid positive levelCap nonempty width childValid childShape
          ranges blockCount packed capacity =>
        have ordered := mappedRangesOrdered Fvapi.Store.Directory.range children summary ranges
        constructor
        · intro observed
          obtain ⟨selected, selectedAt, resultAt⟩ := Option.bind_eq_some_iff.mp observed
          obtain ⟨result, resultAt, selectedValue⟩ := Option.map_eq_some_iff.mp resultAt
          obtain ⟨prior, selectedBlock⟩ := result
          have member := List.mem_of_find?_eq_some selectedAt
          have bounds := List.find?_some selectedAt
          simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
          have childFuel : selected.level + 1 ≤ fuel := by
            have height := (childShape selected member).2
            change level + 1 ≤ fuel + 1 at adequate
            omega
          cases selectedValue
          exact .branch member bounds.1 bounds.2
            ((ih selected (childValid selected member) childFuel prior block).mp resultAt)
        · intro trace
          cases trace with
          | @branch _ _ _ _ _ _ child prior _ member first last childTrace =>
            have selected := selectedInterval Fvapi.Store.Directory.range children ordered child
              member position first last
            have childFuel : child.level + 1 ≤ fuel := by
              have height := (childShape child member).2
              change level + 1 ≤ fuel + 1 at adequate
              omega
            have found := (ih child (childValid child member) childFuel prior block).mpr childTrace
            simp only [Fvapi.Store.seekNode, selected, Option.bind_some, found, Option.map_some]

theorem seekForward {position : Nat} {directory : Fvapi.Store.Directory}
    {path : List (Fvapi.Store.RecordRef .historyNode)} {block : Fvapi.Store.Block}
    (trace : Fvapi.Store.Seek position directory path block) :
    FvapiSpec.Store.Seek position (toDirectory directory) (path.map toHistoryRef)
      (toBlock block) := by
  induction trace with
  | @leaf reference stream summary blocks selected member first last =>
    simp only [toDirectory, List.map_cons, List.map_nil]
    exact .leaf (block := toBlock selected) (List.mem_map.mpr ⟨_, member, rfl⟩) first last
  | @branch reference stream summary level blocks children child prior selected
      member first last trace ih =>
    simp only [toDirectory, List.map_cons]
    refine .branch (child := toDirectory child) (List.mem_map.mpr ⟨_, member, rfl⟩) ?_ ?_ ih
    · simpa only [directory_range_exact, range_first_exact] using first
    · simpa only [directory_range_exact, range_last_exact] using last

private theorem fromDirectoryRange (directory : FvapiSpec.Store.Directory) :
    (fromDirectory directory).range = fromRange directory.range := by
  cases directory <;>
    simp [fromDirectory, Fvapi.Store.Directory.range, FvapiSpec.Store.Directory.range]

theorem seekBack {position : Nat} {directory : FvapiSpec.Store.Directory}
    {path : List (FvapiSpec.Store.RecordRef .historyNode)} {block : FvapiSpec.Store.Block}
    (trace : FvapiSpec.Store.Seek position directory path block) :
    Fvapi.Store.Seek position (fromDirectory directory) (path.map fromHistoryRef)
      (fromBlock block) := by
  induction trace with
  | @leaf reference stream summary blocks selected member first last =>
    simp only [fromDirectory, List.map_cons, List.map_nil]
    exact .leaf (block := fromBlock selected) (List.mem_map.mpr ⟨_, member, rfl⟩) first last
  | @branch reference stream summary level blocks children child prior selected
      member first last trace ih =>
    simp only [fromDirectory, List.map_cons]
    refine .branch (child := fromDirectory child) (List.mem_map.mpr ⟨_, member, rfl⟩) ?_ ?_ ih
    · simpa only [fromDirectoryRange, fromRange] using first
    · simpa only [fromDirectoryRange, fromRange] using last

theorem seekTraceExact (directory : Fvapi.Store.Directory) (position : Nat)
    (valid : directory.Valid) (path : List (Fvapi.Store.RecordRef .historyNode))
    (block : Fvapi.Store.Block) :
    Fvapi.Store.seek directory position = some (path, block) ↔
      FvapiSpec.Store.Seek position (toDirectory directory) (path.map toHistoryRef)
      (toBlock block) := by
  rw [Fvapi.Store.seek, seekNodeExact _ _ _ valid (Nat.le_refl _) path block]
  constructor
  · exact seekForward
  · intro trace
    have converted := seekBack trace
    have pathRoundtrip : (path.map toHistoryRef).map fromHistoryRef = path := by
      clear trace converted
      induction path with
      | nil => rfl
      | cons head tail ih => simp only [List.map_cons, historyRefRoundTrip, ih]
    simpa only [directoryRoundTrip, blockRoundTrip, pathRoundtrip] using converted

private theorem adjacentCoverage (ranges : List Fvapi.Store.Range)
    (valid : ∀ range ∈ ranges, range.Valid) (adjacent : Fvapi.Store.AdjacentRanges ranges)
    (first last : Fvapi.Store.Range) (headAt : ranges.head? = some first)
    (lastAt : ranges.getLast? = some last) (position : Nat) :
    (∃ range ∈ ranges, range.first ≤ position ∧ position ≤ range.last) ↔
      first.first ≤ position ∧ position ≤ last.last := by
  induction ranges generalizing first last position with
  | nil => simp at headAt
  | cons head rest ih =>
    have same : head = first := Option.some.inj headAt
    subst first
    cases rest with
    | nil =>
      have same : head = last := Option.some.inj lastAt
      subst last
      simp
    | cons next tail =>
      have tailLast : (next :: tail).getLast? = some last := by
        simpa only [List.getLast?_cons_cons] using lastAt
      have coverTail := ih (fun range member => valid range (List.mem_cons_of_mem head member))
        adjacent.2 next last rfl tailLast position
      have tailEnd := ih (fun range member => valid range (List.mem_cons_of_mem head member))
        adjacent.2 next last rfl tailLast next.first
      have nextRange := valid next (by simp)
      have endBound : next.first ≤ last.last :=
        (tailEnd.mp ⟨next, by simp, Nat.le_refl _, nextRange.2.1⟩).2
      have adjacent : head.last + 1 = next.first := adjacent.1
      have headRange := valid head (by simp)
      have headOrder : head.first ≤ head.last := headRange.2.1
      constructor
      · rintro ⟨range, member, lower, upper⟩
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨lower, by omega⟩
        · have bounds := coverTail.mp ⟨range, later, lower, upper⟩
          exact ⟨by omega, bounds.2⟩
      · rintro ⟨lower, upper⟩
        by_cases inside : position ≤ head.last
        · exact ⟨head, by simp, lower, inside⟩
        · have after : next.first ≤ position := by omega
          obtain ⟨range, member, first, last⟩ := coverTail.mpr ⟨after, upper⟩
          exact ⟨range, List.mem_cons_of_mem head member, first, last⟩

private theorem rangesCoverage (parent : Fvapi.Store.Range) (ranges : List Fvapi.Store.Range)
    (exactness : Fvapi.Store.RangesExact parent ranges) (position : Nat) :
    (∃ range ∈ ranges, range.first ≤ position ∧ position ≤ range.last) ↔
      parent.first ≤ position ∧ position ≤ parent.last := by
  obtain ⟨first, headAt, firstAt⟩ := Option.map_eq_some_iff.mp exactness.2.2.2.1
  obtain ⟨last, lastAt, endAt⟩ := Option.map_eq_some_iff.mp exactness.2.2.2.2.1
  simpa only [firstAt, endAt] using adjacentCoverage ranges exactness.2.2.1
    exactness.2.2.2.2.2.2 first last headAt lastAt position

private theorem mappedRangesCoverage {α : Type} (range : α → Fvapi.Store.Range)
    (items : List α) (parent : Fvapi.Store.Range)
    (exactness : Fvapi.Store.RangesExact parent (items.map range)) (position : Nat) :
    (∃ item ∈ items, (range item).first ≤ position ∧ position ≤ (range item).last) ↔
      parent.first ≤ position ∧ position ≤ parent.last := by
  simpa only [FvapiProof.Store.Formats.list_exists_map_exact] using
    rangesCoverage parent (items.map range) exactness position

theorem seekExists (directory : Fvapi.Store.Directory) (valid : directory.Valid)
    (position : Nat) :
    (∃ path block, Fvapi.Store.Seek position directory path block) ↔
      directory.range.first ≤ position ∧ position ≤ directory.range.last := by
  induction valid with
  | leaf referenceValid positive cap ranges elements =>
    constructor
    · rintro ⟨path, block, trace⟩
      cases trace with
      | leaf member first last =>
        exact (mappedRangesCoverage _ _ _ ranges position).mp ⟨block, member, first, last⟩
    · intro inside
      obtain ⟨block, member, first, last⟩ :=
        (mappedRangesCoverage _ _ _ ranges position).mpr inside
      exact ⟨_, block, .leaf member first last⟩
  | branch referenceValid positive levelCap nonempty width childValid childShape ranges
      blockCount packed capacity ih =>
    constructor
    · rintro ⟨path, block, trace⟩
      cases trace with
      | @branch _ _ _ _ _ _ child prior _ member first last childTrace =>
        exact (mappedRangesCoverage _ _ _ ranges position).mp ⟨child, member, first, last⟩
    · intro inside
      obtain ⟨child, member, first, last⟩ :=
        (mappedRangesCoverage _ _ _ ranges position).mpr inside
      obtain ⟨path, block, trace⟩ := (ih child member).mpr ⟨first, last⟩
      exact ⟨_, block, .branch member first last trace⟩

theorem seekNoneExact (directory : Fvapi.Store.Directory) (valid : directory.Valid)
    (position : Nat) :
    Fvapi.Store.seek directory position = none ↔ position < directory.range.first ∨
      directory.range.last < position := by
  constructor
  · intro absent
    by_cases first : position < directory.range.first
    · exact Or.inl first
    · by_cases last : directory.range.last < position
      · exact Or.inr last
      · have inside : directory.range.first ≤ position ∧ position ≤ directory.range.last := by
          omega
        obtain ⟨path, block, trace⟩ := (seekExists directory valid position).mpr inside
        have found := (seekNodeExact (directory.level + 1) directory position valid
          (Nat.le_refl _) path block).mpr trace
        change Fvapi.Store.seek directory position = some (path, block) at found
        rw [absent] at found
        contradiction
  · intro outside
    cases observed : Fvapi.Store.seek directory position with
    | none => rfl
    | some result =>
      obtain ⟨path, block⟩ := result
      have trace := (seekNodeExact (directory.level + 1) directory position valid
        (Nat.le_refl _) path block).mp observed
      have bounds := (seekExists directory valid position).mp ⟨path, block, trace⟩
      rcases outside with first | last <;> omega

private theorem mappedListRoundTrip {α β : Type} (forward : α → β) (back : β → α)
    (roundtrip : ∀ item, back (forward item) = item) (items : List α) :
    (items.map forward).map back = items := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, roundtrip, ih]

theorem mappedSeekTraceExact (directory : Fvapi.Store.Directory) (position : Nat)
    (valid : directory.Valid) (path : List (FvapiSpec.Store.RecordRef .historyNode))
    (block : FvapiSpec.Store.Block) :
    (Fvapi.Store.seek directory position).map (fun result =>
      (result.1.map toHistoryRef, toBlock result.2)) = some (path, block) ↔
      FvapiSpec.Store.Seek position (toDirectory directory) path block := by
  constructor
  · intro observed
    obtain ⟨actual, found, same⟩ := Option.map_eq_some_iff.mp observed
    obtain ⟨prior, selected⟩ := actual
    cases same
    exact (seekTraceExact directory position valid prior selected).mp found
  · intro trace
    have native := seekBack trace
    rw [directoryRoundTrip] at native
    have found := (seekNodeExact (directory.level + 1) directory position valid
      (Nat.le_refl _) (path.map fromHistoryRef) (fromBlock block)).mpr native
    change Fvapi.Store.seek directory position = some (path.map fromHistoryRef, fromBlock block)
      at found
    rw [found]
    simp only [Option.map_some, blockSpecRoundTrip,
      mappedListRoundTrip fromHistoryRef toHistoryRef historyRefSpecRoundTrip]

theorem productionSeekExact :
  ∀ (base : FvapiSpec.Store.PureSurface) (caller : String)
        (directory : FvapiSpec.Store.Directory) (position : Nat), directory.RootValid →
      (((FvapiSpec.Store.Formats.bindHistory caller base).seek directory position = none ↔
        position < directory.range.first ∨ directory.range.last < position) ∧
      ∀ path block,
        (FvapiSpec.Store.Formats.bindHistory caller base).seek directory position =
          some (path, block) ↔ FvapiSpec.Store.Seek position directory path block) := by
  intro base caller directory position valid
  have productionRoot : (fromDirectory directory).RootValid :=
    (directory_model_root_valid _).mp (by simpa only [directorySpecRoundTrip] using valid)
  constructor
  · change (Fvapi.Store.seek (fromDirectory directory) position).map _ = none ↔ _
    rw [Option.map_eq_none_iff, seekNoneExact _ productionRoot.1]
    simp only [fromDirectoryRange, fromRange]
  · intro path block
    change (Fvapi.Store.seek (fromDirectory directory) position).map _ = some (path, block) ↔ _
    simpa only [directorySpecRoundTrip] using
      mappedSeekTraceExact (fromDirectory directory) position productionRoot.1 path block

#print axioms productionSeekExact
#print axioms seekNoneExact
#print axioms seekExists
#print axioms seekNodeExact
#print axioms seekTraceExact

end FvapiProof.Store.History
