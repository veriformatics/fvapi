import FvapiProof.Store.AppendList

open private FvapiProof.Store.History.expectedBlockKind from FvapiProof.Store.AppendTop

namespace FvapiProof.Store.History

theorem flattenLength (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    directory.flatten.length = directory.blocks := by
  induction valid with
  | leaf => simp only [Fvapi.Store.Directory.flatten, Fvapi.Store.Directory.blocks]
  | @branch reference stream range level blocks children referenceValid levelPositive levelBound
      positive width childValid childShape ranges blockCount packed capacity ih =>
    simp only [Fvapi.Store.Directory.flatten, Fvapi.Store.Directory.blocks]
    rw [List.length_flatMap, blockCount]
    apply congrArg List.sum
    apply List.map_congr_left
    intro child member
    exact ih child member

theorem natSumFlatMap {α : Type} (items : List α) (values : α → List Nat) :
    (items.flatMap values).sum = (items.map (fun item => (values item).sum)).sum := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem flattenCount (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    ((directory.flatten.map Fvapi.Store.Block.range).map Fvapi.Store.Range.count).sum =
      directory.range.count := by
  induction valid with
  | leaf _ _ _ ranges _ =>
    simpa only [Fvapi.Store.Directory.flatten, Fvapi.Store.Directory.range] using
      ranges.2.2.2.2.2.1
  | @branch reference stream range level blocks children referenceValid levelPositive levelBound
      positive width childValid childShape ranges blockCount packed capacity ih =>
    simp only [Fvapi.Store.Directory.flatten, Fvapi.Store.Directory.range]
    rw [List.map_flatMap, List.map_flatMap, natSumFlatMap]
    rw [← ranges.2.2.2.2.2.1]
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro child member
    simpa only [List.map_map, Function.comp_def] using ih child member

theorem flattenBlockFacts (directory : Fvapi.Store.Directory) (valid : directory.Valid)
    (block : Fvapi.Store.Block) (member : block ∈ directory.flatten) :
    block.stream = directory.stream ∧ block.range.Valid ∧ block.ref.Valid ∧
      block.ref.kind = FvapiProof.Store.History.expectedBlockKind directory.stream := by
  induction valid generalizing block with
  | @leaf reference stream range blocks referenceValid positive width ranges elements =>
    simp only [Fvapi.Store.Directory.flatten] at member
    obtain ⟨sameStream, referenceValid, kind⟩ := elements block member
    refine ⟨sameStream, ranges.2.2.1 block.range (List.mem_map.mpr ⟨block, member, rfl⟩),
      referenceValid, ?_⟩
    cases stream <;> exact kind
  | @branch reference stream range level blocks children referenceValid levelPositive levelBound
      positive width childValid childShape ranges blockCount packed capacity ih =>
    simp only [Fvapi.Store.Directory.flatten] at member
    obtain ⟨child, childMember, selected⟩ := List.mem_flatMap.mp member
    obtain ⟨sameStream, rangeValid, referenceValid, kind⟩ := ih child childMember block selected
    refine ⟨sameStream.trans (childShape child childMember).1, rangeValid, referenceValid, ?_⟩
    change block.ref.kind = FvapiProof.Store.History.expectedBlockKind stream
    rw [← (childShape child childMember).1]
    exact kind

#print axioms flattenLength
#print axioms flattenCount
#print axioms flattenBlockFacts

end FvapiProof.Store.History
