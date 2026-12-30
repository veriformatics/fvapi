import FvapiProof.Store.AppendExecution

open private Fvapi.Store.branch Fvapi.Store.summary from Fvapi.Store.History

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

def RootAppendInvariant (old : Fvapi.Store.Directory) (block : Fvapi.Store.Block)
    (next : Fvapi.Store.Directory) : Prop :=
  next.RootValid ∧ next.stream = old.stream ∧ next.flatten = old.flatten ++ [block] ∧
    next.blocks = old.blocks + 1 ∧ next.range.first = old.range.first ∧
    next.range.last = block.range.last ∧
    next.range.count = old.range.count + block.range.count ∧ OffsetSpineShared old next

theorem rootValidOfMinimal (directory : Fvapi.Store.Directory) (valid : directory.Valid)
    (first : directory.range.first = 1) (bounded : directory.blocks ≤ Fvapi.Store.maxNumber)
    (minimal : directory.level = 0 ∨ 128 ^ directory.level < directory.blocks) :
    directory.RootValid := by
  refine ⟨valid, first, bounded, minimal, ?_⟩
  cases valid with
  | leaf => trivial
  | @branch reference stream range level blocks children referenceValid levelPositive levelBound
      positive width childValid childShape ranges blockCount packed capacity =>
    change 2 ≤ children.length
    cases children with
    | nil => simp at positive
    | cons child rest =>
      cases rest with
      | cons other tail => simp
      | nil =>
        have childCapacity := directoryCapacity child (childValid child (by simp))
        have height := (childShape child (by simp)).2
        have single : blocks = child.blocks := by simpa using blockCount
        have bound : child.blocks ≤ 128 ^ level := by
          simpa only [Fvapi.Store.blockCapacity, height] using childCapacity
        rcases minimal with zero | above
        · change level = 0 at zero
          omega
        · change 128 ^ level < blocks at above
          omega

theorem rootInvariantOfNode (old next : Fvapi.Store.Directory) (block : Fvapi.Store.Block)
    (valid : old.RootValid) (blocksBound : old.blocks + 1 ≤ Fvapi.Store.maxNumber)
    (invariant : AppendNodeInvariant old block next none) : RootAppendInvariant old block next := by
  obtain ⟨nextValid, nextLevel, nextStream, nextFlatten, nextBlocks, nextFirst, nextLast,
    nextCount, _, shared⟩ := invariant
  have minimal : next.level = 0 ∨ 128 ^ next.level < next.blocks := by
    rcases valid.2.2.2.1 with zero | above
    · exact Or.inl (nextLevel.trans zero)
    · apply Or.inr
      rw [nextLevel, nextBlocks]
      omega
  have nextRoot : next.RootValid := rootValidOfMinimal next nextValid
    (nextFirst.trans valid.2.1) (by rw [nextBlocks]; exact blocksBound) minimal
  exact ⟨nextRoot, nextStream, nextFlatten, nextBlocks, nextFirst, nextLast, nextCount, shared⟩

theorem splitRootInvariant (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (old sibling : Fvapi.Store.Directory) (block : Fvapi.Store.Block)
    (valid : old.RootValid) (streamValid : old.stream.Valid)
    (blocksBound : old.blocks + 1 ≤ Fvapi.Store.maxNumber)
    (countBound : old.range.count + block.range.count ≤ Fvapi.Store.maxNumber)
    (first : block.range.first = old.range.last + 1)
    (invariant : AppendNodeInvariant old block old (some sibling)) :
    RootAppendInvariant old block
      (Fvapi.Store.branch caller hash old.stream (old.level + 1) [old, sibling]) := by
  obtain ⟨_, full, siblingValid, siblingLevel, siblingStream, siblingFlatten,
    siblingBlocks, siblingRange⟩ := invariant
  have below := splitBelowTop old valid.1 blocksBound full
  have childrenValid : ∀ child ∈ [old, sibling], child.Valid := by
    intro child member
    rcases List.mem_cons.mp member with same | member
    · cases same
      exact valid.1
    · cases List.mem_singleton.mp member
      exact siblingValid
  have childrenShape : ∀ child ∈ [old, sibling],
      child.stream = old.stream ∧ child.level + 1 = old.level + 1 := by
    intro child member
    rcases List.mem_cons.mp member with same | member
    · cases same
      exact ⟨rfl, rfl⟩
    · cases List.mem_singleton.mp member
      exact ⟨siblingStream, by omega⟩
  have count : (([old, sibling].map Fvapi.Store.Directory.range).map
      Fvapi.Store.Range.count).sum ≤ Fvapi.Store.maxNumber := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      siblingRange] using countBound
  have ranges := summaryRangesExact ([old, sibling].map Fvapi.Store.Directory.range) (by simp)
    (by
      intro range member
      obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp member
      exact directoryRangeValid child (childrenValid child childMember))
    (by simp only [List.map_cons, List.map_nil, Fvapi.Store.AdjacentRanges, siblingRange];
        exact ⟨first.symm, True.intro⟩) count
  have packed : Fvapi.Store.PackedChildren [old, sibling] := by
    simpa [Fvapi.Store.PackedChildren] using full
  have nextCapacity : Fvapi.Store.blockCapacity (old.level + 1) =
      Fvapi.Store.blockCapacity old.level * 128 := by
    simp only [Fvapi.Store.blockCapacity, Nat.pow_succ]
  have capacity : ([old, sibling].map Fvapi.Store.Directory.blocks).sum ≤
      Fvapi.Store.blockCapacity (old.level + 1) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      siblingBlocks]
    rw [nextCapacity, full]
    have positive := blockCapacityExceedsOne old.level
    omega
  let proposed := Fvapi.Store.branch caller hash old.stream (old.level + 1) [old, sibling]
  have proposedValid : proposed.Valid := branchValid shape caller callerValid old.stream streamValid
    _ _ [old, sibling] (by omega) (by omega) (by simp) (by simp) childrenValid childrenShape ranges
    packed capacity (by simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, siblingBlocks] using blocksBound)
  have proposedBlocks : proposed.blocks = old.blocks + 1 := by
    change (List.map Fvapi.Store.Directory.blocks [old, sibling]).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      siblingBlocks]
  have proposedRange : proposed.range =
      ⟨old.range.first, block.range.last, old.range.count + block.range.count⟩ := by
    change Fvapi.Store.summary [old.range, sibling.range] = _
    simp [Fvapi.Store.summary, siblingRange]
  have minimal : proposed.level = 0 ∨ 128 ^ proposed.level < proposed.blocks := by
    apply Or.inr
    change 128 ^ (old.level + 1) < proposed.blocks
    rw [proposedBlocks, full]
    exact Nat.lt_succ_self _
  have rootValid : proposed.RootValid := rootValidOfMinimal proposed proposedValid
    (by rw [proposedRange]; exact valid.2.1)
    (by rw [proposedBlocks]; exact blocksBound) minimal
  change RootAppendInvariant old block proposed
  refine ⟨rootValid, rfl, ?_, proposedBlocks, ?_, ?_, ?_, ?_⟩
  · simp only [proposed, Fvapi.Store.branch, Fvapi.Store.Directory.flatten,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, siblingFlatten]
  · rw [proposedRange]
  · rw [proposedRange]
  · rw [proposedRange]
  · dsimp only [proposed]
    rw [Fvapi.Store.branch]
    exact offsetSpineGrowRoot _ _ _ _ _ old sibling

#print axioms rootValidOfMinimal
#print axioms rootInvariantOfNode
#print axioms splitRootInvariant

end FvapiProof.Store.History
