import FvapiProof.Store.AppendReplace

open private Fvapi.Store.branch Fvapi.Store.summary from Fvapi.Store.History

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

theorem splitBranchInvariant (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (reference : Fvapi.Store.RecordRef .historyNode) (stream : Fvapi.Store.Stream)
    (range : Fvapi.Store.Range) (level blocks : Nat) (prior : List Fvapi.Store.Directory)
    (last sibling : Fvapi.Store.Directory) (block : Fvapi.Store.Block)
    (valid : (Fvapi.Store.Directory.branch reference stream range level blocks
      (prior ++ [last])).Valid) (streamValid : stream.Valid)
    (widthFull : (prior ++ [last]).length = 128)
    (childInvariant : AppendNodeInvariant last block last (some sibling)) :
    AppendNodeInvariant (.branch reference stream range level blocks (prior ++ [last])) block
      (.branch reference stream range level blocks (prior ++ [last]))
      (some (Fvapi.Store.branch caller hash stream level [sibling])) := by
  obtain ⟨_, lastFull, siblingValid, siblingLevel, siblingStream, siblingFlatten,
    siblingBlocks, siblingRange⟩ := childInvariant
  cases valid with
  | branch referenceValid levelPositive levelBound positive width childValid childShape ranges
      blockCount packed capacity =>
    have lastMember : last ∈ prior ++ [last] := by simp
    have lastShape := childShape last lastMember
    have allFull : ∀ child ∈ prior ++ [last],
        child.blocks = Fvapi.Store.blockCapacity child.level := by
      intro child member
      rcases List.mem_append.mp member with before | lastAt
      · apply packed child
        simpa only [List.dropLast_concat] using before
      · cases List.mem_singleton.mp lastAt
        exact lastFull
    have parentFull : blocks = Fvapi.Store.blockCapacity level := by
      rw [blockCount]
      exact branchFullOfChildren _ level (fun child member => (childShape child member).2)
        allFull widthFull
    have rangeValid : block.range.Valid := by
      rw [← siblingRange]
      exact directoryRangeValid sibling siblingValid
    have oneRanges : Fvapi.Store.RangesExact block.range [sibling.range] := by
      rw [siblingRange]
      simpa [Fvapi.Store.RangesExact, Fvapi.Store.AdjacentRanges] using rangeValid
    let proposed := Fvapi.Store.branch caller hash stream level [sibling]
    have oneCapacity : 1 ≤ Fvapi.Store.blockCapacity level := by
      have positive : 0 < 128 ^ (level + 1) := Nat.pow_pos (by decide)
      exact positive
    have proposedValid : proposed.Valid := branchValid shape caller callerValid stream streamValid
      block.range level [sibling] levelPositive levelBound (by simp) (by simp)
      (by intro child member; cases List.mem_singleton.mp member; exact siblingValid)
      (by
        intro child member
        cases List.mem_singleton.mp member
        exact ⟨siblingStream.trans lastShape.1, by omega⟩)
      oneRanges (by simp [Fvapi.Store.PackedChildren])
      (by simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        siblingBlocks] using oneCapacity)
      (by simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        siblingBlocks] using (show 1 ≤ Fvapi.Store.maxNumber by decide))
    refine ⟨rfl, parentFull, proposedValid, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Fvapi.Store.branch, Fvapi.Store.Directory.flatten,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, siblingFlatten]
    · change (List.map Fvapi.Store.Directory.blocks [sibling]).sum = 1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact siblingBlocks
    · change Fvapi.Store.summary [sibling.range] = block.range
      exact summaryExact block.range _ oneRanges

#print axioms splitBranchInvariant

end FvapiProof.Store.History
