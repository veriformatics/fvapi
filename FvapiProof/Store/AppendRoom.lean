import FvapiProof.Store.AppendSplit

open private Fvapi.Store.branch Fvapi.Store.summary from Fvapi.Store.History

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

theorem blockCapacityExceedsOne (level : Nat) : 1 < Fvapi.Store.blockCapacity level := by
  have positive : 0 < 128 ^ level := Nat.pow_pos (by decide)
  simp only [Fvapi.Store.blockCapacity, Nat.pow_succ]
  omega

theorem appendSiblingInvariant (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (reference : Fvapi.Store.RecordRef .historyNode) (stream : Fvapi.Store.Stream)
    (range : Fvapi.Store.Range) (level blocks : Nat) (prior : List Fvapi.Store.Directory)
    (last sibling : Fvapi.Store.Directory) (block : Fvapi.Store.Block)
    (valid : (Fvapi.Store.Directory.branch reference stream range level blocks
      (prior ++ [last])).Valid) (streamValid : stream.Valid)
    (widthRoom : (prior ++ [last]).length < 128)
    (blocksBound : blocks + 1 ≤ Fvapi.Store.maxNumber)
    (countBound : range.count + block.range.count ≤ Fvapi.Store.maxNumber)
    (first : block.range.first = range.last + 1)
    (childInvariant : AppendNodeInvariant last block last (some sibling)) :
    AppendNodeInvariant (.branch reference stream range level blocks (prior ++ [last])) block
      (Fvapi.Store.branch caller hash stream level ((prior ++ [last]) ++ [sibling])) none := by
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
    have newValid : ∀ child ∈ (prior ++ [last]) ++ [sibling], child.Valid := by
      intro child member
      rcases List.mem_append.mp member with before | added
      · exact childValid child before
      · cases List.mem_singleton.mp added
        exact siblingValid
    have newShape : ∀ child ∈ (prior ++ [last]) ++ [sibling],
        child.stream = stream ∧ child.level + 1 = level := by
      intro child member
      rcases List.mem_append.mp member with before | added
      · exact childShape child before
      · cases List.mem_singleton.mp added
        exact ⟨siblingStream.trans lastShape.1, by omega⟩
    have previousBlocks : (prior.map Fvapi.Store.Directory.blocks).sum + last.blocks = blocks := by
      simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero] using blockCount.symm
    have newBlocks : (((prior ++ [last]) ++ [sibling]).map
        Fvapi.Store.Directory.blocks).sum = blocks + 1 := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, siblingBlocks]
      omega
    have newCapacity : (((prior ++ [last]) ++ [sibling]).map
        Fvapi.Store.Directory.blocks).sum < Fvapi.Store.blockCapacity level := by
      apply branchRoomOfTail (prior ++ [last]) sibling level
      · intro child member
        exact (childShape child member).2
      · exact allFull
      · omega
      · rw [siblingBlocks]
        exact blockCapacityExceedsOne _
      · omega
    have newPacked : Fvapi.Store.PackedChildren ((prior ++ [last]) ++ [sibling]) := by
      simpa only [Fvapi.Store.PackedChildren, List.dropLast_concat] using allFull
    have previousCount : ((prior.map Fvapi.Store.Directory.range).map
        Fvapi.Store.Range.count).sum + last.range.count = range.count := by
      simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero] using ranges.2.2.2.2.2.1
    have newCountBound : ((((prior ++ [last]) ++ [sibling]).map
        Fvapi.Store.Directory.range).map Fvapi.Store.Range.count).sum ≤ Fvapi.Store.maxNumber := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, siblingRange]
      omega
    have newAdjacent : Fvapi.Store.AdjacentRanges
        (((prior ++ [last]).map Fvapi.Store.Directory.range) ++ [sibling.range]) := by
      apply adjacentAppendLast _ _ ranges.2.2.2.2.2.2
      intro terminal selected
      have lastAt := ranges.2.2.2.2.1
      rw [selected] at lastAt
      have endpoint := Option.some.inj lastAt
      rw [siblingRange]
      omega
    have newRanges := summaryRangesExact
      (((prior ++ [last]) ++ [sibling]).map Fvapi.Store.Directory.range) (by simp) (by
        intro selected member
        obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp member
        exact directoryRangeValid child (newValid child childMember))
      (by simpa only [List.map_append, List.map_cons, List.map_nil] using newAdjacent) newCountBound
    let proposed := Fvapi.Store.branch caller hash stream level ((prior ++ [last]) ++ [sibling])
    have proposedValid : proposed.Valid := branchValid shape caller callerValid stream streamValid
      _ level _ levelPositive levelBound (by simp)
      (by simp only [List.length_append, List.length_singleton] at widthRoom ⊢; omega)
      newValid newShape newRanges newPacked (Nat.le_of_lt newCapacity)
      (by rw [newBlocks]; exact blocksBound)
    have proposedRange : proposed.range =
        ⟨range.first, block.range.last, range.count + block.range.count⟩ := by
      change Fvapi.Store.summary
        (((prior ++ [last]) ++ [sibling]).map Fvapi.Store.Directory.range) = _
      rw [List.map_append]
      simp only [List.map_cons, List.map_nil]
      rw [summaryAppendLast _ ranges.1 sibling.range, summaryExact range _ ranges, siblingRange]
    change AppendNodeInvariant _ block proposed none
    refine ⟨proposedValid, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [proposed, Fvapi.Store.branch, Fvapi.Store.Directory.flatten,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, siblingFlatten]
    · change (((prior ++ [last]) ++ [sibling]).map Fvapi.Store.Directory.blocks).sum = blocks + 1
      exact newBlocks
    · rw [proposedRange]
      rfl
    · rw [proposedRange]
    · rw [proposedRange]
      rfl
    · have room := newCapacity
      rw [newBlocks] at room
      exact Nat.lt_trans (Nat.lt_succ_self blocks) room
    · dsimp only [proposed]
      rw [Fvapi.Store.branch]
      exact offsetSpineAppendLast reference _ stream range _ level blocks _ (prior ++ [last])
        sibling

#print axioms blockCapacityExceedsOne
#print axioms appendSiblingInvariant

end FvapiProof.Store.History
