import FvapiProof.Store.AppendBranch

open private Fvapi.Store.branch Fvapi.Store.summary from Fvapi.Store.History

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

theorem replaceLastInvariant (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (reference : Fvapi.Store.RecordRef .historyNode) (stream : Fvapi.Store.Stream)
    (range : Fvapi.Store.Range) (level blocks : Nat) (prior : List Fvapi.Store.Directory)
    (last childNext : Fvapi.Store.Directory) (block : Fvapi.Store.Block)
    (valid : (Fvapi.Store.Directory.branch reference stream range level blocks
      (prior ++ [last])).Valid) (streamValid : stream.Valid)
    (blocksBound : blocks + 1 ≤ Fvapi.Store.maxNumber)
    (countBound : range.count + block.range.count ≤ Fvapi.Store.maxNumber)
    (childInvariant : AppendNodeInvariant last block childNext none) :
    AppendNodeInvariant (.branch reference stream range level blocks (prior ++ [last])) block
      (Fvapi.Store.branch caller hash stream level (prior ++ [childNext])) none := by
  obtain ⟨nextValid, nextLevel, nextStream, nextFlatten, nextBlocks, nextFirst, nextLast,
    nextCount, lastRoom, shared⟩ := childInvariant
  cases valid with
  | branch referenceValid levelPositive levelBound positive width childValid childShape ranges
      blockCount packed capacity =>
    have lastMember : last ∈ prior ++ [last] := by simp
    have lastHeight := (childShape last lastMember).2
    have lastStream := (childShape last lastMember).1
    have priorHeights : ∀ child ∈ prior, child.level + 1 = level := by
      intro child member
      exact (childShape child (List.mem_append_left _ member)).2
    have priorFull : ∀ child ∈ prior,
        child.blocks = Fvapi.Store.blockCapacity child.level := by
      simpa only [Fvapi.Store.PackedChildren, List.dropLast_concat] using packed
    have oldRoom : blocks < Fvapi.Store.blockCapacity level := by
      rw [blockCount]
      exact branchRoomOfTail prior last level priorHeights priorFull lastHeight lastRoom
        (by simpa only [List.length_append, List.length_singleton] using width)
    have newValid : ∀ child ∈ prior ++ [childNext], child.Valid := by
      intro child member
      rcases List.mem_append.mp member with before | after
      · exact childValid child (List.mem_append_left _ before)
      · cases List.mem_singleton.mp after
        exact nextValid
    have newShape : ∀ child ∈ prior ++ [childNext],
        child.stream = stream ∧ child.level + 1 = level := by
      intro child member
      rcases List.mem_append.mp member with before | after
      · exact childShape child (List.mem_append_left _ before)
      · cases List.mem_singleton.mp after
        exact ⟨nextStream.trans lastStream, by omega⟩
    have previousCount : ((prior.map Fvapi.Store.Directory.range).map
        Fvapi.Store.Range.count).sum + last.range.count = range.count := by
      simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero] using ranges.2.2.2.2.2.1
    have newCountBound : (((prior ++ [childNext]).map Fvapi.Store.Directory.range).map
        Fvapi.Store.Range.count).sum ≤ Fvapi.Store.maxNumber := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, nextCount]
      omega
    have oldAdjacent : Fvapi.Store.AdjacentRanges
        (prior.map Fvapi.Store.Directory.range ++ [last.range]) := by
      simpa only [List.map_append, List.map_cons, List.map_nil] using ranges.2.2.2.2.2.2
    have newRanges := summaryRangesExact
      ((prior ++ [childNext]).map Fvapi.Store.Directory.range) (by simp) (by
        intro selected member
        obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp member
        exact directoryRangeValid child (newValid child childMember))
      (by simpa only [List.map_append, List.map_cons, List.map_nil] using
        adjacentReplaceLast _ last.range childNext.range nextFirst oldAdjacent) newCountBound
    have previousBlocks : (prior.map Fvapi.Store.Directory.blocks).sum + last.blocks = blocks := by
      simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero] using blockCount.symm
    have newBlocks : ((prior ++ [childNext]).map Fvapi.Store.Directory.blocks).sum =
        blocks + 1 := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, nextBlocks]
      omega
    have newPacked : Fvapi.Store.PackedChildren (prior ++ [childNext]) := by
      simpa only [Fvapi.Store.PackedChildren, List.dropLast_concat] using priorFull
    let proposed := Fvapi.Store.branch caller hash stream level (prior ++ [childNext])
    have proposedValid : proposed.Valid := branchValid shape caller callerValid stream streamValid
      _ level _ levelPositive levelBound (by simp)
      (by simpa only [List.length_append, List.length_singleton] using width)
      newValid newShape newRanges newPacked (by rw [newBlocks]; omega)
      (by rw [newBlocks]; exact blocksBound)
    have oldSummary : Fvapi.Store.summary (prior.map Fvapi.Store.Directory.range ++ [last.range]) =
        range := by
      simpa only [List.map_append, List.map_cons, List.map_nil] using summaryExact range _ ranges
    change AppendNodeInvariant _ block proposed none
    refine ⟨proposedValid, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [proposed, Fvapi.Store.branch, Fvapi.Store.Directory.flatten,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        nextFlatten, List.append_assoc]
    · change ((prior ++ [childNext]).map Fvapi.Store.Directory.blocks).sum = blocks + 1
      exact newBlocks
    · change (Fvapi.Store.summary ((prior ++ [childNext]).map Fvapi.Store.Directory.range)).first =
        range.first
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact (summaryFirstReplaceLast _ last.range childNext.range nextFirst).trans
        (congrArg Fvapi.Store.Range.first oldSummary)
    · change (Fvapi.Store.summary ((prior ++ [childNext]).map Fvapi.Store.Directory.range)).last =
        block.range.last
      simp only [List.map_append, List.map_cons, List.map_nil, summaryLastAppend, nextLast]
    · change (Fvapi.Store.summary ((prior ++ [childNext]).map Fvapi.Store.Directory.range)).count =
        range.count + block.range.count
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [summaryCountAppend]
      simp only [nextCount, Fvapi.Store.summary]
      omega
    · exact oldRoom
    · dsimp only [proposed]
      rw [Fvapi.Store.branch]
      apply offsetSpineReplaceLast reference _ stream range _ level blocks _ prior last childNext
        _ shared
      simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero] using blockCount

#print axioms replaceLastInvariant

end FvapiProof.Store.History
