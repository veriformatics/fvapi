import FvapiProof.Store.AppendRoom

open private Fvapi.Store.appendNode Fvapi.Store.branch from Fvapi.Store.History

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

/-- Original recursion/fuel, with each returned branch tied to its independent data invariant. -/
theorem appendNodeExact (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (fuel : Nat) (directory : Fvapi.Store.Directory) (block : Fvapi.Store.Block)
    (valid : directory.Valid) (streamValid : directory.stream.Valid)
    (sameStream : block.stream = directory.stream) (blockRange : block.range.Valid)
    (blockRef : block.ref.Valid)
    (kind : match directory.stream with
      | .checkpoint _ => block.ref.kind = .indexChunk | _ => block.ref.kind = .segment)
    (first : block.range.first = directory.range.last + 1)
    (blocksBound : directory.blocks + 1 ≤ Fvapi.Store.maxNumber)
    (countBound : directory.range.count + block.range.count ≤ Fvapi.Store.maxNumber)
    (fuelBound : directory.level < fuel) :
    ∃ next sibling, Fvapi.Store.appendNode caller hash fuel directory block = .ok (next, sibling) ∧
      AppendNodeInvariant directory block next sibling := by
  induction fuel generalizing directory with
  | zero => omega
  | succ fuel ih =>
    cases directory with
    | leaf reference stream range blocks =>
      exact appendLeafExact shape caller callerValid fuel reference stream range blocks block
        valid streamValid sameStream blockRange blockRef (by cases stream <;> exact kind)
        first countBound
    | branch reference stream range level blocks children =>
      change stream.Valid at streamValid
      change block.stream = stream at sameStream
      change block.range.first = range.last + 1 at first
      change blocks + 1 ≤ Fvapi.Store.maxNumber at blocksBound
      change range.count + block.range.count ≤ Fvapi.Store.maxNumber at countBound
      change level < fuel + 1 at fuelBound
      have originalValid := valid
      cases valid with
      | branch referenceValid levelPositive levelBound positive width childValid childShape ranges
          blockCount packed capacity =>
        cases lastAt : children.getLast? with
        | none =>
          have empty := List.getLast?_eq_none_iff.mp lastAt
          rw [empty] at positive
          simp at positive
        | some last =>
          obtain ⟨prior, childrenAt⟩ := List.getLast?_eq_some_iff.mp lastAt
          subst children
          have lastMember : last ∈ prior ++ [last] := by simp
          have lastValid := childValid last lastMember
          have lastShape := childShape last lastMember
          have childStreamValid : last.stream.Valid := by
            rw [lastShape.1]
            exact streamValid
          have childStream : block.stream = last.stream := sameStream.trans lastShape.1.symm
          have childKind : (match last.stream with
              | .checkpoint _ => block.ref.kind = .indexChunk
              | _ => block.ref.kind = .segment) := by
            rw [lastShape.1]
            exact kind
          have previousBlocks : (prior.map Fvapi.Store.Directory.blocks).sum + last.blocks =
              blocks := by
            simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, Nat.add_zero] using blockCount.symm
          have previousCount : ((prior.map Fvapi.Store.Directory.range).map
              Fvapi.Store.Range.count).sum + last.range.count = range.count := by
            simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, Nat.add_zero] using ranges.2.2.2.2.2.1
          have endpoint : last.range.last = range.last := by
            simpa only [List.map_append, List.map_cons, List.map_nil, List.getLast?_concat,
              Option.map_some, Option.some.injEq] using ranges.2.2.2.2.1
          have childFirst : block.range.first = last.range.last + 1 := by omega
          have childBlocks : last.blocks + 1 ≤ Fvapi.Store.maxNumber := by omega
          have childCount : last.range.count + block.range.count ≤ Fvapi.Store.maxNumber := by
            omega
          have childFuel : last.level < fuel := by omega
          obtain ⟨childNext, sibling, childRun, childInvariant⟩ :=
            ih last lastValid childStreamValid childStream childKind childFirst childBlocks
              childCount childFuel
          cases sibling with
          | none =>
            refine ⟨Fvapi.Store.branch caller hash stream level
              (prior ++ [childNext]), none, ?_, ?_⟩
            · simp [Fvapi.Store.appendNode, Fvapi.Store.require, Bind.bind, Pure.pure,
                Except.bind, Except.pure, childRun]
            · exact replaceLastInvariant shape caller callerValid reference stream range level
                blocks prior last childNext block originalValid streamValid blocksBound countBound
                childInvariant
          | some sibling =>
            have sameNext : childNext = last := childInvariant.1
            subst childNext
            by_cases room : (prior ++ [last]).length < 128
            · refine ⟨Fvapi.Store.branch caller hash stream level ((prior ++ [last]) ++ [sibling]),
                none, ?_, ?_⟩
              · have roomNative : prior.length + 1 < 128 := by simpa using room
                simp [Fvapi.Store.appendNode, Fvapi.Store.require, Bind.bind, Pure.pure,
                Except.bind, Except.pure, childRun,
                  roomNative, List.append_assoc]
              · exact appendSiblingInvariant shape caller callerValid reference stream range level
                  blocks prior last sibling block originalValid streamValid room blocksBound
                  countBound first childInvariant
            · have full : (prior ++ [last]).length = 128 := by omega
              refine ⟨.branch reference stream range level blocks (prior ++ [last]),
                some (Fvapi.Store.branch caller hash stream level [sibling]), ?_, ?_⟩
              · have roomNative : ¬ prior.length + 1 < 128 := by simpa using room
                simp [Fvapi.Store.appendNode, Fvapi.Store.require, Bind.bind, Pure.pure,
                Except.bind, Except.pure, childRun,
                  roomNative]
              · exact splitBranchInvariant shape caller callerValid reference stream range level
                  blocks prior last sibling block originalValid streamValid full childInvariant

#print axioms appendNodeExact

end FvapiProof.Store.History
