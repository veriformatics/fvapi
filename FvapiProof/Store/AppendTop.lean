import FvapiProof.Store.AppendRoot

open private Fvapi.Store.appendBlock Fvapi.Store.appendNode Fvapi.Store.leaf Fvapi.Store.branch
  Fvapi.Store.summary from Fvapi.Store.History

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

private def expectedBlockKind : Fvapi.Store.Stream → Fvapi.Store.Kind
  | .checkpoint _ => .indexChunk | _ => .segment

theorem headStepFromRoot (stream : Fvapi.Store.Stream) (count blocks : Nat)
    (old next : Fvapi.Store.Directory) (block : Fvapi.Store.Block)
    (valid : (Fvapi.Store.Head.mk stream count blocks (some old)).Valid)
    (oldStream : old.stream = stream) (oldCount : count = old.range.count)
    (oldBlocks : blocks = old.blocks) (blockStream : block.stream = stream)
    (invariant : RootAppendInvariant old block next) :
    Fvapi.Store.AppendDirectory ⟨stream, count, blocks, some old⟩
      ⟨stream, count + block.range.count, blocks + 1, some next⟩ [block] := by
  obtain ⟨rootValid, nextStream, nextFlatten, nextBlocks, nextFirst, nextLast,
    nextCount, shared⟩ := invariant
  refine ⟨valid, ⟨valid.1, Or.inr ⟨next, rfl, rootValid,
    nextStream.trans oldStream, ?_, ?_⟩⟩, rfl, ?_, ?_, ?_⟩
  · change count + block.range.count = next.range.count
    omega
  · change blocks + 1 = next.blocks
    omega
  · simpa only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      using nextFlatten.symm
  · intro selected member
    cases List.mem_singleton.mp member
    exact blockStream
  · intro before beforeAt after afterAt
    have sameBefore : old = before := by
      simpa only [Option.mem_def, Option.some.injEq] using beforeAt
    have sameAfter : next = after := by
      simpa only [Option.mem_def, Option.some.injEq] using afterAt
    cases sameBefore
    cases sameAfter
    intro object member sealed
    exact shared 0 object member (by simpa only [Nat.zero_add] using sealed)

theorem appendBlockExact (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (head : Fvapi.Store.Head) (block : Fvapi.Store.Block) (valid : head.Valid)
    (sameStream : block.stream = head.stream) (first : block.range.first = head.count + 1)
    (blockRange : block.range.Valid) (blockRef : block.ref.Valid)
    (kind : block.ref.kind = (match head.stream with
      | .checkpoint _ => .indexChunk | _ => .segment))
    (blocksBound : head.blocks + 1 ≤ Fvapi.Store.maxNumber)
    (countBound : head.count + block.range.count ≤ Fvapi.Store.maxNumber) :
    ∃ next, Fvapi.Store.appendBlock caller hash head block = .ok next ∧
      Fvapi.Store.AppendDirectory head next [block] ∧
      next.count = head.count + block.range.count ∧ next.blocks = head.blocks + 1 := by
  rcases head with ⟨stream, count, blocks, root⟩
  change block.stream = stream at sameStream
  change block.range.first = count + 1 at first
  have kindAt : block.ref.kind = expectedBlockKind stream := kind
  change blocks + 1 ≤ Fvapi.Store.maxNumber at blocksBound
  change count + block.range.count ≤ Fvapi.Store.maxNumber at countBound
  have allowed : ¬ (block.stream ≠ stream ∨ block.range.first ≠ count + 1 ∨
      ¬ block.range.Valid ∨ ¬ block.ref.Valid ∨
      block.ref.kind ≠ expectedBlockKind stream ∨
      Fvapi.Store.maxNumber < blocks + 1 ∨
      Fvapi.Store.maxNumber < count + block.range.count) := by
    rintro (bad | bad | bad | bad | bad | bad | bad)
    · exact bad sameStream
    · exact bad first
    · exact bad blockRange
    · exact bad blockRef
    · exact bad kindAt
    · omega
    · omega
  have originalValid := valid
  have streamValid : stream.Valid := valid.1
  rcases valid.2 with ⟨rootAt, countAt, blocksAt⟩ |
    ⟨old, rootAt, oldRoot, oldStream, oldCount, oldBlocks⟩
  · change root = none at rootAt
    change count = 0 at countAt
    change blocks = 0 at blocksAt
    subst root count blocks
    have oneRange : Fvapi.Store.RangesExact block.range [block.range] := by
      simpa [Fvapi.Store.RangesExact, Fvapi.Store.AdjacentRanges] using blockRange
    let proposed := Fvapi.Store.leaf caller hash stream [block]
    have proposedValid : proposed.Valid := leafValid shape caller callerValid stream streamValid
      block.range [block] (by simp) (by simp) oneRange (by
        intro selected member
        cases List.mem_singleton.mp member
        cases stream <;> exact ⟨sameStream, blockRef, kindAt⟩)
    have proposedRange : proposed.range = block.range := by
      change Fvapi.Store.summary [block.range] = block.range
      exact summaryExact block.range _ oneRange
    have proposedRoot : proposed.RootValid := rootValidOfMinimal proposed proposedValid
      (by rw [proposedRange]; exact first) (by change 1 ≤ Fvapi.Store.maxNumber; decide)
      (Or.inl rfl)
    let next : Fvapi.Store.Head := ⟨stream, block.range.count, 1, some proposed⟩
    have nextValid : next.Valid := by
      refine ⟨streamValid, Or.inr ⟨proposed, rfl, proposedRoot, rfl, ?_, rfl⟩⟩
      rw [proposedRange]
    refine ⟨next, ?_, ?_, by simp [next], by simp [next]⟩
    · cases stream <;>
        simp_all [Fvapi.Store.appendBlock, expectedBlockKind, Bind.bind, Pure.pure, Except.bind,
          Except.pure, next, proposed]
    · refine ⟨originalValid, nextValid, rfl, ?_, ?_, ?_⟩
      · simp [next, proposed, Fvapi.Store.leaf, Fvapi.Store.Directory.flatten]
      · intro selected member
        cases List.mem_singleton.mp member
        exact sameStream
      · intro before beforeAt
        simp only [Option.mem_def, reduceCtorEq] at beforeAt
  · change root = some old at rootAt
    subst root
    change old.stream = stream at oldStream
    change count = old.range.count at oldCount
    change blocks = old.blocks at oldBlocks
    have lastEqualsCount : old.range.last = old.range.count := by
      obtain ⟨_, _, _, _, _, span⟩ := directoryRangeValid old oldRoot.1
      have starts := oldRoot.2.1
      omega
    have childFirst : block.range.first = old.range.last + 1 := by omega
    have childBlocks : old.blocks + 1 ≤ Fvapi.Store.maxNumber := by omega
    have childCount : old.range.count + block.range.count ≤ Fvapi.Store.maxNumber := by omega
    have oldStreamValid : old.stream.Valid := by rw [oldStream]; exact streamValid
    have childKind : (match old.stream with
        | .checkpoint _ => block.ref.kind = .indexChunk | _ => block.ref.kind = .segment) := by
      rw [oldStream]
      cases stream <;> exact kindAt
    have fuel : old.level < 8 := by
      have bounded := directoryLevelBound old oldRoot.1
      omega
    obtain ⟨nextRoot, sibling, run, invariant⟩ := appendNodeExact shape caller callerValid 8 old
      block oldRoot.1 oldStreamValid (sameStream.trans oldStream.symm) blockRange blockRef childKind
      childFirst childBlocks childCount fuel
    cases sibling with
    | none =>
      let next : Fvapi.Store.Head :=
        ⟨stream, count + block.range.count, blocks + 1, some nextRoot⟩
      have rootStep := rootInvariantOfNode old nextRoot block oldRoot childBlocks invariant
      refine ⟨next, ?_, ?_, rfl, rfl⟩
      · cases stream <;>
          simp_all [Fvapi.Store.appendBlock, expectedBlockKind, Bind.bind, Pure.pure, Except.bind,
            Except.pure, next]
      · exact headStepFromRoot stream count blocks old nextRoot block originalValid oldStream
          oldCount oldBlocks sameStream rootStep
    | some sibling =>
      have sameNext : nextRoot = old := invariant.1
      subst nextRoot
      have full : old.blocks = Fvapi.Store.blockCapacity old.level := invariant.2.1
      have below := splitBelowTop old oldRoot.1 childBlocks full
      have noOverflow : ¬ 7 ≤ old.level := by omega
      let proposed := Fvapi.Store.branch caller hash old.stream (old.level + 1) [old, sibling]
      let next : Fvapi.Store.Head :=
        ⟨stream, count + block.range.count, blocks + 1, some proposed⟩
      have rootStep := splitRootInvariant shape caller callerValid old sibling block oldRoot
        oldStreamValid childBlocks childCount childFirst invariant
      refine ⟨next, ?_, ?_, rfl, rfl⟩
      · cases stream <;>
          simp_all [Fvapi.Store.appendBlock, expectedBlockKind, Bind.bind, Pure.pure, Except.bind,
            Except.pure, next, proposed]
        all_goals
          have preflight : ¬ (Fvapi.Store.maxNumber < Fvapi.Store.blockCapacity old.level + 1 ∨
              Fvapi.Store.maxNumber < old.range.count + block.range.count) := by omega
          simp only [ite_eq_right preflight, ite_eq_right (Nat.not_le_of_lt below)]
      · exact headStepFromRoot stream count blocks old proposed block originalValid oldStream
          oldCount oldBlocks sameStream rootStep

#print axioms headStepFromRoot
#print axioms appendBlockExact

end FvapiProof.Store.History
