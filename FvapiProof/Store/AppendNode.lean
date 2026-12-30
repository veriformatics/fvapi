import FvapiProof.Store.SurfaceSpine

open private Fvapi.Store.appendNode Fvapi.Store.leaf Fvapi.Store.branch Fvapi.Store.summary
  from Fvapi.Store.History

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats Fvapi.Json

variable {hash : Fvapi.Store.Hash}

def OffsetSpineShared (old next : Fvapi.Store.Directory) : Prop :=
  ∀ offset object, object ∈ Fvapi.Store.directoryObjects offset old →
    object.2.1 < offset + old.blocks → object ∈ Fvapi.Store.directoryObjects offset next

def AppendNodeInvariant (old : Fvapi.Store.Directory) (block : Fvapi.Store.Block)
    (next : Fvapi.Store.Directory) (sibling : Option Fvapi.Store.Directory) : Prop :=
  match sibling with
  | none => next.Valid ∧ next.level = old.level ∧ next.stream = old.stream ∧
      next.flatten = old.flatten ++ [block] ∧ next.blocks = old.blocks + 1 ∧
      next.range.first = old.range.first ∧ next.range.last = block.range.last ∧
      next.range.count = old.range.count + block.range.count ∧
      old.blocks < Fvapi.Store.blockCapacity old.level ∧ OffsetSpineShared old next
  | some sibling => next = old ∧ old.blocks = Fvapi.Store.blockCapacity old.level ∧
      sibling.Valid ∧ sibling.level = old.level ∧ sibling.stream = old.stream ∧
      sibling.flatten = [block] ∧ sibling.blocks = 1 ∧ sibling.range = block.range

theorem offsetSpineRefl (directory : Fvapi.Store.Directory) :
    OffsetSpineShared directory directory := by
  intro _ _ member _
  exact member

theorem offsetSpineTrans (old middle next : Fvapi.Store.Directory)
    (monotone : old.blocks ≤ middle.blocks) (first : OffsetSpineShared old middle)
    (second : OffsetSpineShared middle next) : OffsetSpineShared old next := by
  intro offset object member sealed
  exact second offset object (first offset object member sealed) (by omega)

theorem adjacentAppendLast (ranges : List Fvapi.Store.Range) (next : Fvapi.Store.Range)
    (adjacent : Fvapi.Store.AdjacentRanges ranges)
    (gap : ∀ last ∈ ranges.getLast?, last.last + 1 = next.first) :
    Fvapi.Store.AdjacentRanges (ranges ++ [next]) := by
  induction ranges with
  | nil => exact True.intro
  | cons head rest ih =>
    cases rest with
    | nil => exact ⟨gap head rfl, True.intro⟩
    | cons second tail =>
      exact ⟨adjacent.1, ih adjacent.2 (by
        simpa only [List.getLast?_cons_cons] using gap)⟩

theorem summaryAppendLast (ranges : List Fvapi.Store.Range) (nonempty : ranges ≠ [])
    (next : Fvapi.Store.Range) :
    Fvapi.Store.summary (ranges ++ [next]) =
      ⟨(Fvapi.Store.summary ranges).first, next.last,
        (Fvapi.Store.summary ranges).count + next.count⟩ := by
  cases ranges with
  | nil => exact False.elim (nonempty rfl)
  | cons head rest =>
    have lastAt : (head :: (rest ++ [next])).getLast? = some next :=
      List.getLast?_concat (l := head :: rest)
    simp [Fvapi.Store.summary, List.map_append, List.sum_append, lastAt, Nat.add_assoc]

theorem appendLeafExact (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) (fuel : Nat)
    (reference : Fvapi.Store.RecordRef .historyNode) (stream : Fvapi.Store.Stream)
    (range : Fvapi.Store.Range) (blocks : List Fvapi.Store.Block) (block : Fvapi.Store.Block)
    (valid : (Fvapi.Store.Directory.leaf reference stream range blocks).Valid)
    (streamValid : stream.Valid) (sameStream : block.stream = stream)
    (blockRange : block.range.Valid) (blockRef : block.ref.Valid)
    (kind : match stream with
      | .checkpoint _ => block.ref.kind = .indexChunk | _ => block.ref.kind = .segment)
    (first : block.range.first = range.last + 1)
    (countBound : range.count + block.range.count ≤ Fvapi.Store.maxNumber) :
    ∃ next sibling, Fvapi.Store.appendNode caller hash (fuel + 1)
      (.leaf reference stream range blocks) block = .ok (next, sibling) ∧
      AppendNodeInvariant (.leaf reference stream range blocks) block next sibling := by
  cases valid with
  | leaf referenceValid positive cap ranges elements =>
    by_cases room : blocks.length < 128
    · let next := Fvapi.Store.leaf caller hash stream (blocks ++ [block])
      have addedAdjacent : Fvapi.Store.AdjacentRanges
          ((blocks.map Fvapi.Store.Block.range) ++ [block.range]) := by
        apply adjacentAppendLast _ _ ranges.2.2.2.2.2.2
        intro last member
        have lastAt := ranges.2.2.2.2.1
        rw [member] at lastAt
        have sameLast : last.last = range.last := Option.some.inj lastAt
        omega
      have addedValid : ∀ selected ∈ blocks ++ [block], selected.range.Valid := by
        intro selected member
        rcases List.mem_append.mp member with before | added
        · exact ranges.2.2.1 _ (List.mem_map.mpr ⟨selected, before, rfl⟩)
        · cases List.mem_singleton.mp added
          exact blockRange
      have addedCount : (((blocks ++ [block]).map Fvapi.Store.Block.range).map
          Fvapi.Store.Range.count).sum ≤ Fvapi.Store.maxNumber := by
        simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, Nat.add_zero, ranges.2.2.2.2.2.1] using countBound
      have addedRanges := summaryRangesExact ((blocks ++ [block]).map Fvapi.Store.Block.range)
        (by simp) (by
          intro selected member
          obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
          exact addedValid source sourceMember)
        (by simpa only [List.map_append, List.map_cons, List.map_nil] using addedAdjacent)
        addedCount
      have addedElements : ∀ selected ∈ blocks ++ [block], selected.stream = stream ∧
          selected.ref.Valid ∧ (match stream with
          | .checkpoint _ => selected.ref.kind = .indexChunk
          | _ => selected.ref.kind = .segment) := by
        intro selected member
        rcases List.mem_append.mp member with before | added
        · cases stream <;> exact elements selected before
        · cases List.mem_singleton.mp added
          cases stream <;> exact ⟨sameStream, blockRef, kind⟩
      have nextValid : next.Valid := by
        apply leafValid shape caller callerValid stream streamValid _ (blocks ++ [block]) (by simp)
          (by simp only [List.length_append, List.length_singleton]; omega) addedRanges
        intro selected member
        cases stream <;> exact addedElements selected member
      have nextRange : next.range =
          ⟨range.first, block.range.last, range.count + block.range.count⟩ := by
        simp only [next, Fvapi.Store.leaf, Fvapi.Store.Directory.range,
          List.map_append, List.map_cons, List.map_nil]
        rw [summaryAppendLast _ ranges.1 block.range, summaryExact range _ ranges]
      refine ⟨next, none, ?_, ?_⟩
      · simp only [Fvapi.Store.appendNode, ite_eq_left room]
        rfl
      · refine ⟨nextValid, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [next, Fvapi.Store.leaf, Fvapi.Store.Directory.flatten]
        · simp only [next, Fvapi.Store.leaf, Fvapi.Store.Directory.blocks, List.length_append,
            List.length_singleton]
        · rw [nextRange]
          rfl
        · rw [nextRange]
        · rw [nextRange]
          rfl
        · simpa only [Fvapi.Store.Directory.blocks, Fvapi.Store.Directory.level,
            Fvapi.Store.blockCapacity, Nat.zero_add, Nat.pow_one] using room
        · intro offset object member sealed
          simp only [Fvapi.Store.directoryObjects] at member
          have same := List.mem_singleton.mp member
          cases same
          simp only [Fvapi.Store.Directory.blocks] at sealed
          omega
    · have full : blocks.length = 128 := by omega
      let sibling := Fvapi.Store.leaf caller hash stream [block]
      have oneRange : Fvapi.Store.RangesExact block.range [block.range] := by
        simpa [Fvapi.Store.RangesExact, Fvapi.Store.AdjacentRanges] using blockRange
      have siblingValid : sibling.Valid := leafValid shape caller callerValid stream streamValid
        block.range [block] (by simp) (by simp) oneRange (by
          intro selected member
          cases List.mem_singleton.mp member
          cases stream <;> exact ⟨sameStream, blockRef, kind⟩)
      refine ⟨.leaf reference stream range blocks, some sibling, ?_, ?_⟩
      · simp only [Fvapi.Store.appendNode, ite_eq_right room]
        rfl
      · refine ⟨rfl, ?_, siblingValid, rfl, rfl, ?_, rfl, ?_⟩
        · simpa only [Fvapi.Store.Directory.blocks, Fvapi.Store.Directory.level,
            Fvapi.Store.blockCapacity, Nat.zero_add, Nat.pow_one] using full
        · simp only [sibling, Fvapi.Store.leaf, Fvapi.Store.Directory.flatten]
        · simp only [sibling, Fvapi.Store.leaf, Fvapi.Store.Directory.range, List.map_cons,
            List.map_nil, summaryExact block.range _ oneRange]

theorem adjacentAppendLastIff (ranges : List Fvapi.Store.Range) (next : Fvapi.Store.Range) :
    Fvapi.Store.AdjacentRanges (ranges ++ [next]) ↔ Fvapi.Store.AdjacentRanges ranges ∧
      ∀ last ∈ ranges.getLast?, last.last + 1 = next.first := by
  induction ranges with
  | nil => simp [Fvapi.Store.AdjacentRanges]
  | cons head rest ih =>
    cases rest with
    | nil => simp [Fvapi.Store.AdjacentRanges]
    | cons second tail =>
      simp only [List.cons_append] at ih
      simp only [List.cons_append, Fvapi.Store.AdjacentRanges, List.getLast?_cons_cons, and_assoc]
      rw [ih]

theorem adjacentReplaceLast (ranges : List Fvapi.Store.Range)
    (before after : Fvapi.Store.Range) (first : after.first = before.first)
    (adjacent : Fvapi.Store.AdjacentRanges (ranges ++ [before])) :
    Fvapi.Store.AdjacentRanges (ranges ++ [after]) := by
  rw [adjacentAppendLastIff] at adjacent ⊢
  refine ⟨adjacent.1, ?_⟩
  intro last member
  rw [first]
  exact adjacent.2 last member

theorem summaryFirstReplaceLast (ranges : List Fvapi.Store.Range)
    (before after : Fvapi.Store.Range) (first : after.first = before.first) :
    (Fvapi.Store.summary (ranges ++ [after])).first =
      (Fvapi.Store.summary (ranges ++ [before])).first := by
  cases ranges <;> simp [Fvapi.Store.summary, first]

theorem summaryLastAppend (ranges : List Fvapi.Store.Range) (last : Fvapi.Store.Range) :
    (Fvapi.Store.summary (ranges ++ [last])).last = last.last := by
  simp only [Fvapi.Store.summary, List.getLast?_concat, Option.map_some, Option.getD_some]

theorem summaryCountAppend (ranges : List Fvapi.Store.Range) (last : Fvapi.Store.Range) :
    (Fvapi.Store.summary (ranges ++ [last])).count =
      (Fvapi.Store.summary ranges).count + last.count := by
  simp [Fvapi.Store.summary, List.map_append, List.sum_append]

#print axioms adjacentReplaceLast
#print axioms appendLeafExact
#print axioms offsetSpineTrans
#print axioms adjacentAppendLast
#print axioms summaryAppendLast

end FvapiProof.Store.History
