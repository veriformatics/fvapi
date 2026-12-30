import FvapiProof.Store.AppendFlatten
import FvapiProof.Store.SurfaceStreams

open private Fvapi.Store.appendBlock from Fvapi.Store.History
open private FvapiProof.Store.History.expectedBlockKind from FvapiProof.Store.AppendTop

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats FvapiSpec.StoreModel FvapiProof.Store.Formats

variable {hash : Fvapi.Store.Hash}

/-! History append inputs beside `appendDirectoryFits`: a reviewed relation ⇒ fit + budgets,
native success ⇒ fit + budgets, native failure = `invalid`, reviewed ↔ native relation map. -/

/-- Each range starts right after the running count. -/
def Consecutive : Nat → List Fvapi.Store.Range → Prop
  | _, [] => True
  | count, range :: rest => range.first = count + 1 ∧ Consecutive (count + range.count) rest

theorem consecutiveAppend (count : Nat) (front back : List Fvapi.Store.Range) :
    Consecutive count (front ++ back) ↔ Consecutive count front ∧
      Consecutive (count + (front.map Fvapi.Store.Range.count).sum) back := by
  induction front generalizing count with
  | nil => simp [Consecutive]
  | cons range rest ih =>
    simp only [List.cons_append, Consecutive, ih, List.map_cons, List.sum_cons, Nat.add_assoc,
      and_assoc]

theorem consecutiveOfAdjacent : ∀ (count : Nat) (ranges : List Fvapi.Store.Range),
    Fvapi.Store.AdjacentRanges ranges → (∀ range ∈ ranges, range.Valid) →
    (∀ range ∈ ranges.head?, range.first = count + 1) → Consecutive count ranges
  | _, [], _, _, _ => trivial
  | _, [range], _, _, first => ⟨first range rfl, trivial⟩
  | count, range :: next :: rest, adjacent, valid, first => by
    refine ⟨first range rfl, consecutiveOfAdjacent (count + range.count) (next :: rest)
      adjacent.2 (fun item member => valid item (List.mem_cons_of_mem _ member)) ?_⟩
    intro item member
    have same : next = item := Option.some.inj (Option.mem_def.mp member)
    subst same
    have step : range.last + 1 = next.first := adjacent.1
    have span := (valid range (by simp)).2.2.2.2.2
    have start := first range rfl
    omega

theorem flatMapConsecutive : ∀ (children : List Fvapi.Store.Directory),
    (∀ child ∈ children, ∀ count, child.range.first = count + 1 →
      Consecutive count (child.flatten.map Fvapi.Store.Block.range)) →
    (∀ child ∈ children, ((child.flatten.map Fvapi.Store.Block.range).map
      Fvapi.Store.Range.count).sum = child.range.count) →
    ∀ count, Consecutive count (children.map Fvapi.Store.Directory.range) →
      Consecutive count ((children.flatMap Fvapi.Store.Directory.flatten).map
        Fvapi.Store.Block.range)
  | [], _, _, _, _ => by simp [Consecutive]
  | child :: rest, inner, counts, count, chain => by
    obtain ⟨first, restChain⟩ := chain
    rw [List.flatMap_cons, List.map_append, consecutiveAppend]
    refine ⟨inner child (by simp) count first, ?_⟩
    rw [counts child (by simp)]
    exact flatMapConsecutive rest (fun item member => inner item (List.mem_cons_of_mem _ member))
      (fun item member => counts item (List.mem_cons_of_mem _ member)) _ restChain

private theorem firstOfHead {α : Type} (items : List α) (range : α → Fvapi.Store.Range)
    (summary : Fvapi.Store.Range) (count : Nat)
    (head : (items.map range).head?.map Fvapi.Store.Range.first = some summary.first)
    (first : summary.first = count + 1) :
    ∀ item ∈ (items.map range).head?, item.first = count + 1 := by
  intro item member
  rw [Option.mem_def.mp member] at head
  simp only [Option.map_some, Option.some.injEq] at head
  omega

theorem flattenConsecutive (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    ∀ count, directory.range.first = count + 1 →
      Consecutive count (directory.flatten.map Fvapi.Store.Block.range) := by
  induction valid with
  | @leaf reference stream range blocks referenceValid positive width ranges elements =>
    intro count first
    simp only [Fvapi.Store.Directory.flatten]
    exact consecutiveOfAdjacent count _ ranges.2.2.2.2.2.2 ranges.2.2.1
      (firstOfHead blocks Fvapi.Store.Block.range range count ranges.2.2.2.1 first)
  | @branch reference stream range level blocks children referenceValid levelPositive levelBound
      positive width childValid childShape ranges blockCount packed capacity ih =>
    intro count first
    have chain : Consecutive count (children.map Fvapi.Store.Directory.range) :=
      consecutiveOfAdjacent count _ ranges.2.2.2.2.2.2 ranges.2.2.1
        (firstOfHead children Fvapi.Store.Directory.range range count ranges.2.2.2.1 first)
    simp only [Fvapi.Store.Directory.flatten]
    exact flatMapConsecutive children ih
      (fun child member => flattenCount child (childValid child member)) count chain

theorem fitOfConsecutive (stream : Fvapi.Store.Stream) : ∀ (count : Nat)
    (blocks : List Fvapi.Store.Block), Consecutive count (blocks.map Fvapi.Store.Block.range) →
    (∀ block ∈ blocks, block.stream = stream ∧ block.range.Valid ∧ block.ref.Valid ∧
      block.ref.kind = FvapiProof.Store.History.expectedBlockKind stream) →
    AddedBlocksFit stream count blocks
  | _, [], _, _ => trivial
  | count, block :: rest, chain, facts => by
    obtain ⟨first, restChain⟩ := chain
    obtain ⟨sameStream, rangeValid, refValid, kind⟩ := facts block (by simp)
    exact ⟨sameStream, first, rangeValid, refValid, kind, fitOfConsecutive stream _ rest restChain
      (fun item member => facts item (List.mem_cons_of_mem _ member))⟩

/-- The blocks a head selects, in stream order. -/
def headBlocks (head : Fvapi.Store.Head) : List Fvapi.Store.Block :=
  head.root.toList.flatMap Fvapi.Store.Directory.flatten

theorem headFacts (head : Fvapi.Store.Head) (valid : head.Valid) :
    head.blocks = (headBlocks head).length ∧
    head.count = (((headBlocks head).map Fvapi.Store.Block.range).map
      Fvapi.Store.Range.count).sum ∧
    head.blocks ≤ Fvapi.Store.maxNumber ∧ head.count ≤ Fvapi.Store.maxNumber ∧
    Consecutive 0 ((headBlocks head).map Fvapi.Store.Block.range) ∧
    ∀ block ∈ headBlocks head, block.stream = head.stream ∧ block.range.Valid ∧
      block.ref.Valid ∧
        block.ref.kind = FvapiProof.Store.History.expectedBlockKind head.stream := by
  rcases valid.2 with ⟨rootAt, countAt, blocksAt⟩ |
    ⟨directory, rootAt, rootValid, sameStream, countAt, blocksAt⟩
  · simp [headBlocks, rootAt, countAt, blocksAt, Consecutive]
  · have flat : headBlocks head = directory.flatten := by simp [headBlocks, rootAt]
    rw [flat]
    have rangeValid := directoryRangeValid directory rootValid.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [blocksAt, flattenLength directory rootValid.1]
    · rw [countAt, flattenCount directory rootValid.1]
    · rw [blocksAt]
      exact rootValid.2.2.1
    · rw [countAt]
      exact rangeValid.2.2.2.2.1
    · exact flattenConsecutive directory rootValid.1 0 (by have := rootValid.2.1; omega)
    · intro block member
      obtain ⟨blockStream, rangeOk, refOk, kind⟩ := flattenBlockFacts directory rootValid.1 block
        member
      exact ⟨blockStream.trans sameStream, rangeOk, refOk, by rw [← sameStream]; exact kind⟩

/-- A reviewed-shape append relation already fixes every per-block guard + both budgets. -/
theorem fitOfRelation (old new : Fvapi.Store.Head) (added : List Fvapi.Store.Block)
    (relation : Fvapi.Store.AppendDirectory old new added) :
    AddedBlocksFit old.stream old.count added ∧
      old.blocks + added.length ≤ Fvapi.Store.maxNumber ∧
      old.count + ((added.map Fvapi.Store.Block.range).map Fvapi.Store.Range.count).sum ≤
        Fvapi.Store.maxNumber := by
  obtain ⟨oldValid, newValid, sameStream, flat, addedStream, -⟩ := relation
  obtain ⟨oldBlocks, oldCount, -, -, -, -⟩ := headFacts old oldValid
  obtain ⟨newBlocks, newCount, newBlocksBound, newCountBound, newChain, newFacts⟩ :=
    headFacts new newValid
  have flatEq : headBlocks new = headBlocks old ++ added := flat.symm
  rw [flatEq] at newBlocks newCount newChain newFacts
  rw [List.map_append, consecutiveAppend] at newChain
  refine ⟨fitOfConsecutive old.stream old.count added ?_ ?_, ?_, ?_⟩
  · rw [oldCount]
    simpa using newChain.2
  · intro block member
    obtain ⟨-, rangeOk, refOk, kind⟩ := newFacts block (List.mem_append_right _ member)
    exact ⟨addedStream block member, rangeOk, refOk, by rw [sameStream]; exact kind⟩
  · rw [oldBlocks]
    simp only [List.length_append] at newBlocks
    omega
  · rw [oldCount]
    simp only [List.map_append, List.sum_append] at newCount
    omega

theorem appendBlockRejects (caller : String) (head : Fvapi.Store.Head)
    (block : Fvapi.Store.Block)
    (bad : block.stream ≠ head.stream ∨ block.range.first ≠ head.count + 1 ∨
      ¬ block.range.Valid ∨ ¬ block.ref.Valid ∨
      block.ref.kind ≠ FvapiProof.Store.History.expectedBlockKind head.stream ∨
      Fvapi.Store.maxNumber < head.blocks + 1 ∨
      Fvapi.Store.maxNumber < head.count + block.range.count) :
    Fvapi.Store.appendBlock caller hash head block = .error .invalid := by
  rcases head with ⟨stream, count, blocks, root⟩
  cases stream <;>
    simp_all [Fvapi.Store.appendBlock, FvapiProof.Store.History.expectedBlockKind, Bind.bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Refusal completeness: with no reviewed-shape successor, the first step whose guard fails
throws `invalid` (every earlier step succeeds by `appendBlockExact`); appendNode's own error
paths are never reached. -/
theorem appendDirectoryRefuses (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) :
    ∀ (added : List Fvapi.Store.Block) (head : Fvapi.Store.Head), head.Valid →
      (∀ next, ¬ Fvapi.Store.AppendDirectory head next added) →
      Fvapi.Store.appendDirectory caller hash head added = .error .invalid
  | [], head, valid, absent => absurd (appendHeadRefl head valid) (absent head)
  | block :: rest, head, valid, absent => by
    by_cases bad : block.stream ≠ head.stream ∨ block.range.first ≠ head.count + 1 ∨
        ¬ block.range.Valid ∨ ¬ block.ref.Valid ∨
        block.ref.kind ≠ FvapiProof.Store.History.expectedBlockKind head.stream ∨
        Fvapi.Store.maxNumber < head.blocks + 1 ∨
        Fvapi.Store.maxNumber < head.count + block.range.count
    · rw [Fvapi.Store.appendDirectory, List.foldlM_cons, appendBlockRejects caller head block bad]
      rfl
    · simp only [not_or, ne_eq, Decidable.not_not, Nat.not_lt] at bad
      obtain ⟨sameStream, first, rangeOk, refOk, kind, blocksBound, countBound⟩ := bad
      obtain ⟨next, step, relation, nextCount, nextBlocks⟩ :=
        appendBlockExact shape caller callerValid head block valid sameStream first rangeOk refOk
          (by
            cases streamAt : head.stream <;>
              simpa [FvapiProof.Store.History.expectedBlockKind, streamAt] using kind)
          blocksBound countBound
      have suffixNone : ∀ final, ¬ Fvapi.Store.AppendDirectory next final rest := by
        intro final suffix
        apply absent final
        have positive : 0 < next.count := by
          have countPositive := rangeOk.2.2.2.1
          omega
        exact appendHeadTrans head next final [block] rest relation suffix
          (headRootExistsOfCount next relation.2.1 positive) (by omega)
      have suffix := appendDirectoryRefuses shape caller callerValid rest next relation.2.1
        suffixNone
      rw [Fvapi.Store.appendDirectory, List.foldlM_cons, step]
      exact suffix

/-! Reviewed ↔ native relation map. -/

mutual
theorem flattenTo (directory : Fvapi.Store.Directory) :
    (toDirectory directory).flatten = directory.flatten.map toBlock := by
  cases directory with
  | leaf ref stream range blocks =>
    simp only [toDirectory, FvapiSpec.Store.Directory.flatten, Fvapi.Store.Directory.flatten]
  | branch ref stream range level blocks children =>
    simp only [toDirectory, FvapiSpec.Store.Directory.flatten, Fvapi.Store.Directory.flatten]
    exact flattensTo children

theorem flattensTo (children : List Fvapi.Store.Directory) :
    (children.map toDirectory).flatMap FvapiSpec.Store.Directory.flatten =
      (children.flatMap Fvapi.Store.Directory.flatten).map toBlock := by
  cases children with
  | nil => rfl
  | cons child rest =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, flattenTo child,
      flattensTo rest]
end

def objectTo (object : Nat × Nat × Fvapi.Store.RecordRef .historyNode) :
    Nat × Nat × FvapiSpec.Store.RecordRef .historyNode :=
  (object.1, object.2.1, toHistoryRef object.2.2)

theorem objectToInjective : Function.Injective objectTo := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ same
  simp only [objectTo, Prod.mk.injEq] at same
  obtain ⟨first, second, third⟩ := same
  have reference := congrArg fromHistoryRef third
  simp only [historyRefRoundTrip] at reference
  subst first second reference
  rfl

mutual
theorem objectsTo (directory : Fvapi.Store.Directory) (offset : Nat) :
    FvapiSpec.Store.directoryObjects offset (toDirectory directory) =
      (Fvapi.Store.directoryObjects offset directory).map objectTo := by
  cases directory with
  | leaf ref stream range blocks =>
    simp [toDirectory, FvapiSpec.Store.directoryObjects, Fvapi.Store.directoryObjects, objectTo]
  | branch ref stream range level blocks children =>
    simp only [toDirectory, FvapiSpec.Store.directoryObjects, Fvapi.Store.directoryObjects,
      List.map_cons]
    have fold := objectsFoldTo children offset []
    simp only [List.map_nil] at fold
    rw [fold]
    rfl

theorem objectsFoldTo (children : List Fvapi.Store.Directory) (offset : Nat)
    (acc : List (Nat × Nat × Fvapi.Store.RecordRef .historyNode)) :
    (children.map toDirectory).foldl
        (fun (state : Nat × List (Nat × Nat × FvapiSpec.Store.RecordRef .historyNode)) child =>
          (state.1 + child.blocks, state.2 ++ FvapiSpec.Store.directoryObjects state.1 child))
        (offset, acc.map objectTo) =
      ((children.foldl
          (fun (state : Nat × List (Nat × Nat × Fvapi.Store.RecordRef .historyNode)) child =>
            (state.1 + child.blocks, state.2 ++ Fvapi.Store.directoryObjects state.1 child))
          (offset, acc)).1,
        (children.foldl
          (fun (state : Nat × List (Nat × Nat × Fvapi.Store.RecordRef .historyNode)) child =>
            (state.1 + child.blocks, state.2 ++ Fvapi.Store.directoryObjects state.1 child))
          (offset, acc)).2.map objectTo) := by
  cases children with
  | nil => rfl
  | cons child rest =>
    simp only [List.map_cons, List.foldl_cons, directory_blocks_exact, objectsTo child offset,
      ← List.map_append]
    exact objectsFoldTo rest (offset + child.blocks) (acc ++ Fvapi.Store.directoryObjects offset
      child)
end

theorem spineSharedTo (old new : Fvapi.Store.Directory) :
    FvapiSpec.Store.SpineShared (toDirectory old) (toDirectory new) ↔
      Fvapi.Store.SpineShared old new := by
  unfold FvapiSpec.Store.SpineShared Fvapi.Store.SpineShared
  rw [objectsTo old 0, objectsTo new 0, directory_blocks_exact]
  constructor
  · intro shared object member sealed
    obtain ⟨found, foundMember, same⟩ :=
      List.mem_map.mp (shared (objectTo object) (List.mem_map.mpr ⟨object, member, rfl⟩) sealed)
    rw [objectToInjective same] at foundMember
    exact foundMember
  · intro shared object member sealed
    obtain ⟨found, foundMember, same⟩ := List.mem_map.mp member
    subst same
    exact List.mem_map.mpr ⟨found, shared found foundMember sealed, rfl⟩

theorem rootFlattenTo (root : Option Fvapi.Store.Directory) :
    (root.map toDirectory).toList.flatMap FvapiSpec.Store.Directory.flatten =
      (root.toList.flatMap Fvapi.Store.Directory.flatten).map toBlock := by
  cases root <;> simp [flattenTo]

theorem blocksToInjective : Function.Injective (List.map toBlock) := by
  intro left right same
  have back := congrArg (List.map fromBlock) same
  simpa [List.map_map, Function.comp_def] using back

theorem appendRelationTo (old new : Fvapi.Store.Head) (added : List Fvapi.Store.Block) :
    FvapiSpec.Store.AppendDirectory (toHead old) (toHead new) (added.map toBlock) ↔
      Fvapi.Store.AppendDirectory old new added := by
  unfold FvapiSpec.Store.AppendDirectory Fvapi.Store.AppendDirectory
  refine and_congr (head_valid_exact old) (and_congr (head_valid_exact new)
    (and_congr (stream_eq_exact old.stream new.stream) (and_congr ?_ (and_congr ?_ ?_))))
  · change (old.root.map toDirectory).toList.flatMap FvapiSpec.Store.Directory.flatten ++
        added.map toBlock = (new.root.map toDirectory).toList.flatMap
          FvapiSpec.Store.Directory.flatten ↔ _
    rw [rootFlattenTo, rootFlattenTo, ← List.map_append]
    exact blocksToInjective.eq_iff
  · constructor
    · intro streams block member
      exact (stream_eq_exact _ _).mp (streams (toBlock block)
        (List.mem_map.mpr ⟨block, member, rfl⟩))
    · intro streams block member
      obtain ⟨found, foundMember, same⟩ := List.mem_map.mp member
      subst same
      exact (stream_eq_exact _ _).mpr (streams found foundMember)
  · constructor
    · intro shared before beforeAt after afterAt
      exact (spineSharedTo before after).mp (shared (toDirectory before)
        (by simp [toHead, Option.mem_def.mp beforeAt]) (toDirectory after)
        (by simp [toHead, Option.mem_def.mp afterAt]))
    · intro shared before beforeAt after afterAt
      change (old.root.map toDirectory) = some before at beforeAt
      change (new.root.map toDirectory) = some after at afterAt
      cases oldRoot : old.root with
      | none => rw [oldRoot] at beforeAt; cases beforeAt
      | some oldDirectory =>
        cases newRoot : new.root with
        | none => rw [newRoot] at afterAt; cases afterAt
        | some newDirectory =>
          rw [oldRoot] at beforeAt
          rw [newRoot] at afterAt
          cases beforeAt
          cases afterAt
          exact (spineSharedTo oldDirectory newDirectory).mpr
            (shared oldDirectory (Option.mem_def.mpr oldRoot) newDirectory
              (Option.mem_def.mpr newRoot))

#print axioms fitOfRelation
#print axioms appendDirectoryRefuses
#print axioms appendRelationTo

end FvapiProof.Store.History
