import FvapiProof.Store.AppendNode

open private Fvapi.Store.branch Fvapi.Store.rangeEdge from Fvapi.Store.History

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

theorem directoryReferenceValid (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    directory.ref.erase.Valid := by
  cases valid with
  | leaf referenceValid _ _ _ _ => exact referenceValid
  | branch referenceValid _ _ _ _ _ _ _ _ _ _ => exact referenceValid

theorem directoryBlocksPositive (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    0 < directory.blocks := by
  induction valid with
  | leaf referenceValid positive cap ranges elements => exact positive
  | @branch reference stream summary level blocks children referenceValid positive levelCap
      nonempty width childValid childShape ranges blockCount packed capacity ih =>
    cases childrenAt : children with
    | nil => simp only [childrenAt, List.length_nil] at nonempty; omega
    | cons head tail =>
      have headPositive := ih head (by simp [childrenAt])
      change 0 < blocks
      rw [blockCount, childrenAt]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem directorySumBound (children : List Fvapi.Store.Directory) (child : Fvapi.Store.Directory)
    (member : child ∈ children)
    (bounded : (children.map Fvapi.Store.Directory.blocks).sum ≤ Fvapi.Store.maxNumber) :
    child.blocks ≤ Fvapi.Store.maxNumber := by
  obtain ⟨before, after, same⟩ := List.mem_iff_append.mp member
  rw [same] at bounded
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at bounded
  omega

theorem branchValid (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (stream : Fvapi.Store.Stream) (streamValid : stream.Valid) (parent : Fvapi.Store.Range)
    (level : Nat) (children : List Fvapi.Store.Directory) (levelPositive : 0 < level)
    (levelBound : level ≤ 7) (positive : 0 < children.length) (cap : children.length ≤ 128)
    (childValid : ∀ child ∈ children, child.Valid)
    (childShape : ∀ child ∈ children, child.stream = stream ∧ child.level + 1 = level)
    (ranges : Fvapi.Store.RangesExact parent (children.map Fvapi.Store.Directory.range))
    (packed : Fvapi.Store.PackedChildren children)
    (capacity : (children.map Fvapi.Store.Directory.blocks).sum ≤ Fvapi.Store.blockCapacity level)
    (bounded : (children.map Fvapi.Store.Directory.blocks).sum ≤ Fvapi.Store.maxNumber) :
    (Fvapi.Store.branch caller hash stream level children).Valid := by
  have nonempty : children ≠ [] := List.ne_nil_of_length_pos positive
  obtain ⟨first, rest, same⟩ := List.exists_cons_of_ne_nil nonempty
  have firstPositive := directoryBlocksPositive first (childValid first (by simp [same]))
  have blocksPositive : 0 < (children.map Fvapi.Store.Directory.blocks).sum := by
    rw [same]
    simp only [List.map_cons, List.sum_cons]
    omega
  rw [Fvapi.Store.branch, summaryExact parent _ ranges]
  apply Fvapi.Store.Directory.Valid.branch
  · apply nodeReferenceValid shape caller stream parent level _
      (children.map fun child => Fvapi.Store.rangeEdge child.range child.blocks child.ref.erase)
      callerValid streamValid ranges.2.1 levelBound blocksPositive bounded
    · simpa only [List.length_map] using positive
    · simpa only [List.length_map] using cap
    · intro value member
      obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp member
      exact edgeSchemaDenotes child.range child.blocks child.ref.erase
        (ranges.2.2.1 _ (List.mem_map.mpr ⟨child, childMember, rfl⟩))
        (directoryBlocksPositive child (childValid child childMember))
        (directorySumBound children child childMember bounded)
        (directoryReferenceValid child (childValid child childMember)) (by
          change Fvapi.Store.Kind.historyNode ∈ [.segment, .historyNode, .indexChunk]
          simp)
  · exact levelPositive
  · exact levelBound
  · exact positive
  · exact cap
  · exact childValid
  · exact childShape
  · exact ranges
  · rfl
  · exact packed
  · exact capacity

theorem directoryRangeValid (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    directory.range.Valid := by
  cases valid with
  | leaf _ _ _ ranges _ => exact ranges.2.1
  | branch _ _ _ _ _ _ _ ranges _ _ _ => exact ranges.2.1

theorem directoryCapacity (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    directory.blocks ≤ Fvapi.Store.blockCapacity directory.level := by
  cases valid with
  | leaf _ _ cap _ _ =>
    simpa only [Fvapi.Store.Directory.blocks, Fvapi.Store.Directory.level,
      Fvapi.Store.blockCapacity, Nat.zero_add, Nat.pow_one] using cap
  | branch _ _ _ _ _ _ _ _ _ _ capacity => exact capacity

theorem directoryLevelBound (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    directory.level ≤ 7 := by
  cases valid with
  | leaf => exact Nat.zero_le _
  | branch _ _ bound _ _ _ _ _ _ _ _ => exact bound

theorem sumBlocksFull (children : List Fvapi.Store.Directory) (level : Nat)
    (heights : ∀ child ∈ children, child.level + 1 = level)
    (full : ∀ child ∈ children, child.blocks = Fvapi.Store.blockCapacity child.level) :
    (children.map Fvapi.Store.Directory.blocks).sum = children.length * 128 ^ level := by
  induction children with
  | nil => simp
  | cons head tail ih =>
    have height := heights head (by simp)
    have count : head.blocks = 128 ^ level := by
      rw [full head (by simp)]
      simp only [Fvapi.Store.blockCapacity, height]
    have rest := ih (fun child member => heights child (List.mem_cons_of_mem head member))
      (fun child member => full child (List.mem_cons_of_mem head member))
    simp only [List.map_cons, List.sum_cons, List.length_cons, count, rest,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem offsetSpineReplaceLast (beforeRef afterRef : Fvapi.Store.RecordRef .historyNode)
    (stream : Fvapi.Store.Stream) (beforeRange afterRange : Fvapi.Store.Range)
    (level beforeBlocks afterBlocks : Nat) (prior : List Fvapi.Store.Directory)
    (beforeLast afterLast : Fvapi.Store.Directory)
    (count : beforeBlocks = (prior.map Fvapi.Store.Directory.blocks).sum + beforeLast.blocks)
    (shared : OffsetSpineShared beforeLast afterLast) :
    OffsetSpineShared
      (.branch beforeRef stream beforeRange level beforeBlocks (prior ++ [beforeLast]))
      (.branch afterRef stream afterRange level afterBlocks (prior ++ [afterLast])) := by
  intro offset object member sealed
  rw [branchObjectsLast] at member ⊢
  simp only [List.mem_cons, List.mem_append] at member ⊢
  rcases member with same | before | last
  · cases same
    change offset + beforeBlocks < offset + beforeBlocks at sealed
    omega
  · exact Or.inr (Or.inl before)
  · apply Or.inr ∘ Or.inr
    apply shared _ object last
    change object.2.1 < offset + beforeBlocks at sealed
    rw [count] at sealed
    omega

theorem offsetSpineAppendLast (beforeRef afterRef : Fvapi.Store.RecordRef .historyNode)
    (stream : Fvapi.Store.Stream) (beforeRange afterRange : Fvapi.Store.Range)
    (level beforeBlocks afterBlocks : Nat) (children : List Fvapi.Store.Directory)
    (last : Fvapi.Store.Directory) :
    OffsetSpineShared (.branch beforeRef stream beforeRange level beforeBlocks children)
      (.branch afterRef stream afterRange level afterBlocks (children ++ [last])) := by
  intro offset object member sealed
  simp only [Fvapi.Store.directoryObjects, List.mem_cons] at member
  rw [branchObjectsLast]
  simp only [List.mem_cons, List.mem_append]
  rcases member with same | retained
  · cases same
    change offset + beforeBlocks < offset + beforeBlocks at sealed
    omega
  · exact Or.inr (Or.inl retained)

theorem offsetSpineGrowRoot (reference : Fvapi.Store.RecordRef .historyNode)
    (stream : Fvapi.Store.Stream) (range : Fvapi.Store.Range) (level blocks : Nat)
    (old sibling : Fvapi.Store.Directory) :
    OffsetSpineShared old (.branch reference stream range level blocks [old, sibling]) := by
  intro offset object member _
  simp only [Fvapi.Store.directoryObjects, List.foldl_cons, List.foldl_nil, List.nil_append,
    List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl member)

theorem branchRoomOfTail (prior : List Fvapi.Store.Directory) (last : Fvapi.Store.Directory)
    (level : Nat) (heights : ∀ child ∈ prior, child.level + 1 = level)
    (full : ∀ child ∈ prior, child.blocks = Fvapi.Store.blockCapacity child.level)
    (lastHeight : last.level + 1 = level)
    (lastRoom : last.blocks < Fvapi.Store.blockCapacity last.level)
    (width : prior.length + 1 ≤ 128) :
    ((prior ++ [last]).map Fvapi.Store.Directory.blocks).sum <
      Fvapi.Store.blockCapacity level := by
  have priorCount := sumBlocksFull prior level heights full
  have tailRoom : last.blocks < 128 ^ level := by
    simpa only [Fvapi.Store.blockCapacity, lastHeight] using lastRoom
  calc
    _ < (prior.length + 1) * 128 ^ level := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, priorCount, Nat.add_mul, Nat.one_mul]
      omega
    _ ≤ 128 * 128 ^ level := Nat.mul_le_mul_right _ width
    _ = Fvapi.Store.blockCapacity level := by
      simp only [Fvapi.Store.blockCapacity, Nat.pow_succ, Nat.mul_comm]

theorem branchFullOfChildren (children : List Fvapi.Store.Directory) (level : Nat)
    (heights : ∀ child ∈ children, child.level + 1 = level)
    (full : ∀ child ∈ children, child.blocks = Fvapi.Store.blockCapacity child.level)
    (width : children.length = 128) :
    (children.map Fvapi.Store.Directory.blocks).sum = Fvapi.Store.blockCapacity level := by
  rw [sumBlocksFull children level heights full, width]
  simp only [Fvapi.Store.blockCapacity, Nat.pow_succ, Nat.mul_comm]

theorem splitBelowTop (directory : Fvapi.Store.Directory) (valid : directory.Valid)
    (bounded : directory.blocks + 1 ≤ Fvapi.Store.maxNumber)
    (full : directory.blocks = Fvapi.Store.blockCapacity directory.level) :
    directory.level < 7 := by
  have levelBound := directoryLevelBound directory valid
  by_cases below : directory.level < 7
  · exact below
  · have height : directory.level = 7 := by omega
    have impossible : Fvapi.Store.maxNumber < Fvapi.Store.blockCapacity 7 := by decide
    rw [full, height] at bounded
    omega

#print axioms branchRoomOfTail
#print axioms branchFullOfChildren
#print axioms splitBelowTop
#print axioms offsetSpineReplaceLast
#print axioms offsetSpineAppendLast
#print axioms offsetSpineGrowRoot
#print axioms sumBlocksFull
#print axioms directoryCapacity
#print axioms directoryReferenceValid
#print axioms directoryBlocksPositive
#print axioms branchValid

end FvapiProof.Store.History
