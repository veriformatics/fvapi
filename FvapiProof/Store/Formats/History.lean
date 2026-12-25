import FvapiProof.Store.Formats.Meaning

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

theorem leaf_kind_exact (stream : Fvapi.Store.Stream) (kind : Fvapi.Store.Kind) :
    (match stream with
     | .checkpoint _ => decide (kind = .indexChunk)
     | _ => decide (kind = .segment)) = true ↔
      (match stream with | .checkpoint _ => kind = .indexChunk | _ => kind = .segment) := by
  cases stream <;> simp

mutual
theorem directory_valid_iff (directory : Fvapi.Store.Directory) :
    Fvapi.Store.directoryValid directory = true ↔ directory.Valid := by
  cases directory with
  | leaf ref stream range blocks =>
    simp only [Fvapi.Store.directoryValid, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, and_assoc]
    constructor
    · rintro ⟨reference, positive, cap, ranges, elements⟩
      apply Fvapi.Store.Directory.Valid.leaf reference positive cap ranges
      intro block found
      obtain ⟨same, valid, kind⟩ := elements block found
      exact ⟨same, valid, (leaf_kind_exact stream block.ref.kind).mp kind⟩
    · intro valid
      cases valid with
      | leaf reference positive cap ranges elements =>
        refine ⟨reference, positive, cap, ranges, ?_⟩
        intro block found
        obtain ⟨same, valid, kind⟩ := elements block found
        exact ⟨same, valid, (leaf_kind_exact stream block.ref.kind).mpr kind⟩
  | branch ref stream range level blocks children =>
    simp only [Fvapi.Store.directoryValid, bool_guard_exact, directories_valid_iff,
      List.all_eq_true, decide_eq_true_eq, and_assoc]
    constructor
    · rintro ⟨reference, positive, levelCap, nonempty, width, childValid, childShape,
        ranges, count, packed, capacity⟩
      exact Fvapi.Store.Directory.Valid.branch reference positive levelCap nonempty width
        childValid childShape ranges count packed capacity
    · intro valid
      cases valid with
      | branch reference positive levelCap nonempty width childValid childShape
          ranges count packed capacity =>
        exact ⟨reference, positive, levelCap, nonempty, width, childValid, childShape,
          ranges, count, packed, capacity⟩

theorem directories_valid_iff (directories : List Fvapi.Store.Directory) :
    Fvapi.Store.directoriesValid directories = true ↔
      ∀ directory ∈ directories, directory.Valid := by
  cases directories with
  | nil => simp [Fvapi.Store.directoriesValid]
  | cons head rest =>
    simp [Fvapi.Store.directoriesValid, directory_valid_iff head, directories_valid_iff rest]
end

theorem root_directory_valid_iff (directory : Fvapi.Store.Directory) :
    Fvapi.Store.rootDirectoryValid directory = true ↔ directory.RootValid := by
  unfold Fvapi.Store.rootDirectoryValid
  by_cases checked : Fvapi.Store.directoryValid directory = true
  · have valid := (directory_valid_iff directory).mp checked
    rw [ite_eq_left checked]
    cases directory <;> simp only [Bool.and_eq_true, decide_eq_true_eq]
    all_goals simp [Fvapi.Store.Directory.RootValid, valid, and_assoc]
  · have invalid : ¬ directory.Valid := fun valid => checked ((directory_valid_iff _).mpr valid)
    rw [ite_eq_right checked]
    simp [Fvapi.Store.Directory.RootValid, invalid]

@[simp] theorem range_valid_exact (value : Fvapi.Store.Range) :
    (toRange value).Valid ↔ value.Valid := Iff.rfl

@[simp] theorem stream_eq_exact (left right : Fvapi.Store.Stream) :
    toStream left = toStream right ↔ left = right := by
  constructor
  · intro same
    simpa only [streamRoundTrip] using congrArg fromStream same
  · intro same
    cases same
    rfl

@[simp] theorem history_ref_valid_exact (value : Fvapi.Store.RecordRef .historyNode) :
    (toHistoryRef value).erase.Valid ↔ value.erase.Valid := Iff.rfl

@[simp] theorem any_ref_valid_exact (value : Fvapi.Store.AnyRecordRef) :
    (toAnyRecordRef value).Valid ↔ value.Valid := Iff.rfl

@[simp] theorem directory_ref_exact (value : Fvapi.Store.Directory) :
    (toDirectory value).ref = toHistoryRef value.ref := by
  cases value <;> simp [toDirectory, Directory.ref, Fvapi.Store.Directory.ref]

@[simp] theorem directory_stream_exact (value : Fvapi.Store.Directory) :
    (toDirectory value).stream = toStream value.stream := by
  cases value <;> simp [toDirectory, Directory.stream, Fvapi.Store.Directory.stream]

@[simp] theorem directory_range_exact (value : Fvapi.Store.Directory) :
    (toDirectory value).range = toRange value.range := by
  cases value <;> simp [toDirectory, Directory.range, Fvapi.Store.Directory.range]

@[simp] theorem directory_level_exact (value : Fvapi.Store.Directory) :
    (toDirectory value).level = value.level := by
  cases value <;> simp [toDirectory, Directory.level, Fvapi.Store.Directory.level]

@[simp] theorem directory_blocks_exact (value : Fvapi.Store.Directory) :
    (toDirectory value).blocks = value.blocks := by
  cases value <;> simp [toDirectory, Directory.blocks, Fvapi.Store.Directory.blocks]

theorem adjacent_ranges_exact : ∀ values : List Fvapi.Store.Range,
    AdjacentRanges (values.map toRange) ↔ Fvapi.Store.AdjacentRanges values
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: rest => by
    simp only [List.map_cons, AdjacentRanges, Fvapi.Store.AdjacentRanges, toRange]
    exact and_congr Iff.rfl (adjacent_ranges_exact (b :: rest))

@[simp] theorem range_first_exact (value : Fvapi.Store.Range) :
    (toRange value).first = value.first := rfl

@[simp] theorem range_last_exact (value : Fvapi.Store.Range) :
    (toRange value).last = value.last := rfl

@[simp] theorem range_count_exact (value : Fvapi.Store.Range) :
    (toRange value).count = value.count := rfl

theorem ranges_exact (parent : Fvapi.Store.Range) (children : List Fvapi.Store.Range) :
    RangesExact (toRange parent) (children.map toRange) ↔
      Fvapi.Store.RangesExact parent children := by
  simp only [RangesExact, Fvapi.Store.RangesExact, range_valid_exact, forall_mem_map_exact,
    adjacent_ranges_exact, List.map_map, List.head?_map, List.getLast?_map,
    Option.map_map, Function.comp_def, range_first_exact, range_last_exact, range_count_exact]
  simp

theorem packed_children_exact (children : List Fvapi.Store.Directory) :
    PackedChildren (children.map toDirectory) ↔ Fvapi.Store.PackedChildren children := by
  simp only [PackedChildren, Fvapi.Store.PackedChildren, ← List.map_dropLast,
    forall_mem_map_exact, directory_blocks_exact, directory_level_exact]
  rfl

theorem spec_leaf_shape (ref : RecordRef .historyNode) (stream : Stream) (range : Range)
    (blocks : List Block) : Directory.Valid (.leaf ref stream range blocks) ↔
      ref.erase.Valid ∧ 0 < blocks.length ∧ blocks.length ≤ 1024 ∧
      RangesExact range (blocks.map Block.range) ∧
      (∀ block ∈ blocks, block.stream = stream ∧ block.ref.Valid ∧
        (match stream with
         | .checkpoint _ => block.ref.kind = .indexChunk
         | _ => block.ref.kind = .segment)) := by
  constructor
  · intro valid
    cases valid with | leaf a b c d e => exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩
    exact Directory.Valid.leaf a b c d e

theorem impl_leaf_shape (ref : Fvapi.Store.RecordRef .historyNode) (stream : Fvapi.Store.Stream)
    (range : Fvapi.Store.Range) (blocks : List Fvapi.Store.Block) :
    Fvapi.Store.Directory.Valid (.leaf ref stream range blocks) ↔
      ref.erase.Valid ∧ 0 < blocks.length ∧ blocks.length ≤ 1024 ∧
      Fvapi.Store.RangesExact range (blocks.map Fvapi.Store.Block.range) ∧
      (∀ block ∈ blocks, block.stream = stream ∧ block.ref.Valid ∧
        (match stream with
         | .checkpoint _ => block.ref.kind = .indexChunk
         | _ => block.ref.kind = .segment)) := by
  constructor
  · intro valid
    cases valid with | leaf a b c d e => exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩
    exact Fvapi.Store.Directory.Valid.leaf a b c d e

theorem spec_branch_shape (ref : RecordRef .historyNode) (stream : Stream) (range : Range)
    (level blocks : Nat) (children : List Directory) :
    Directory.Valid (.branch ref stream range level blocks children) ↔
      ref.erase.Valid ∧ 0 < level ∧ level ≤ 5 ∧ 0 < children.length ∧ children.length ≤ 1024 ∧
      (∀ child ∈ children, child.Valid) ∧
      (∀ child ∈ children, child.stream = stream ∧ child.level + 1 = level) ∧
      RangesExact range (children.map Directory.range) ∧
      blocks = (children.map Directory.blocks).sum ∧ PackedChildren children ∧
      blocks ≤ blockCapacity level := by
  constructor
  · intro valid
    cases valid with | branch a b c d e f g h i j k => exact ⟨a, b, c, d, e, f, g, h, i, j, k⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i, j, k⟩
    exact Directory.Valid.branch a b c d e f g h i j k

theorem impl_branch_shape (ref : Fvapi.Store.RecordRef .historyNode)
    (stream : Fvapi.Store.Stream) (range : Fvapi.Store.Range) (level blocks : Nat)
    (children : List Fvapi.Store.Directory) :
    Fvapi.Store.Directory.Valid (.branch ref stream range level blocks children) ↔
      ref.erase.Valid ∧ 0 < level ∧ level ≤ 5 ∧ 0 < children.length ∧ children.length ≤ 1024 ∧
      (∀ child ∈ children, child.Valid) ∧
      (∀ child ∈ children, child.stream = stream ∧ child.level + 1 = level) ∧
      Fvapi.Store.RangesExact range (children.map Fvapi.Store.Directory.range) ∧
      blocks = (children.map Fvapi.Store.Directory.blocks).sum ∧
      Fvapi.Store.PackedChildren children ∧ blocks ≤ Fvapi.Store.blockCapacity level := by
  constructor
  · intro valid
    cases valid with | branch a b c d e f g h i j k => exact ⟨a, b, c, d, e, f, g, h, i, j, k⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i, j, k⟩
    exact Fvapi.Store.Directory.Valid.branch a b c d e f g h i j k

theorem block_ranges_exact (blocks : List Fvapi.Store.Block) :
    (blocks.map toBlock).map Block.range = (blocks.map Fvapi.Store.Block.range).map toRange := by
  simp only [List.map_map, Function.comp_def, toBlock]

theorem directory_ranges_exact (children : List Fvapi.Store.Directory) :
    (children.map toDirectory).map Directory.range =
      (children.map Fvapi.Store.Directory.range).map toRange := by
  simp only [List.map_map, Function.comp_def, directory_range_exact]

theorem directory_blocks_list_exact (children : List Fvapi.Store.Directory) :
    (children.map toDirectory).map Directory.blocks =
      children.map Fvapi.Store.Directory.blocks := by
  simp only [List.map_map, Function.comp_def, directory_blocks_exact]

theorem leaf_block_shape_exact (stream : Fvapi.Store.Stream) (block : Fvapi.Store.Block) :
    ((toBlock block).stream = toStream stream ∧ (toBlock block).ref.Valid ∧
      (match toStream stream with
       | .checkpoint _ => (toBlock block).ref.kind = .indexChunk
       | _ => (toBlock block).ref.kind = .segment)) ↔
    (block.stream = stream ∧ block.ref.Valid ∧
      (match stream with
       | .checkpoint _ => block.ref.kind = .indexChunk
       | _ => block.ref.kind = .segment)) := by
  constructor
  · rintro ⟨same, valid, kind⟩
    refine ⟨(stream_eq_exact block.stream stream).mp same,
      (any_ref_valid_exact _).mp valid, ?_⟩
    cases stream <;>
      simpa only [toStream, toBlock, toAnyRecordRef, model_kind, kind_expected, Convert.kindBack]
        using kind
  · rintro ⟨same, valid, kind⟩
    refine ⟨(stream_eq_exact block.stream stream).mpr same,
      (any_ref_valid_exact _).mpr valid, ?_⟩
    cases stream <;>
      simpa only [toStream, toBlock, toAnyRecordRef, model_kind, kind_expected, Convert.kindBack]
        using kind

mutual
theorem directory_model_valid (directory : Fvapi.Store.Directory) :
    (toDirectory directory).Valid ↔ directory.Valid := by
  cases directory with
  | leaf ref stream range blocks =>
    rw [toDirectory, spec_leaf_shape, impl_leaf_shape]
    simp only [history_ref_valid_exact, List.length_map, block_ranges_exact, ranges_exact,
      forall_mem_map_exact, leaf_block_shape_exact]
  | branch ref stream range level blocks children =>
    rw [toDirectory, spec_branch_shape, impl_branch_shape]
    simp only [history_ref_valid_exact, List.length_map, directories_model_valid,
      forall_mem_map_exact, directory_stream_exact, stream_eq_exact, directory_level_exact,
      directory_ranges_exact, ranges_exact, directory_blocks_list_exact, packed_children_exact]
    rfl

theorem directories_model_valid (children : List Fvapi.Store.Directory) :
    (∀ child ∈ children, (toDirectory child).Valid) ↔ ∀ child ∈ children, child.Valid := by
  cases children with
  | nil => simp
  | cons head rest =>
    simp only [List.forall_mem_cons, directory_model_valid head, directories_model_valid rest]
end

theorem directory_model_root_valid (directory : Fvapi.Store.Directory) :
    (toDirectory directory).RootValid ↔ directory.RootValid := by
  simp only [Directory.RootValid, Fvapi.Store.Directory.RootValid, directory_model_valid,
    directory_range_exact, directory_level_exact, directory_blocks_exact, range_first_exact]
  cases directory <;> simp [toDirectory, maxNumber, Fvapi.Store.maxNumber]

@[simp] theorem index_name_exact (kind : Fvapi.Store.IndexKind) :
    indexName (toIndexKind kind) = Fvapi.Store.indexName kind := by cases kind <;> rfl

@[simp] theorem stream_value_exact (stream : Fvapi.Store.Stream) :
    streamValue (toStream stream) = Fvapi.Store.streamValue stream := by
  cases stream <;> simp only [streamValue, Fvapi.Store.streamValue, toStream,
    entry_value_exact, index_name_exact]
  all_goals rfl

@[simp] theorem edge_value_exact (range : Fvapi.Store.Range) (blocks : Nat)
    (ref : Fvapi.Store.AnyRecordRef) :
    edgeValue (toRange range) blocks (toAnyRecordRef ref) =
      Fvapi.Store.edgeValue range blocks ref := by
  simp only [edgeValue, Fvapi.Store.edgeValue, range_first_exact, range_last_exact,
    range_count_exact, model_record, ref_value_exact]
  rfl

theorem directory_children_value_exact (directory : Fvapi.Store.Directory) :
    (toDirectory directory).childrenValue = directory.childrenValue := by
  cases directory with
  | leaf ref stream range blocks =>
    simp only [toDirectory, Directory.childrenValue, Fvapi.Store.Directory.childrenValue,
      List.map_map, Function.comp_def, toBlock, edge_value_exact]
  | branch ref stream range level blocks children =>
    simp only [toDirectory, Directory.childrenValue, Fvapi.Store.Directory.childrenValue,
      List.map_map, Function.comp_def, directory_range_exact, directory_ref_exact,
      directory_blocks_exact]
    apply List.map_congr_left
    intro child _
    have reference : (toHistoryRef child.ref).erase = toAnyRecordRef child.ref.erase := rfl
    rw [reference, edge_value_exact]

theorem node_matches_exact (directory : Fvapi.Store.Directory) (payload : Value) :
    Fvapi.Store.nodeMatches directory payload = true ↔
      NodeMatches (toDirectory directory) payload := by
  simp only [Fvapi.Store.nodeMatches, NodeMatches, decide_eq_true_eq, field_equal, number_equal,
    array_equal, directory_stream_exact, stream_value_exact, directory_level_exact,
    directory_range_exact, range_first_exact, range_last_exact, range_count_exact,
    directory_blocks_exact, directory_children_value_exact]

theorem block_stored_iff (world : Fvapi.Store.World) (stream : Fvapi.Store.Stream)
    (block : Fvapi.Store.Block) : Fvapi.Store.blockStored world stream block = true ↔
      ∃ payload, world.records block.ref = some payload ∧
        Fvapi.Store.PayloadAdmissible block.ref.kind payload ∧
        (Fvapi.Store.arrayAt payload "items").length = block.range.count ∧
        (match stream with
         | .checkpoint index => Fvapi.Store.textAt payload "index" = Fvapi.Store.indexName index
         | _ => Fvapi.Store.field payload "stream" = Fvapi.Store.streamValue stream ∧
             Fvapi.Store.numberAt payload "first" = block.range.first ∧
             Fvapi.Store.numberAt payload "last" = block.range.last) := by
  cases stream <;> cases found : world.records block.ref <;>
    simp [Fvapi.Store.blockStored, found, and_assoc, and_comm]

theorem mapM_member_exact {α β : Type} (map : α → Option β) (values : List α)
    (result : List β) (accepted : values.mapM map = some result) :
    ∀ value ∈ result, ∃ original ∈ values, map original = some value := by
  induction values generalizing result with
  | nil => simp at accepted; subst result; simp
  | cons head rest ih =>
    cases first : map head with
    | none => simp [List.mapM_cons, first] at accepted
    | some value =>
      cases tail : rest.mapM map with
      | none => simp [List.mapM_cons, first, tail] at accepted
      | some remaining =>
        simp [List.mapM_cons, first, tail] at accepted
        cases accepted
        intro item found
        rcases List.mem_cons.mp found with same | later
        · cases same
          exact ⟨head, by simp, first⟩
        · obtain ⟨original, member, mapped⟩ := ih remaining tail item later
          exact ⟨original, by simp [member], mapped⟩

theorem mapM_pointwise_exact {α β : Type} (parse : α → Option β) (map : α → β)
    (values : List α) (agrees : ∀ value ∈ values, parse value = some (map value)) :
    values.mapM parse = some (values.map map) := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
    have first := agrees head (by simp)
    have tail := ih (fun value found => agrees value (by simp [found]))
    simp [List.mapM_cons, first, tail]

#print axioms directory_model_root_valid
#print axioms node_matches_exact

#print axioms directory_model_valid

#print axioms directory_valid_iff
#print axioms root_directory_valid_iff
#print axioms block_stored_iff

end FvapiProof.Store.Formats
