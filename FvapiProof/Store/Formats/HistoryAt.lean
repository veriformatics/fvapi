import FvapiProof.Store.Formats.Directory

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

mutual
theorem directory_flatten_exact (directory : Fvapi.Store.Directory) :
    (toDirectory directory).flatten = directory.flatten.map toBlock := by
  cases directory with
  | leaf reference stream range blocks =>
    simp only [toDirectory, Directory.flatten, Fvapi.Store.Directory.flatten]
  | branch reference stream range level blocks children =>
    simpa only [toDirectory, Directory.flatten, Fvapi.Store.Directory.flatten] using
      directories_flatten_exact children

theorem directories_flatten_exact (directories : List Fvapi.Store.Directory) :
    (directories.map toDirectory).flatMap Directory.flatten =
      (directories.flatMap Fvapi.Store.Directory.flatten).map toBlock := by
  cases directories with
  | nil => rfl
  | cons head rest =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, directory_flatten_exact,
      directories_flatten_exact rest]
end

theorem block_items_exact (world : Fvapi.Store.World) (block : Fvapi.Store.Block) :
    blockItems (Convert.world world) (toBlock block) = Fvapi.Store.blockItems world block := by
  simp only [blockItems, Fvapi.Store.blockItems, toBlock, model_record, world_records_exact,
    array_equal]

theorem block_generation_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (stream : Fvapi.Store.Stream) (block : Fvapi.Store.Block) :
    Fvapi.Store.blockGeneration state world stream block = true ↔
      BlockGeneration (toState state) (Convert.world world) (toStream stream) (toBlock block) := by
  simp only [Fvapi.Store.blockGeneration, BlockGeneration, toBlock, stream_eq_exact,
    model_record, world_records_exact, record_kind, kind_expected, Convert.kindBack]
  by_cases same : block.stream = stream
  · cases found : world.records block.ref with
    | none => simp [same]
    | some payload =>
      by_cases segment : block.ref.kind = .segment
      · simp only [same, ne_self_iff_false, ite_false, segment, ite_true, true_and,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, field_equal,
          stream_value_exact, range_first_exact, range_count_exact,
          expected_stream_generation_exact, number_equal]
      · cases stream <;>
          simp [same, segment, toStream, text_equal, index_name_exact]
  · simp [same]

theorem history_generations_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (stream : Fvapi.Store.Stream) (directory : Fvapi.Store.Directory) :
    HistoryGenerations (toState state) (Convert.world world) (toStream stream)
      (toDirectory directory) ↔
      directory.stream = stream ∧
        directory.flatten.all (Fvapi.Store.blockGeneration state world stream) = true := by
  simp only [HistoryGenerations, directory_stream_exact, stream_eq_exact,
    directory_flatten_exact, forall_mem_map_exact, ← block_generation_exact, List.all_eq_true]

theorem history_directory_exact (world : Fvapi.Store.World) (head : Value)
    (stream : Fvapi.Store.Stream) (items : List Value) (directory : Fvapi.Store.Directory) :
    HistoryDirectory (Convert.world world) head (toStream stream) items (toDirectory directory) ↔
      directory.RootValid ∧ directory.stream = stream ∧
      StoredDirectory (Convert.world world) (toDirectory directory) ∧
      Fvapi.Store.field head "root" = Fvapi.Store.refValue directory.ref.erase ∧
      Fvapi.Store.numberAt head "level" = directory.level ∧
      Fvapi.Store.numberAt head "count" = directory.range.count ∧
      Fvapi.Store.numberAt head "blocks" = directory.blocks ∧
      items = directory.flatten.flatMap (Fvapi.Store.blockItems world) := by
  simp only [HistoryDirectory, directory_model_root_valid, directory_stream_exact,
    stream_eq_exact, directory_ref_exact, history_ref_record, ref_value_exact,
    directory_level_exact, directory_range_exact, range_count_exact, directory_blocks_exact,
    directory_flatten_exact, List.flatMap_map, block_items_exact,
    field_equal, number_equal]

theorem head_local_exact (head : Value) :
    HeadLocal head ↔ Fvapi.Store.HeadLocal head := Iff.rfl

theorem history_head_sound (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (head : Value) (stream : Fvapi.Store.Stream) (selected : Fvapi.Store.Head)
    (accepted : Fvapi.Store.historyHead? state world head stream = some selected) :
    Fvapi.Store.HeadLocal head ∧
      ((Fvapi.Store.numberAt head "count" = 0 ∧ selected = ⟨stream, 0, 0, none⟩) ∨
       ∃ directory : Fvapi.Store.Directory,
        selected = ⟨stream, directory.range.count, directory.blocks, some directory⟩ ∧
        HistoryDirectory (Convert.world world) head (toStream stream)
          (directory.flatten.flatMap (Fvapi.Store.blockItems world)) (toDirectory directory) ∧
        HistoryGenerations (toState state) (Convert.world world) (toStream stream)
          (toDirectory directory)) := by
  by_cases headLocal : Fvapi.Store.HeadLocal head
  · refine ⟨headLocal, ?_⟩
    by_cases zero : Fvapi.Store.numberAt head "count" = 0
    · left
      have identity : (⟨stream, 0, 0, none⟩ : Fvapi.Store.Head) = selected := by
        simpa [Fvapi.Store.historyHead?, headLocal, zero] using accepted
      exact ⟨zero, identity.symm⟩
    · cases referenceAt : Fvapi.Store.historyRef? (Fvapi.Store.field head "root") with
      | none => simp [Fvapi.Store.historyHead?, headLocal, zero, referenceAt] at accepted
      | some reference =>
        cases directoryAt : Fvapi.Store.directoryAt? 6 world stream reference with
        | none =>
          simp [Fvapi.Store.historyHead?, headLocal, zero, referenceAt, directoryAt] at accepted
        | some directory =>
          have properties := directory_at_sound 6 world stream reference directory directoryAt
          have checks : Fvapi.Store.rootDirectoryValid directory = true ∧
              (Fvapi.Store.field head "root" = Fvapi.Store.refValue directory.ref.erase ∧
               Fvapi.Store.numberAt head "level" = directory.level ∧
               Fvapi.Store.numberAt head "count" = directory.range.count ∧
               Fvapi.Store.numberAt head "blocks" = directory.blocks) ∧
              directory.flatten.all (Fvapi.Store.blockGeneration state world stream) = true ∧
              (⟨stream, directory.range.count, directory.blocks, some directory⟩ :
                Fvapi.Store.Head) = selected := by
            simpa only [Fvapi.Store.historyHead?, headLocal, zero, not_true_eq_false, ite_false,
              referenceAt, directoryAt, bind, Option.bind, Option.ite_none_right_eq_some,
              Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, and_assoc] using accepted
          obtain ⟨root, summaries, generations, identity⟩ := checks
          right
          refine ⟨directory, identity.symm, ?_, ?_⟩
          · exact (history_directory_exact world head stream _ directory).mpr
              ⟨(root_directory_valid_iff _).mp root, properties.2.1,
                properties.2.2.2, summaries.1, summaries.2.1, summaries.2.2.1,
                summaries.2.2.2, rfl⟩
          · exact (history_generations_exact state world stream directory).mpr
              ⟨properties.2.1, generations⟩
  · simp [Fvapi.Store.historyHead?, headLocal] at accepted

theorem history_items_sound (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (head : Value) (stream : Fvapi.Store.Stream) (items : List Value)
    (accepted : Fvapi.Store.historyItems? state world head stream = some items) :
    HistoryAt (toState state) (Convert.world world) head (toStream stream) items := by
  cases selectedAt : Fvapi.Store.historyHead? state world head stream with
  | none => simp [Fvapi.Store.historyItems?, selectedAt] at accepted
  | some selected =>
    obtain ⟨headLocal, cases⟩ := history_head_sound state world head stream selected selectedAt
    rcases cases with ⟨zero, rfl⟩ | ⟨directory, rfl, history, generations⟩
    · have empty : items = [] := by
        simpa [Fvapi.Store.historyItems?, selectedAt] using accepted.symm
      left
      exact ⟨(head_local_exact head).mpr headLocal, by simpa only [number_equal] using zero, empty⟩
    · have same : directory.flatten.flatMap (Fvapi.Store.blockItems world) = items := by
        simpa [Fvapi.Store.historyItems?, selectedAt] using accepted
      right
      exact ⟨toDirectory directory, same ▸ history, generations⟩

theorem directory_range_valid (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    directory.range.Valid := by
  cases valid with
  | leaf _ _ _ ranges _ => exact ranges.2.1
  | branch _ _ _ _ _ _ _ ranges _ _ _ => exact ranges.2.1

theorem history_head_complete (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (head : Value) (headLocal : Fvapi.Store.HeadLocal head) (stream : Fvapi.Store.Stream)
    (items : List Value) (directory : Fvapi.Store.Directory)
    (history : HistoryDirectory (Convert.world world) head (toStream stream) items
      (toDirectory directory))
    (generations : HistoryGenerations (toState state) (Convert.world world) (toStream stream)
      (toDirectory directory)) :
    Fvapi.Store.historyHead? state world head stream =
      some ⟨stream, directory.range.count, directory.blocks, some directory⟩ := by
  obtain ⟨rootValid, streamAt, stored, rootAt, levelAt, countAt, blocksAt, _⟩ :=
    (history_directory_exact world head stream items directory).mp history
  have rangeValid := directory_range_valid directory rootValid.1
  have nonzero : Fvapi.Store.numberAt head "count" ≠ 0 := by
    rw [countAt]
    exact Nat.ne_of_gt rangeValid.2.2.2.1
  have referenceAt : Fvapi.Store.historyRef? (Fvapi.Store.field head "root") =
      some directory.ref := by rw [rootAt, history_ref_value]
  have directoryAt : Fvapi.Store.directoryAt? 6 world stream directory.ref = some directory := by
    rw [← streamAt]
    exact directory_at_complete 6 world locals directory rootValid.1 stored
      (by have capped := directory_level_cap directory rootValid.1; omega)
  have root := (root_directory_valid_iff directory).mpr rootValid
  have generation := ((history_generations_exact state world stream directory).mp generations).2
  simp only [Fvapi.Store.historyHead?, headLocal, nonzero, not_true_eq_false, ite_false]
  simp only [referenceAt, bind, Option.bind, directoryAt]
  simp [root, rootAt, levelAt, countAt, blocksAt, generation]

theorem history_head_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (head : Value) (stream : Fvapi.Store.Stream) (selected : Fvapi.Store.Head) :
    Fvapi.Store.historyHead? state world head stream = some selected ↔
      Fvapi.Store.HeadLocal head ∧
      ((Fvapi.Store.numberAt head "count" = 0 ∧ selected = ⟨stream, 0, 0, none⟩) ∨
       ∃ directory : Fvapi.Store.Directory,
        selected = ⟨stream, directory.range.count, directory.blocks, some directory⟩ ∧
        HistoryDirectory (Convert.world world) head (toStream stream)
          (directory.flatten.flatMap (Fvapi.Store.blockItems world)) (toDirectory directory) ∧
        HistoryGenerations (toState state) (Convert.world world) (toStream stream)
          (toDirectory directory)) := by
  constructor
  · exact history_head_sound state world head stream selected
  · rintro ⟨headLocal, (⟨zero, rfl⟩ | ⟨directory, rfl, history, generations⟩)⟩
    · simp [Fvapi.Store.historyHead?, headLocal, zero]
    · exact history_head_complete state world locals head headLocal stream _ directory history
        generations

theorem history_items_complete (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (head : Value) (headLocal : Fvapi.Store.HeadLocal head) (stream : Fvapi.Store.Stream)
    (items : List Value)
    (history : HistoryAt (toState state) (Convert.world world) head (toStream stream) items) :
    Fvapi.Store.historyItems? state world head stream = some items := by
  rcases history with ⟨_, zero, rfl⟩ | ⟨directory, history, generations⟩
  · have zero' : Fvapi.Store.numberAt head "count" = 0 := zero
    simp [Fvapi.Store.historyItems?, Fvapi.Store.historyHead?, headLocal, zero']
  · let production := fromDirectory directory
    have mapped : toDirectory production = directory := directorySpecRoundTrip directory
    have history' : HistoryDirectory (Convert.world world) head (toStream stream) items
        (toDirectory production) := by rw [mapped]; exact history
    have generations' : HistoryGenerations (toState state) (Convert.world world) (toStream stream)
        (toDirectory production) := by rw [mapped]; exact generations
    have selected := history_head_complete state world locals head headLocal stream items
      production history' generations'
    have same :=
      ((history_directory_exact world head stream items production).mp history').2.2.2.2.2.2.2
    simpa [Fvapi.Store.historyItems?, selected] using congrArg some same.symm

theorem history_items_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (head : Value) (headLocal : Fvapi.Store.HeadLocal head) (stream : Fvapi.Store.Stream)
    (items : List Value) :
    Fvapi.Store.historyItems? state world head stream = some items ↔
      HistoryAt (toState state) (Convert.world world) head (toStream stream) items :=
  ⟨history_items_sound state world head stream items,
    history_items_complete state world locals head headLocal stream items⟩

#print axioms directory_flatten_exact
#print axioms block_generation_exact
#print axioms history_head_sound
#print axioms history_items_sound
#print axioms history_head_complete
#print axioms history_items_exact
#print axioms history_head_exact

end FvapiProof.Store.Formats
