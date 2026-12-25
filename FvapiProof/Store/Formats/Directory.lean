import FvapiProof.Store.Formats.Generation

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

@[simp] theorem history_ref_record (reference : Fvapi.Store.RecordRef .historyNode) :
    (toHistoryRef reference).erase = Convert.record reference.erase := rfl

theorem stored_leaf_of_checks (world : Fvapi.Store.World)
    (reference : Fvapi.Store.RecordRef .historyNode) (stream : Fvapi.Store.Stream)
    (range : Fvapi.Store.Range) (blocks : List Fvapi.Store.Block) (payload : Value)
    (found : world.records reference.erase = some payload)
    (matched : Fvapi.Store.nodeMatches (.leaf reference stream range blocks) payload = true)
    (checked : blocks.all (Fvapi.Store.blockStored world stream) = true) :
    StoredDirectory (Convert.world world) (toDirectory (.leaf reference stream range blocks)) := by
  rw [toDirectory]
  apply StoredDirectory.leaf (p := payload)
  · simpa only [history_ref_record, world_records_exact] using found
  · simpa only [toDirectory] using (node_matches_exact _ _).mp matched
  · intro block member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨contents, stored, _, count, same⟩ :=
      (block_stored_iff world stream original).mp ((List.all_eq_true.mp checked) original present)
    refine ⟨contents, ?_, count, ?_⟩
    · simpa only [toBlock, model_record, world_records_exact] using stored
    · cases stream <;>
        simpa only [← stream_value_exact, toStream, toBlock, field_equal, text_equal,
          number_equal, index_name_exact, range_first_exact, range_last_exact] using same

theorem directory_at_sound (fuel : Nat) (world : Fvapi.Store.World)
    (stream : Fvapi.Store.Stream) (reference : Fvapi.Store.RecordRef .historyNode)
    (directory : Fvapi.Store.Directory)
    (accepted : Fvapi.Store.directoryAt? fuel world stream reference = some directory) :
    directory.ref = reference ∧ directory.stream = stream ∧ directory.Valid ∧
      StoredDirectory (Convert.world world) (toDirectory directory) := by
  induction fuel generalizing reference directory with
  | zero => simp [Fvapi.Store.directoryAt?] at accepted
  | succ fuel ih =>
    cases found : world.records reference.erase with
    | none => simp [Fvapi.Store.directoryAt?, found] at accepted
    | some payload =>
      by_cases schema : Fvapi.Store.PayloadAdmissible .historyNode payload
      · by_cases same : Fvapi.Store.field payload "stream" = Fvapi.Store.streamValue stream
        · by_cases zero : Fvapi.Store.numberAt payload "level" = 0
          · cases parsed : (Fvapi.Store.arrayAt payload "children").mapM
                (Fvapi.Store.leafBlock? stream) with
            | none =>
              simp only [Fvapi.Store.directoryAt?, found, bind, Option.bind,
                schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, ite_true, parsed,
                reduceCtorEq] at accepted
            | some blocks =>
              simp only [Fvapi.Store.directoryAt?, found, bind, Option.bind,
                schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, ite_true, parsed] at accepted
              have result : blocks.all (Fvapi.Store.blockStored world stream) = true ∧
                  Fvapi.Store.directoryValid (.leaf reference stream
                    (Fvapi.Store.rangeOf payload) blocks) = true ∧
                  Fvapi.Store.nodeMatches (.leaf reference stream
                    (Fvapi.Store.rangeOf payload) blocks) payload = true ∧
                  Fvapi.Store.Directory.leaf reference stream
                    (Fvapi.Store.rangeOf payload) blocks = directory := by
                simpa only [Option.ite_none_right_eq_some, Bool.and_eq_true,
                  Option.some.injEq, and_assoc] using accepted
              obtain ⟨checked, valid, matched, identity⟩ := result
              subst directory
              exact ⟨rfl, rfl, (directory_valid_iff _).mp valid,
                stored_leaf_of_checks world reference stream _ blocks payload found matched
                  checked⟩
          · cases parsed : (Fvapi.Store.arrayAt payload "children").mapM (fun edge =>
                (Fvapi.Store.historyRef? (Fvapi.Store.field edge "object")).bind fun child =>
                  Fvapi.Store.directoryAt? fuel world stream child) with
            | none =>
              simp only [Option.bind] at parsed
              simp only [Fvapi.Store.directoryAt?, found, bind, Option.bind,
                schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, parsed, reduceCtorEq] at accepted
            | some children =>
              simp only [Option.bind] at parsed
              simp only [Fvapi.Store.directoryAt?, found, bind, Option.bind,
                schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, parsed] at accepted
              have result : Fvapi.Store.directoryValid (.branch reference stream
                    (Fvapi.Store.rangeOf payload) (Fvapi.Store.numberAt payload "level")
                    (Fvapi.Store.numberAt payload "blocks") children) = true ∧
                  Fvapi.Store.nodeMatches (.branch reference stream
                    (Fvapi.Store.rangeOf payload) (Fvapi.Store.numberAt payload "level")
                    (Fvapi.Store.numberAt payload "blocks") children) payload = true ∧
                  Fvapi.Store.Directory.branch reference stream (Fvapi.Store.rangeOf payload)
                    (Fvapi.Store.numberAt payload "level")
                    (Fvapi.Store.numberAt payload "blocks") children = directory := by
                simpa only [Option.ite_none_right_eq_some, Bool.and_eq_true,
                  Option.some.injEq, and_assoc] using accepted
              obtain ⟨valid, matched, identity⟩ := result
              subst directory
              refine ⟨rfl, rfl, (directory_valid_iff _).mp valid, ?_⟩
              rw [toDirectory]
              apply StoredDirectory.branch (p := payload)
              · simpa only [history_ref_record, world_records_exact] using found
              · simpa only [toDirectory] using (node_matches_exact _ _).mp matched
              · intro child member
                obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
                obtain ⟨edge, _, decoded⟩ := mapM_member_exact _ _ children parsed original present
                obtain ⟨childRef, _, childAccepted⟩ := Option.bind_eq_some_iff.mp decoded
                exact (ih childRef original childAccepted).2.2.2
        · simp [Fvapi.Store.directoryAt?, found, schema, same] at accepted
      · simp [Fvapi.Store.directoryAt?, found, schema] at accepted

section EdgeProjection

attribute [local simp] Fvapi.Store.jsonObject Value.object Value.sortMembers
  List.mergeSort List.MergeSort.Internal.splitInTwo List.splitAt List.splitAt.go

theorem edge_object (range : Fvapi.Store.Range) (blocks : Nat)
    (reference : Fvapi.Store.AnyRecordRef) :
    Fvapi.Store.field (Fvapi.Store.edgeValue range blocks reference) "object" =
      Fvapi.Store.refValue reference := by
  simp [Fvapi.Store.edgeValue, Fvapi.Store.field, Fvapi.Store.member]

theorem edge_range (range : Fvapi.Store.Range) (blocks : Nat)
    (reference : Fvapi.Store.AnyRecordRef) :
    Fvapi.Store.rangeOf (Fvapi.Store.edgeValue range blocks reference) = range := by
  cases range
  simp [Fvapi.Store.rangeOf, Fvapi.Store.edgeValue, Fvapi.Store.numberAt, Fvapi.Store.member]

end EdgeProjection

theorem history_ref_value (reference : Fvapi.Store.RecordRef .historyNode) :
    Fvapi.Store.historyRef? (Fvapi.Store.refValue reference.erase) = some reference := by
  simp [Fvapi.Store.historyRef?, object_ref_value, Fvapi.Store.RecordRef.erase]

theorem leaf_block_edge (stream : Fvapi.Store.Stream) (block : Fvapi.Store.Block)
    (same : block.stream = stream)
    (kind : block.ref.kind = match stream with | .checkpoint _ => .indexChunk | _ => .segment) :
    Fvapi.Store.leafBlock? stream (Fvapi.Store.edgeValue block.range 1 block.ref) = some block := by
  subst stream
  cases block with
  | mk stream range reference =>
    cases stream <;>
      simp_all [Fvapi.Store.leafBlock?, edge_object, object_ref_value, edge_range]

theorem range_of_fields (payload : Value) (range : Fvapi.Store.Range)
    (first : Fvapi.Store.numberAt payload "first" = range.first)
    (last : Fvapi.Store.numberAt payload "last" = range.last)
    (count : Fvapi.Store.numberAt payload "count" = range.count) :
    Fvapi.Store.rangeOf payload = range := by
  cases range
  simp_all only [Fvapi.Store.rangeOf]

theorem directory_at_complete (fuel : Nat) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (directory : Fvapi.Store.Directory) (valid : directory.Valid)
    (stored : StoredDirectory (Convert.world world) (toDirectory directory))
    (level : directory.level < fuel) :
    Fvapi.Store.directoryAt? fuel world directory.stream directory.ref = some directory := by
  induction fuel generalizing directory with
  | zero => omega
  | succ fuel ih =>
    cases directory with
    | leaf reference stream range blocks =>
      rw [toDirectory] at stored
      cases stored with
      | leaf found matched elements =>
        rename_i payload
        have found' : world.records reference.erase = some payload := by
          simpa only [history_ref_record, world_records_exact] using found
        have schema : Fvapi.Store.PayloadAdmissible .historyNode payload := locals _ _ found'
        have matched' := (node_matches_exact (.leaf reference stream range blocks) _).mpr
          (by simpa only [toDirectory] using matched)
        have fields := of_decide_eq_true matched'
        simp only [Fvapi.Store.Directory.stream, Fvapi.Store.Directory.level,
          Fvapi.Store.Directory.range, Fvapi.Store.Directory.blocks,
          Fvapi.Store.Directory.childrenValue] at fields
        obtain ⟨same, zero, first, last, count, _, children⟩ := fields
        have summary := range_of_fields _ range first last count
        have blockShapes := (impl_leaf_shape reference stream range blocks).mp valid
        have parsed : (Fvapi.Store.arrayAt payload "children").mapM
            (Fvapi.Store.leafBlock? stream) = some blocks := by
          rw [children, List.mapM_map]
          simpa only [List.map_id, Function.comp_def] using mapM_pointwise_exact
            (fun block => Fvapi.Store.leafBlock? stream
              (Fvapi.Store.edgeValue block.range 1 block.ref)) id blocks (by
                intro block member
                obtain ⟨owned, _, kind⟩ := blockShapes.2.2.2.2 block member
                apply leaf_block_edge stream block owned
                cases stream <;> exact kind)
        have checked : blocks.all (Fvapi.Store.blockStored world stream) = true := by
          apply List.all_eq_true.mpr
          intro block member
          obtain ⟨contents, found, count, same⟩ :=
            elements (toBlock block) (List.mem_map.mpr ⟨block, member, rfl⟩)
          have found' : world.records block.ref = some contents := by
            simpa only [toBlock, model_record, world_records_exact] using found
          apply (block_stored_iff world stream block).mpr
          refine ⟨contents, found', locals _ _ found', count, ?_⟩
          cases stream <;>
            simpa only [← stream_value_exact, toStream, toBlock, text_equal, field_equal,
              number_equal, index_name_exact, range_first_exact, range_last_exact] using same
        have checkedValid := (directory_valid_iff _).mpr valid
        simp only [Fvapi.Store.directoryAt?, Fvapi.Store.Directory.stream,
          Fvapi.Store.Directory.ref, found', bind, Option.bind, schema, not_true_eq_false,
          ite_false, same, ne_self_iff_false, zero, ite_true, parsed, checked, summary,
          checkedValid, matched', Bool.true_and]
    | branch reference stream range height blocks children =>
      rw [toDirectory] at stored
      cases stored with
      | branch found matched elements =>
        rename_i payload
        have found' : world.records reference.erase = some payload := by
          simpa only [history_ref_record, world_records_exact] using found
        have schema : Fvapi.Store.PayloadAdmissible .historyNode payload := locals _ _ found'
        have matched' :=
          (node_matches_exact (.branch reference stream range height blocks children) _).mpr
            (by simpa only [toDirectory] using matched)
        have fields := of_decide_eq_true matched'
        simp only [Fvapi.Store.Directory.stream, Fvapi.Store.Directory.level,
          Fvapi.Store.Directory.range, Fvapi.Store.Directory.blocks,
          Fvapi.Store.Directory.childrenValue] at fields
        obtain ⟨same, heightAt, first, last, count, blocksAt, childrenAt⟩ := fields
        have summary := range_of_fields _ range first last count
        have shape := (impl_branch_shape reference stream range height blocks children).mp valid
        have positive := shape.2.1
        have parsed : (Fvapi.Store.arrayAt payload "children").mapM (fun edge =>
            (Fvapi.Store.historyRef? (Fvapi.Store.field edge "object")).bind fun child =>
              Fvapi.Store.directoryAt? fuel world stream child) = some children := by
          rw [childrenAt, List.mapM_map]
          simpa only [List.map_id, Function.comp_def, Fvapi.Store.Directory.range,
            Fvapi.Store.Directory.blocks] using mapM_pointwise_exact
            (fun child => (Fvapi.Store.historyRef? (Fvapi.Store.field
              (Fvapi.Store.edgeValue child.range child.blocks child.ref.erase) "object")).bind
                fun ref => Fvapi.Store.directoryAt? fuel world stream ref) id children (by
                  intro child member
                  have childValid := shape.2.2.2.2.2.1 child member
                  obtain ⟨childStream, childLevel⟩ := shape.2.2.2.2.2.2.1 child member
                  have childStored := elements (toDirectory child)
                    (List.mem_map.mpr ⟨child, member, rfl⟩)
                  have decoded := ih child childValid childStored (by
                    simp only [Fvapi.Store.Directory.level] at level
                    omega)
                  rw [childStream] at decoded
                  simpa only [edge_object, history_ref_value, Option.bind_some, id_eq]
                    using decoded)
        simp only [Option.bind] at parsed
        have checkedValid := (directory_valid_iff _).mpr valid
        have nonzero : height ≠ 0 := Nat.ne_of_gt positive
        simp only [Fvapi.Store.directoryAt?, Fvapi.Store.Directory.stream,
          Fvapi.Store.Directory.ref, found', bind, schema, not_true_eq_false, ite_false,
          same, ne_self_iff_false, nonzero, parsed, summary, heightAt, blocksAt,
          checkedValid, matched', Bool.true_and, ite_true, Option.bind]

theorem directory_level_cap (directory : Fvapi.Store.Directory) (valid : directory.Valid) :
    directory.level ≤ 5 := by
  cases valid <;> simp only [Fvapi.Store.Directory.level] <;> omega

theorem directory_at_six_exact (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (stream : Fvapi.Store.Stream) (reference : Fvapi.Store.RecordRef .historyNode)
    (directory : Fvapi.Store.Directory) :
    Fvapi.Store.directoryAt? 6 world stream reference = some directory ↔
      directory.ref = reference ∧ directory.stream = stream ∧ directory.Valid ∧
        StoredDirectory (Convert.world world) (toDirectory directory) := by
  constructor
  · exact directory_at_sound 6 world stream reference directory
  · rintro ⟨referenceAt, streamAt, valid, stored⟩
    have capped := directory_level_cap directory valid
    simpa only [referenceAt, streamAt] using
      directory_at_complete 6 world locals directory valid stored (by omega)

#print axioms directory_at_sound
#print axioms directory_at_complete
#print axioms directory_at_six_exact

end FvapiProof.Store.Formats
