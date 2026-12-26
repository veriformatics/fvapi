import FvapiProof.Store.K2CleanStartup
import FvapiProof.Store.StartupBind
import FvapiProof.Store.SurfaceBatchExact
import FvapiProof.Store.Model.PreservesComplete
import FvapiProof.Store.N6Chain
import FvapiProof.Store.ModelDemand
import FvapiProof.Store.AppendFlatten

/-! Store walks SW-K2 F2, history layer: a history head the writer holds reads back through the
production reader (`historyHead?`) exactly — its node records match the canonical node payloads
(`payloadOf`), every leaf block is stored, and the head value's local shape holds. -/
namespace FvapiProof.Store.F2History

open Fvapi.Store

/-- Every record a candidate world reads back is admissible for its kind (its decoder checks). -/
theorem world_admissible (data : CandidateData) (ref : AnyRecordRef) (payload : Fvapi.Json.Value)
    (found : data.world.records ref = some payload) : PayloadAdmissible ref.kind payload := by
  change Option.bind _ (fun bytes => (decodeRecord ref.kind bytes).toOption) = some payload
    at found
  obtain ⟨bytes, -, decoded⟩ := Option.bind_eq_some_iff.mp found
  cases result : decodeRecord ref.kind bytes with
  | error e =>
    rw [result] at decoded
    cases decoded
  | ok actual =>
    rw [result] at decoded
    have same : actual = payload := Option.some.inj decoded
    subst same
    have outcome := (FvapiProof.Store.Formats.decode_record_exact ref.kind
      (FvapiSpec.StoreModel.toBytes bytes) (.ok actual)).mp
      (by rw [FvapiSpec.StoreModel.bytesRoundTrip, result]; rfl)
    cases outcome with
    | ok _ _ admissible =>
      exact (FvapiProof.Store.Formats.payload_admissible ref.kind _).mpr admissible

/-- The canonical node payload the writer stores matches its node (every `nodeMatches` field). -/
theorem payload_matches (founder : String) (d : Directory) :
    nodeMatches d (FvapiProof.Store.N4Spine.payloadOf founder d) = true := by
  simp [nodeMatches, FvapiProof.Store.N4Spine.payloadOf, field, numberAt, arrayAt,
    FvapiProof.Store.StartupProject.member_object]

theorem sum_ge_length (xs : List Nat) (pos : ∀ x ∈ xs, 0 < x) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := pos x (List.mem_cons_self ..)
    have tail := ih (fun y member => pos y (List.mem_cons_of_mem _ member))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem mem_le_sum {xs : List Nat} {x : Nat} (member : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases member
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp member with same | later
    · omega
    · have := ih later
      omega

/-- A valid directory holds at least one block. -/
theorem blocks_pos {d : Directory} (valid : d.Valid) : 0 < d.blocks := by
  induction valid with
  | leaf _ positive => exact positive
  | @branch ref stream range level blocks children _ _ _ positive _ _ _ _ blockCount _ _ ih =>
    simp only [Directory.blocks]
    rw [blockCount]
    obtain ⟨child, member⟩ := List.exists_mem_of_length_pos positive
    have childPos := ih child member
    have le := mem_le_sum (List.mem_map_of_mem (f := Directory.blocks) member)
    omega

/-- Each block covers at least one item, so a directory's blocks never exceed its item count. -/
theorem blocks_le_count {d : Directory} (valid : d.Valid) : d.blocks ≤ d.range.count := by
  rw [← FvapiProof.Store.History.flattenLength d valid,
    ← FvapiProof.Store.History.flattenCount d valid]
  have bound := sum_ge_length ((d.flatten.map Block.range).map Range.count) (by
    intro x member
    simp only [List.mem_map] at member
    obtain ⟨r, ⟨b, bIn, rfl⟩, rfl⟩ := member
    exact (FvapiProof.Store.History.flattenBlockFacts d valid b bIn).2.1.2.2.2.1)
  simpa using bound

/-- A valid directory's blocks fit its level's capacity (`1024 ^ (level + 1)`). -/
theorem blocks_cap {d : Directory} (valid : d.Valid) : d.blocks ≤ 1024 ^ (d.level + 1) := by
  cases valid with
  | leaf _ _ width => simpa [Directory.blocks, Directory.level] using width
  | branch _ _ _ _ _ _ _ _ _ _ capacity => simpa [Directory.blocks, Directory.level,
      blockCapacity] using capacity

/-- A valid head's stored value has the local head shape the reader checks first. -/
theorem headValue_local {h : Head} (valid : h.Valid) : HeadLocal (headValue h) := by
  obtain ⟨-, empty | ⟨d, rootIs, rootValid, -, countIs, blocksIs⟩⟩ := valid
  · obtain ⟨rootNone, count0, blocks0⟩ := empty
    left
    simp [headValue, rootNone, count0, blocks0, numberAt, present,
      FvapiProof.Store.StartupProject.member_object]
  · obtain ⟨dValid, -, -, levelRel, -⟩ := rootValid
    have levelLe := FvapiProof.Store.Formats.directory_level_cap d dValid
    have pos := blocks_pos dValid
    have le := blocks_le_count dValid
    have cap := blocks_cap dValid
    have count : numberAt (headValue h) "count" = d.range.count := by
      simp [headValue, rootIs, countIs, numberAt, FvapiProof.Store.StartupProject.member_object]
    have blocks : numberAt (headValue h) "blocks" = d.blocks := by
      simp [headValue, rootIs, blocksIs, numberAt, FvapiProof.Store.StartupProject.member_object]
    have level : numberAt (headValue h) "level" = d.level := by
      simp [headValue, rootIs, numberAt, FvapiProof.Store.StartupProject.member_object]
    have root : present (headValue h) "root" := by
      simp [headValue, rootIs, present, FvapiProof.Store.StartupProject.member_object]
    have levelAt : present (headValue h) "level" := by
      simp [headValue, rootIs, present, FvapiProof.Store.StartupProject.member_object]
    right
    rw [count, blocks, level]
    refine ⟨by omega, pos, root, levelAt, levelLe, le, cap, fun positive => ?_⟩
    rcases levelRel with zero | grown
    · omega
    · exact grown

/-- The production reading of a stored directory: every node's record reads a payload the node
matches, and every leaf block is stored. -/
inductive ReadsDirectory (world : World) : Directory → Prop
  | leaf {ref : RecordRef .historyNode} {stream : Stream} {range : Range} {blocks : List Block}
      {payload : Fvapi.Json.Value} :
      world.records ref.erase = some payload →
      nodeMatches (.leaf ref stream range blocks) payload = true →
      blocks.all (blockStored world stream) = true →
      ReadsDirectory world (.leaf ref stream range blocks)
  | branch {ref : RecordRef .historyNode} {stream : Stream} {range : Range} {level blocks : Nat}
      {children : List Directory} {payload : Fvapi.Json.Value} :
      world.records ref.erase = some payload →
      nodeMatches (.branch ref stream range level blocks children) payload = true →
      (∀ child ∈ children, ReadsDirectory world child) →
      ReadsDirectory world (.branch ref stream range level blocks children)

open FvapiSpec.StoreModel in
theorem stored_of_reads {world : World} {d : Directory} (reads : ReadsDirectory world d) :
    FvapiSpec.Store.StoredDirectory (FvapiSpec.Store.Formats.Convert.world world)
      (toDirectory d) := by
  induction reads with
  | leaf found matched checked =>
    exact FvapiProof.Store.Formats.stored_leaf_of_checks _ _ _ _ _ _ found matched checked
  | branch found matched _ ih =>
    rw [toDirectory]
    apply FvapiSpec.Store.StoredDirectory.branch (p := _)
    · simpa only [FvapiProof.Store.Formats.history_ref_record,
        FvapiProof.Store.Formats.world_records_exact] using found
    · simpa only [toDirectory] using (FvapiProof.Store.Formats.node_matches_exact _ _).mp matched
    · intro child member
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      exact ih original present

/-- The reader returns exactly a valid directory whose nodes + leaf blocks read back. -/
theorem directoryAt_of_reads {world : World} {d : Directory}
    (locals : ∀ ref payload, world.records ref = some payload → PayloadAdmissible ref.kind payload)
    (valid : d.Valid) (reads : ReadsDirectory world d) :
    directoryAt? 6 world d.stream d.ref = some d := by
  have capped := FvapiProof.Store.Formats.directory_level_cap d valid
  exact FvapiProof.Store.Formats.directory_at_complete 6 world locals d valid
    (stored_of_reads reads) (by omega)

/-- The production history reader returns exactly a valid nonempty head whose root directory
reads back and whose blocks carry their expected generations. -/
theorem historyHead_of_reads {state : State} {world : World} {h : Head} {d : Directory}
    (locals : ∀ ref payload, world.records ref = some payload → PayloadAdmissible ref.kind payload)
    (valid : h.Valid) (rootIs : h.root = some d) (reads : ReadsDirectory world d)
    (generations : d.flatten.all (blockGeneration state world h.stream) = true) :
    historyHead? state world (headValue h) h.stream = some h := by
  have shape := headValue_local valid
  obtain ⟨-, empty | ⟨d', rootIs', rootValid, streamIs, countIs, blocksIs⟩⟩ := valid
  · rw [rootIs] at empty
    cases empty.1
  rw [rootIs] at rootIs'
  cases rootIs'
  have dValid := rootValid.1
  have positive : d.range.count ≠ 0 := by
    have := blocks_pos dValid
    have := blocks_le_count dValid
    omega
  have count : numberAt (headValue h) "count" = d.range.count := by
    simp [headValue, rootIs, countIs, numberAt, FvapiProof.Store.StartupProject.member_object]
  have blocks : numberAt (headValue h) "blocks" = d.blocks := by
    simp [headValue, rootIs, blocksIs, numberAt, FvapiProof.Store.StartupProject.member_object]
  have level : numberAt (headValue h) "level" = d.level := by
    simp [headValue, rootIs, numberAt, FvapiProof.Store.StartupProject.member_object]
  have root : field (headValue h) "root" = refValue d.ref.erase := by
    simp [headValue, rootIs, field, FvapiProof.Store.StartupProject.member_object]
  have refAt : historyRef? (field (headValue h) "root") = some d.ref := by
    rw [root]
    simp [historyRef?, FvapiProof.Store.Formats.object_ref_value, RecordRef.erase]
  have dirAt : directoryAt? 6 world h.stream d.ref = some d := by
    rw [← streamIs]
    exact directoryAt_of_reads locals dValid reads
  have rootOk : rootDirectoryValid d = true :=
    (FvapiProof.Store.Formats.root_directory_valid_iff d).mpr rootValid
  unfold historyHead?
  simp only [shape, not_true_eq_false, ↓reduceIte, count, positive]
  rw [refAt]
  simp only [bind, Option.bind]
  rw [dirAt]
  simp only [rootOk, root, level, blocks, generations, Bool.and_true,
    decide_true, and_self, ↓reduceIte, Option.some.injEq]
  cases h
  simp_all

/-- The reader returns a valid empty head exactly (count 0, no root). -/
theorem historyHead_empty {state : State} {world : World} {h : Head} (valid : h.Valid)
    (rootIs : h.root = none) :
    historyHead? state world (headValue h) h.stream = some h := by
  have shape := headValue_local valid
  obtain ⟨-, empty | ⟨d, rootIs', -⟩⟩ := valid
  · obtain ⟨-, count0, blocks0⟩ := empty
    have count : numberAt (headValue h) "count" = 0 := by
      simp [headValue, rootIs, count0, numberAt, FvapiProof.Store.StartupProject.member_object]
    unfold historyHead?
    simp only [shape, not_true_eq_false, ↓reduceIte, count]
    cases h
    simp_all
  · rw [rootIs] at rootIs'
    cases rootIs'

#print axioms world_admissible
#print axioms historyHead_empty
#print axioms payload_matches
#print axioms historyHead_of_reads
#print axioms directoryAt_of_reads
#print axioms headValue_local
#print axioms blocks_le_count
#print axioms blocks_cap

end FvapiProof.Store.F2History
