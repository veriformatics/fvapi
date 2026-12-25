import FvapiProof.Store.StartupSound
import FvapiProof.Store.SurfaceCheckpoint

open private Fvapi.Store.Startup.chunkOccupancy Fvapi.Store.Startup.view Fvapi.Store.Startup.graph
  Fvapi.Store.Startup.required Fvapi.Store.Startup.history Fvapi.Store.Startup.record
  Fvapi.Store.Startup.reconstruct from Fvapi.Store.Startup

/-! S1 views: two valid stored directories sharing a root flatten to equal block counts (the shared
payload fixes level, hence leaf | branch, and every child edge), hence production's
one-directory occupancy check proves the reviewed `ChunkOccupancy` over all of them. -/
namespace FvapiProof.Store.StartupViews

open FvapiSpec.Store Fvapi.Json

section EdgeProjection

attribute [local simp] FvapiSpec.Store.jsonObject List.mergeSort
  List.MergeSort.Internal.splitInTwo List.splitAt List.splitAt.go

theorem edge_object (range : Range) (blocks : Nat) (reference : AnyRecordRef) :
    field (edgeValue range blocks reference) "object" = refValue reference := by
  simp [edgeValue, field, member]

theorem edge_count (range : Range) (blocks : Nat) (reference : AnyRecordRef) :
    numberAt (edgeValue range blocks reference) "count" = range.count := by
  simp [edgeValue, numberAt, member]

end EdgeProjection

open FvapiSpec.Store.Formats in
theorem ref_value_injective {left right : AnyRecordRef} (same : refValue left = refValue right) :
    left = right := by
  have back := congrArg Fvapi.Store.objectRefOf
    (show Fvapi.Store.refValue (Convert.recordBack left) =
        Fvapi.Store.refValue (Convert.recordBack right) by
      rw [← FvapiProof.Store.Formats.ref_value_exact, ← FvapiProof.Store.Formats.ref_value_exact,
        FvapiProof.Store.Formats.record_roundtrip_spec,
        FvapiProof.Store.Formats.record_roundtrip_spec]
      exact same)
  rw [FvapiProof.Store.Formats.object_ref_value, FvapiProof.Store.Formats.object_ref_value] at back
  have records : Convert.recordBack left = Convert.recordBack right := by
    simpa using back
  simpa only [FvapiProof.Store.Formats.record_roundtrip_spec] using congrArg Convert.record records

/-- Equal edge lists pair each member with one of equal "object" reference. -/
theorem edge_partner {α β : Type} {xs : List α} {ys : List β} (f : α → Value) (g : β → Value)
    (same : xs.map f = ys.map g) {x : α} (member : x ∈ xs) : ∃ y ∈ ys, g y = f x := by
  have mapped : f x ∈ ys.map g := same ▸ List.mem_map_of_mem member
  obtain ⟨y, inside, equal⟩ := List.mem_map.mp mapped
  exact ⟨y, inside, equal⟩

theorem records_unique {w : World} {reference : AnyRecordRef} {p q : Value}
    (left : w.records reference = some p) (right : w.records reference = some q) : p = q :=
  Option.some.inj (left.symm.trans right)

/-- Equal edge lists over two child lists whose equal edges give equal flattened block counts give
equal flattened block counts. -/
theorem flatMap_counts {xs ys : List Directory} (edge : Directory → Value)
    (same : xs.map edge = ys.map edge)
    (step : ∀ x ∈ xs, ∀ y ∈ ys, edge x = edge y →
      x.flatten.map (fun block => block.range.count) =
        y.flatten.map (fun block => block.range.count)) :
    (xs.flatMap Directory.flatten).map (fun block => block.range.count) =
      (ys.flatMap Directory.flatten).map (fun block => block.range.count) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at same
  | cons x rest ih =>
    cases ys with
    | nil => simp at same
    | cons y others =>
      simp only [List.map_cons, List.cons.injEq] at same
      simp only [List.flatMap_cons, List.map_append]
      rw [step x (List.mem_cons_self ..) y (List.mem_cons_self ..) same.1,
        ih same.2 fun x' xIn y' yIn => step x' (List.mem_cons_of_mem _ xIn) y'
          (List.mem_cons_of_mem _ yIn)]

/-- Two valid stored directories with one root flatten to equal block counts: the shared payload
fixes the level (leaf = 0, a valid branch > 0) and every child edge. -/
theorem stored_counts_unique {w : World} {other : Directory} (stored : StoredDirectory w other) :
    ∀ {mine : Directory}, other.Valid → mine.Valid → StoredDirectory w mine →
      other.ref.erase = mine.ref.erase →
      other.flatten.map (fun block => block.range.count) =
        mine.flatten.map (fun block => block.range.count) := by
  induction stored with
  | @leaf ref stream range blocks p found matched _ =>
    intro mine _ validMine storedMine sameRoot
    cases storedMine with
    | @leaf ref' stream' range' blocks' p' found' matched' _ =>
      have samePayload := records_unique found (sameRoot ▸ found')
      subst samePayload
      have children := matched.2.2.2.2.2.2.symm.trans matched'.2.2.2.2.2.2
      simp only [Directory.childrenValue] at children
      have counts := congrArg (List.map fun v => numberAt v "count") children
      simpa only [List.map_map, Function.comp_def, edge_count, Directory.flatten] using counts
    | @branch ref' stream' range' level blocks' children p' found' matched' _ =>
      have samePayload := records_unique found (sameRoot ▸ found')
      subst samePayload
      have levels := matched.2.1.symm.trans matched'.2.1
      simp only [Directory.level] at levels
      cases validMine with
      | branch _ positive _ _ _ _ _ _ _ _ _ => omega
  | @branch ref stream range level blocks children p found matched _ ih =>
    intro mine validOther validMine storedMine sameRoot
    cases storedMine with
    | @leaf ref' stream' range' blocks' p' found' matched' _ =>
      have samePayload := records_unique found (sameRoot ▸ found')
      subst samePayload
      have levels := matched.2.1.symm.trans matched'.2.1
      simp only [Directory.level] at levels
      cases validOther with
      | branch _ positive _ _ _ _ _ _ _ _ _ => omega
    | @branch ref' stream' range' level' blocks' children' p' found' matched' storedChildren =>
      have samePayload := records_unique found (sameRoot ▸ found')
      subst samePayload
      have edges := matched.2.2.2.2.2.2.symm.trans matched'.2.2.2.2.2.2
      simp only [Directory.childrenValue] at edges
      cases validOther with
      | branch _ _ _ _ _ childrenValid _ _ _ _ _ =>
        cases validMine with
        | branch _ _ _ _ _ childrenValid' _ _ _ _ _ =>
          simp only [Directory.flatten]
          refine flatMap_counts _ edges fun x xIn y yIn same => ?_
          have objects := congrArg (fun v => field v "object") same
          simp only [edge_object] at objects
          exact ih x xIn (childrenValid x xIn) (childrenValid' y yIn) (storedChildren y yIn)
            (ref_value_injective objects)

#print axioms stored_counts_unique

/-- Short-chunk counting reads the block counts alone. -/
theorem short_count {α : Type} (count : α → Nat) (blocks : List α) :
    (blocks.filter fun block => count block < 512).length =
      ((blocks.map count).filter fun n => n < 512).length := by
  rw [List.filter_map, List.length_map]
  rfl

open FvapiSpec.Store.Formats FvapiSpec.StoreModel in
/-- Production's occupancy check over the one decoded chunk directory proves the reviewed
`ChunkOccupancy` over every valid stored directory with that root. -/
theorem chunk_occupancy_sound {state : Fvapi.Store.State} {world : Fvapi.Store.World}
    {head : Value} {kind : Fvapi.Store.IndexKind} {selected : Fvapi.Store.Head}
    (selectedAt : Fvapi.Store.historyHead? state world head (.checkpoint kind) = some selected)
    (checked : Fvapi.Store.Startup.chunkOccupancy world head kind = .ok ()) :
    ChunkOccupancy (Convert.world world) head := by
  obtain ⟨headLocal, chosen⟩ :=
    FvapiProof.Store.Formats.history_head_sound state world head _ selected selectedAt
  intro other validOther stored rootAt
  by_cases zero : Fvapi.Store.numberAt head "count" = 0
  · exfalso
    have absent : Fvapi.Store.member head "root" = none := by
      rcases headLocal with ⟨_, _, notRoot, _⟩ | ⟨positive, _⟩
      · cases present : Fvapi.Store.member head "root" with
        | none => rfl
        | some _ => exact absurd (by simp [Fvapi.Store.present, present]) notRoot
      · omega
    have nullRoot : field head "root" = .null := by
      simp [field, FvapiProof.Store.Formats.member_equal, absent]
    rw [nullRoot] at rootAt
    simp [refValue, jsonObject] at rootAt
  · rcases chosen with ⟨zero', _⟩ | ⟨directory, selectedIs, history, _⟩
    · exact absurd zero' zero
    obtain ⟨rootValid, _, storedMine, rootMine, _⟩ := history
    unfold Fvapi.Store.Startup.chunkOccupancy at checked
    simp only [zero, reduceIte] at checked
    cases refAt : Fvapi.Store.historyRef? (Fvapi.Store.field head "root") with
    | none =>
      simp [refAt, Fvapi.Store.Startup.required, Fvapi.Store.Startup.graph, bind,
        Except.bind] at checked
    | some reference =>
      cases dirAt : Fvapi.Store.directoryAt? 6 world (.checkpoint kind) reference with
      | none =>
        simp [refAt, dirAt, Fvapi.Store.Startup.required, Fvapi.Store.Startup.graph, bind,
          Except.bind] at checked
      | some decoded =>
        simp only [refAt, dirAt, Fvapi.Store.Startup.required, bind, Except.bind] at checked
        have same : decoded = directory := by
          have unfolded := selectedAt
          rw [selectedIs] at unfolded
          simp [Fvapi.Store.historyHead?, headLocal, zero, refAt, dirAt] at unfolded
          exact unfolded.2.2.2
        subst same
        split at checked
        · rename_i occupancy
          have sameRoot : other.ref.erase = (toDirectory decoded).ref.erase :=
            ref_value_injective (rootAt.symm.trans rootMine)
          have counts := stored_counts_unique stored validOther rootValid.1 storedMine sameRoot
          rw [FvapiProof.Store.Formats.directory_flatten_exact, List.map_map] at counts
          have mapped : decoded.flatten.map
              ((fun block : FvapiSpec.Store.Block => block.range.count) ∘ toBlock) =
              decoded.flatten.map (fun block => block.range.count) := rfl
          rw [short_count, counts, mapped, ← short_count]
          exact occupancy
        · simp [Fvapi.Store.Startup.graph] at checked

#print axioms chunk_occupancy_sound


theorem record_ok {world : Fvapi.Store.World} {value : Value} {kind : Fvapi.Store.Kind}
    {reference : Fvapi.Store.AnyRecordRef} {payload : Value}
    (ran : Fvapi.Store.Startup.record world value kind = .ok (reference, payload)) :
    Fvapi.Store.objectRefOf value = some (.record reference) ∧
      world.records reference = some payload := by
  unfold Fvapi.Store.Startup.record at ran
  split at ran
  · rename_i actual found
    split at ran
    · simp [Fvapi.Store.Startup.graph] at ran
    · cases recorded : world.records actual with
      | none =>
        simp [recorded, Fvapi.Store.Startup.required, Fvapi.Store.Startup.graph, bind,
          Except.bind] at ran
      | some contents =>
        simp only [recorded, Fvapi.Store.Startup.required, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact ⟨found, recorded⟩
  · simp [Fvapi.Store.Startup.graph] at ran

theorem history_head_of_ok {state : Fvapi.Store.State} {world : Fvapi.Store.World} {head : Value}
    {stream : Fvapi.Store.Stream} {items : List Value} {selected : Fvapi.Store.Head}
    (ran : Fvapi.Store.Startup.history state world head stream items = .ok selected) :
    Fvapi.Store.historyHead? state world head stream = some selected := by
  unfold Fvapi.Store.Startup.history at ran
  cases found : Fvapi.Store.historyHead? state world head stream with
  | none =>
    simp [found, Fvapi.Store.Startup.required, Fvapi.Store.Startup.graph, bind, Except.bind] at ran
  | some chosen =>
    simp only [found, Fvapi.Store.Startup.required, bind, Except.bind] at ran
    split at ran
    · simp only [pure, Except.pure, Except.ok.injEq] at ran
      rw [ran]
    · simp [Fvapi.Store.Startup.graph] at ran

open FvapiSpec.Store.Formats FvapiSpec.StoreModel in
theorem index_item_value_exact (production : Fvapi.Store.AddressMap)
    (item : Fvapi.Store.IndexItem) :
    indexItemValue (StartupSound.modelAddress production) (toIndexItem item) =
      Fvapi.Store.indexItemValue production item := by
  have mapping := StartupSound.model_mapping production
  cases item with
  | entry identity =>
    have at_entry := mapping (.entry identity)
    simp only [toIndexItem, indexItemValue, Fvapi.Store.indexItemValue,
      FvapiProof.Store.Formats.entry_value_exact]
    simp only [toLogicalRef] at at_entry
    rw [at_entry, FvapiProof.Store.Formats.ref_value_exact]
    rfl
  | entryHead identity =>
    have at_entry := mapping (.entry identity)
    simp only [toIndexItem, indexItemValue, Fvapi.Store.indexItemValue,
      FvapiProof.Store.Formats.entry_value_exact]
    simp only [toLogicalRef] at at_entry
    rw [at_entry, FvapiProof.Store.Formats.ref_value_exact]
    rfl
  | row caller id revision =>
    have at_row := mapping (.row caller id revision)
    simp only [toIndexItem, indexItemValue, Fvapi.Store.indexItemValue]
    simp only [toLogicalRef] at at_row
    rw [at_row, FvapiProof.Store.Formats.ref_value_exact]
    rfl
  | openMiss caller keys id revision =>
    have at_row := mapping (.row caller id revision)
    simp only [toIndexItem, indexItemValue, Fvapi.Store.indexItemValue,
      FvapiProof.Store.Formats.keys_value_exact]
    simp only [toLogicalRef] at at_row
    rw [at_row, FvapiProof.Store.Formats.ref_value_exact]
    rfl
  | idempotency caller key row =>
    have at_origin := mapping (.origin caller row)
    simp only [toIndexItem, indexItemValue, Fvapi.Store.indexItemValue]
    simp only [toLogicalRef] at at_origin
    rw [at_origin, FvapiProof.Store.Formats.ref_value_exact]
    rfl
  | _ =>
    simp only [toIndexItem, indexItemValue, Fvapi.Store.indexItemValue,
      FvapiProof.Store.Formats.entry_value_exact]
    rfl

#print axioms index_item_value_exact


open FvapiSpec.Store.Formats FvapiSpec.StoreModel in
/-- A view `reconstruct` accepted is its reviewed `ViewRepresentation`. -/
theorem view_sound {limits : FvapiSpec.Store.Limits} {state : Fvapi.Store.State}
    {data : Fvapi.Store.CandidateData} {world : Fvapi.Store.World} {kind : Fvapi.Store.IndexKind}
    {value : Value} {result : Fvapi.Store.IndexView} (valid : (toState state).Valid)
    (ran : Fvapi.Store.Startup.view (fromLimits limits) state data world kind value = .ok result) :
    ViewRepresentation limits (toState state) (StartupSound.modelAddress data.address)
      (Convert.world world) (toIndexKind kind) value := by
  have mapping := StartupSound.model_mapping data.address
  unfold Fvapi.Store.Startup.view at ran
  obtain ⟨tail, ran⟩ := StartupSound.guard_ok ran
  obtain ⟨coveredLe, countEq, bytesEq, countLe, bytesLe⟩ := Classical.not_not.mp tail
  have tailExact : tailBytes (eventValue (StartupSound.modelAddress data.address))
      ((toState state).authority.drop (Fvapi.Store.numberAt value "covered_operation")) =
      Fvapi.Store.tailBytes (Fvapi.Store.eventValue data.address)
        (state.authority.drop (Fvapi.Store.numberAt value "covered_operation")) := by
    rw [FvapiProof.Store.Hist.drop_eq,
      show (toState state).authority = state.authority.toList.map toEvent from rfl,
      ← List.map_drop, ← FvapiProof.Store.Model.tailBytesExact]
    simp only [FvapiProof.Store.Formats.event_value_exact _ _ mapping]
  unfold ViewRepresentation
  simp only [FvapiProof.Store.Formats.number_equal, FvapiProof.Store.Formats.member_equal]
  refine ⟨coveredLe, countEq, tailExact ▸ bytesEq, countLe, bytesLe, ?_⟩
  cases checkpointAt : Fvapi.Store.member value "checkpoint" with
  | none =>
    simp only [checkpointAt] at ran
    split at ran
    · rename_i zero
      exact Or.inl ⟨rfl, zero⟩
    · simp [Fvapi.Store.Startup.graph] at ran
  | some reference =>
    simp only [checkpointAt] at ran
    obtain ⟨⟨checkpointRef, checkpoint⟩, recorded, ran⟩ := StartupSound.bind_ok.mp ran
    obtain ⟨objectAt, checkpointFound⟩ := record_ok recorded
    obtain ⟨names, ran⟩ := StartupSound.guard_ok ran
    have named := not_or.mp names
    obtain ⟨_, sourceRan, ran⟩ := StartupSound.bind_ok.mp ran
    obtain ⟨_, chunksRan, ran⟩ := StartupSound.bind_ok.mp ran
    obtain ⟨_, occupancyRan, _⟩ := StartupSound.bind_ok.mp ran
    refine Or.inr ⟨reference, checkpoint,
      (Fvapi.Store.index (Fvapi.Store.restrict state
        (Fvapi.Store.numberAt value "covered_operation")) kind).map toIndexItem,
      rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold World.recordAt
      rw [← FvapiProof.Store.Formats.object_ref_of, objectAt]
      simpa [Convert.object, Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod]
        using checkpointFound
    · rw [FvapiProof.Store.Formats.text_equal]
      have indexAt := Classical.not_not.mp named.1
      rw [indexAt]
      cases kind <;> rfl
    · rw [FvapiProof.Store.Formats.field_equal]
      exact Classical.not_not.mp named.2
    · have items : ((toState state).authority.take
          (Fvapi.Store.numberAt value "covered_operation")).map
          (eventValue (StartupSound.modelAddress data.address)) =
          (state.authority.take (Fvapi.Store.numberAt value "covered_operation")).map
            (Fvapi.Store.eventValue data.address) := by
        rw [FvapiProof.Store.Hist.take_eq,
          show (toState state).authority = state.authority.toList.map toEvent from rfl,
          ← List.map_take]
        simp only [List.map_map, Function.comp_def,
          FvapiProof.Store.Formats.event_value_exact _ _ mapping]
      rw [items, FvapiProof.Store.Formats.field_equal, FvapiProof.Store.Formats.field_equal]
      exact FvapiProof.Store.Formats.history_items_sound _ _ _ _ _
        (StartupSound.history_items_of_ok sourceRan)
    · have items : ((Fvapi.Store.index (Fvapi.Store.restrict state
          (Fvapi.Store.numberAt value "covered_operation")) kind).map toIndexItem).map
          (indexItemValue (StartupSound.modelAddress data.address)) =
          (Fvapi.Store.index (Fvapi.Store.restrict state
            (Fvapi.Store.numberAt value "covered_operation")) kind).map
            (Fvapi.Store.indexItemValue data.address) := by
        simp only [List.map_map, Function.comp_def, index_item_value_exact]
      rw [items, FvapiProof.Store.Formats.field_equal]
      exact FvapiProof.Store.Formats.history_items_sound _ _ _ (.checkpoint kind) _
        (StartupSound.history_items_of_ok chunksRan)
    · rw [FvapiProof.Store.Formats.field_equal]
      exact chunk_occupancy_sound (history_head_of_ok chunksRan) occupancyRan
    · exact FvapiProof.Store.Model.restrictIndexOfOpenMiss state valid _ kind
        (FvapiProof.Store.Model.restrictOpenMissUnique (toState state) valid _)

#print axioms view_sound


open FvapiSpec.Store.Formats FvapiSpec.StoreModel in
/-- The sealed root's own reviewed representation: replay bindings over the startup cache world. -/
theorem reconstruct_represents (hash : Hash) (limits : Limits) (observed : ObjectObservations)
    (current generation : Value) (root : RecordRef .generation) (cache : ReadCache)
    (reads : List ObjectKey) (sealed : Fvapi.Store.SealedRoot)
    (visited : Visit hash observed [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads)
    (accepted : Fvapi.Store.Startup.reconstruct (Convert.hashBack hash) (fromLimits limits)
      current generation (Convert.recordBack root.erase) (Convert.cacheBack cache)
      (reads.map Convert.keyBack) = .ok sealed) :
    Representation hash limits (toState sealed.state)
      (StartupSound.modelAddress sealed.data.address)
      (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache))) root := by
  have ok := StartupSound.reconstruct_ok accepted
  have payloadAt := FvapiProof.Store.Startup.visited_record_payload hash observed root.erase cache
    generation reads visited
  have generationAdmissible : PayloadAdmissible .generation generation := by
    have production := FvapiProof.Store.Formats.cache_world_payload_valid
      (Convert.cacheBack cache) _ generation payloadAt
    have spec := (FvapiProof.Store.Formats.payload_admissible _ generation).mp production
    have kindAt : Convert.kind (Convert.recordBack root.erase).kind = .generation := by
      simp only [Convert.recordBack, FvapiProof.Store.Formats.kind_roundtrip_spec]
      rfl
    rwa [kindAt] at spec
  obtain ⟨_, valid⟩ := StartupSound.replay_reviewed ok
    (FvapiProof.Store.StartupIdentity.generation_identity generation generationAdmissible)
  apply StartupSound.reconstruct_representation hash limits observed generation root cache reads
    sealed visited ok
  intro kind _
  have member : fromIndexKind kind ∈ Fvapi.Store.indexKinds := by
    cases kind <;> simp [fromIndexKind, Fvapi.Store.indexKinds]
  obtain ⟨_, viewAt⟩ := ok.views _ member
  have represented := view_sound valid viewAt
  have kindBack : toIndexKind (fromIndexKind kind) = kind := by cases kind <;> rfl
  have nameBack : Fvapi.Store.indexName (fromIndexKind kind) = indexName kind := by
    cases kind <;> rfl
  rw [kindBack, nameBack] at represented
  simpa only [FvapiProof.Store.Formats.field_equal] using represented

open FvapiSpec.Store.Formats FvapiSpec.StoreModel in
/-- S1: a startup reconstruction that succeeds yields a reviewed post-read-valid state over the
startup cache (address = the replay's bindings, world = the cache world). -/
theorem reconstruct_sound (hash : Hash) (limits : Limits) (observed : ObjectObservations)
    (current generation : Value) (root : RecordRef .generation) (cache : ReadCache)
    (reads : List ObjectKey) (sealed : Fvapi.Store.SealedRoot)
    (visited : Visit hash observed [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads)
    (agreement : numberAt current "number" = numberAt generation "number")
    (accepted : Fvapi.Store.Startup.reconstruct (Convert.hashBack hash) (fromLimits limits)
      current generation (Convert.recordBack root.erase) (Convert.cacheBack cache)
      (reads.map Convert.keyBack) = .ok sealed) :
    PostReadValid hash limits current root cache (toState sealed.state) := by
  have ok := StartupSound.reconstruct_ok accepted
  refine ⟨?_, StartupSound.modelAddress sealed.data.address,
    Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache)), ?_,
    reconstruct_represents hash limits observed current generation root cache reads sealed visited
      accepted⟩
  · rw [agreement, FvapiProof.Store.Formats.number_equal]
    exact ok.counters.1.symm
  · simpa only [FvapiProof.Store.Formats.cache_roundtrip_spec] using
      FvapiProof.Store.Formats.cache_world_exact (Convert.cacheBack cache)

#print axioms reconstruct_sound

end FvapiProof.Store.StartupViews
