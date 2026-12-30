import FvapiProof.Store.G4Step
import FvapiProof.Store.K2Directory

open private Fvapi.Store.checkpointChunks Fvapi.Store.refreshKindChunks
  Fvapi.Store.refreshViewsChunks from FvapiRef.Store.Seal
open private Fvapi.Store.CandidateData.objects Fvapi.Store.objectAddress
  from Fvapi.Store.Candidates

/-! Store walks SW-K2 F2, consumers (reviewer-25 F2 closure; reviewer-28 F2-d): every map the
root's stored authority selects encodes each index item, each recorded chunk and, at a crossing,
the emitted checkpoint's chunk stream exactly as the root's own bindings do. -/
namespace FvapiProof.Store.F2Consumers

open Fvapi.Store FvapiProof.Store.K2Clean FvapiProof.Store.K2Seal FvapiProof.Store.K2Tree
  FvapiProof.Store.K2Index FvapiProof.Store.LiveSeal FvapiProof.Store.F2History
  FvapiProof.Store.F2Authority FvapiProof.Store.F2Seal FvapiProof.Store.G4Step

variable {hash : Fvapi.Store.Hash}

section Items

/-- Any map the root's stored authority selects encodes each index item as the root's bindings
do (the item's refs are authority roots of a valid state). -/
theorem item_selected {root : SealedRoot} (inv : RootInv hash root) {A : AddressMap}
    (selected : AuthorityItems root (headValue root.layout.authority) A)
    {kind : IndexKind} {item : IndexItem} (member : item ∈ index root.state kind) :
    indexItemValue A item = indexItemValue root.data.address item := by
  apply itemValue_congr
  intro l inRefs
  exact authority_selected inv.authority selected l
    (FvapiProof.Store.K2CleanStartup.named_root inv.valid
      (FvapiProof.Store.K2CleanStartup.item_refs_named root.state kind
        ((FvapiProof.Store.K2Index.mem_index root.state kind item).mp member) inRefs))

theorem part_items {root : SealedRoot} (inv : RootInv hash root) {kind : IndexKind}
    {k : List KeyAtom} {p : IndexPart} (part : (root.chunks.get kind).parts[k]? = some p) :
    ∀ item ∈ p.items, item ∈ index root.state kind := by
  intro item member
  rw [← (inv.chunks kind).2]
  unfold IndexChunks.flatten
  exact List.mem_flatMap.mpr ⟨(k, p), (mem_toList _ k p).mpr part, member⟩

/-- Any map the root's stored authority selects gives each recorded chunk its held bytes. -/
theorem chunks_selected {root : SealedRoot} (inv : RootInv hash root) {A : AddressMap}
    (selected : AuthorityItems root (headValue root.layout.authority) A)
    {kind : IndexKind} {k : List KeyAtom} {p : IndexPart} {r : AnyRecordRef}
    (part : (root.chunks.get kind).parts[k]? = some p) (recorded : p.ref = some r) :
    root.data.observe (objectKey (.record r)) =
      .bytes (encodeRecord .indexChunk (chunkValue root.state.founder kind A p.items)) := by
  obtain ⟨-, -, -, -, held⟩ := inv.clean kind k p part r recorded
  have items : p.items.map (indexItemValue A) = p.items.map (indexItemValue root.data.address) :=
    List.map_congr_left fun item member =>
      item_selected inv selected (part_items inv part item member)
  rw [held]
  unfold chunkValue
  rw [items]

end Items

section Checkpoint

open FvapiSpec.StoreModel in
/-- The consuming crossing theorem (reviewer-28 F2-d): a checkpoint the seal emits for a crossed
kind is the view's recorded checkpoint; its read payload's source prefix matches under the root's
bindings, and at every map its source prefix selects, its chunk stream reads the covered index in
order under that same map. Premises = facts the G4 seal steps hold (`batch_seal_inv`,
`demand_seal_inv`) plus the actual crossing. -/
theorem checkpoint_selected (shape : FvapiSpec.Store.Formats.HashShape hash) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (inv : RootInv hash before) (valid : (toState state).Valid) (grown : Grows before.state state)
    (extended : FvapiProof.Store.N6Index.Extends before.state state)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (bound : IndexBound state candidate)
    (sealed : sealBatchChunks before.state.founder hash limits before state candidate
      now = .ok root)
    (kind : IndexKind)
    (crossed : Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    ∃ c checkpoint, (root.layout.views.get kind).checkpoint = some c ∧
      root.data.world.records c = some checkpoint ∧
      SourceMatches root checkpoint root.data.address ∧
      ∀ A, SourceMatches root checkpoint A → ChunkHistory root kind checkpoint A := by
  have callerValid := founder_token inv.valid
  obtain ⟨c, head, viewIs, directory, stored, checkpointRef, bytes, partsHeld, -, flattenIs⟩ :=
    sealBatchChunks_checkpoint sealed inv.chunks grown valid inv.clean keeps logical bound kind
      crossed
  obtain ⟨head', directory', value, decodes⟩ := sealBatchChunks_decodes sealed kind crossed
  rw [directory] at directory'
  have same : head = head' := Except.ok.inj directory'
  subst same
  have cleanRoot :=
    sealBatchChunks_clean sealed inv.chunks grown valid inv.clean keeps logical bound
  obtain ⟨stateIs, -, -⟩ := sealBatchChunks_root sealed
  have authority := seal_authority shape callerValid inv.spine inv.authority keeps logical
    inv.roots extended.1 sealed
  have rootValid : (toState root.state).Valid := by
    rw [stateIs]
    exact valid
  have cKind : c.kind = .indexCheckpoint := by
    rw [checkpointRef]
    rfl
  have record := records_of_held cKind bytes decodes
  obtain ⟨sourceAuthority, sourceOperation, chunksHead⟩ :=
    checkpoint_fields before.state.founder kind state root.layout.authority head
  have count : root.state.authority.toList.length = state.counters.operation := by
    rw [stateIs]
    exact (operation_count valid).symm
  have sourceFull : ∀ A, SourceMatches root
      (checkpointValue before.state.founder kind state root.layout.authority head) A ↔
        AuthorityItems root (headValue root.layout.authority) A := by
    intro A
    unfold SourceMatches AuthorityItems
    rw [sourceAuthority, sourceOperation, ← count, List.take_length]
  refine ⟨c, _, by rw [viewIs], record, (sourceFull _).mpr authority.items, ?_⟩
  intro A source
  have agree := authority_selected authority ((sourceFull A).mp source)
  have parts : ∀ e ∈ (root.chunks.get kind).parts.toList, ∃ r, e.2.ref = some r ∧
      r.kind = .indexChunk ∧ root.data.world.records r =
        some (chunkValue before.state.founder kind root.data.address e.2.items) := by
    intro e member
    obtain ⟨r, refIs, refEq, -, observed⟩ := partsHeld e member
    obtain ⟨-, -, ⟨v, chunkDecodes⟩, -, -⟩ :=
      cleanRoot kind e.1 e.2 ((mem_toList _ e.1 e.2).mp member) r refIs
    have rKind : r.kind = .indexChunk := by
      rw [refEq]
      rfl
    exact ⟨r, refIs, rKind, records_of_held rKind observed chunkDecodes⟩
  obtain ⟨headRead, itemsRead⟩ := chunk_reads (s := root.state) shape callerValid directory
    stored parts
  unfold ChunkHistory
  rw [chunksHead, sourceOperation, historyItems_of_head headRead, itemsRead]
  unfold IndexChunks.flatten at flattenIs
  rw [flattenIs, ← stateIs, restrict_full_index rootValid]
  congr 1
  apply List.map_congr_left
  intro item member
  apply itemValue_congr
  intro l inRefs
  exact (agree l (FvapiProof.Store.K2CleanStartup.named_root rootValid
    (FvapiProof.Store.K2CleanStartup.item_refs_named root.state kind
      ((FvapiProof.Store.K2Index.mem_index root.state kind item).mp member) inRefs))).symm

open FvapiSpec.StoreModel in
/-- `checkpoint_selected` for the shipped (sized) seal (reviewer-32 F7): the installed root =
the frozen root with the size cache set, which no conclusion reads. -/
theorem checkpoint_selected_sized (shape : FvapiSpec.Store.Formats.HashShape hash)
    {limits : Limits} {before root : SealedRoot} {state : State} {candidate : CandidateData}
    {now : Nat} (inv : RootInv hash before) (valid : (toState state).Valid)
    (grown : Grows before.state state)
    (extended : FvapiProof.Store.N6Index.Extends before.state state)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (bound : IndexBound state candidate)
    (sealed : sealBatchChunksSized before.state.founder hash limits before state candidate now =
      .ok root)
    (kind : IndexKind)
    (crossed : Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    ∃ c checkpoint, (root.layout.views.get kind).checkpoint = some c ∧
      root.data.world.records c = some checkpoint ∧
      SourceMatches root checkpoint root.data.address ∧
      ∀ A, SourceMatches root checkpoint A → ChunkHistory root kind checkpoint A := by
  rw [FvapiProof.Store.K2Sizes.sealBatchChunksSized_eq
    (fun k => FvapiProof.Store.K2Sizes.partSize_extend inv.clean inv.sizes k)] at sealed
  obtain ⟨frozenRoot, frozen, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sealed
  exact checkpoint_selected shape inv valid grown extended keeps logical bound frozen kind crossed

open FvapiSpec.StoreModel in
/-- `checkpoint_selected` for the shipped seal `sealBatchA3` (reviewer-39 F9): the installed root =
the sized root with the position sidecar set, which no conclusion reads. -/
theorem checkpoint_selected_a3 (shape : FvapiSpec.Store.Formats.HashShape hash)
    {limits : Limits} {before root : SealedRoot} {state : State} {candidate : CandidateData}
    {now : Nat} (inv : RootInv hash before) (valid : (toState state).Valid)
    (grown : Grows before.state state)
    (extended : FvapiProof.Store.N6Index.Extends before.state state)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (bound : IndexBound state candidate)
    (sealed : sealBatchA3 before.state.founder hash limits before state candidate now = .ok root)
    (kind : IndexKind)
    (crossed : Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    ∃ c checkpoint, (root.layout.views.get kind).checkpoint = some c ∧
      root.data.world.records c = some checkpoint ∧
      SourceMatches root checkpoint root.data.address ∧
      ∀ A, SourceMatches root checkpoint A → ChunkHistory root kind checkpoint A := by
  obtain ⟨sized, sizedRan, rfl⟩ := FvapiProof.Store.A3Seal.sealBatchA3_ok sealed
  exact checkpoint_selected_sized shape inv valid grown extended keeps logical bound sizedRan kind
    crossed

open FvapiSpec.StoreModel in
/-- `checkpoint_selected` for the shipped seal `sealBatchPoints`: the installed root = the A3 root
with the point sidecars set, which no conclusion reads. -/
theorem checkpoint_selected_points (shape : FvapiSpec.Store.Formats.HashShape hash)
    {limits : Limits} {before root : SealedRoot} {state : State} {candidate : CandidateData}
    {now : Nat} (inv : RootInv hash before) (valid : (toState state).Valid)
    (grown : Grows before.state state)
    (extended : FvapiProof.Store.N6Index.Extends before.state state)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (bound : IndexBound state candidate)
    (sealed : sealBatchPoints before.state.founder hash limits before state candidate
      now = .ok root)
    (kind : IndexKind)
    (crossed : Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    ∃ c checkpoint, (root.layout.views.get kind).checkpoint = some c ∧
      root.data.world.records c = some checkpoint ∧
      SourceMatches root checkpoint root.data.address ∧
      ∀ A, SourceMatches root checkpoint A → ChunkHistory root kind checkpoint A := by
  obtain ⟨a3, a3Ran, rfl⟩ := FvapiProof.Store.A2Points.sealBatchPoints_ok sealed
  exact checkpoint_selected_a3 shape inv valid grown extended keeps logical bound a3Ran kind crossed

end Checkpoint

#print axioms item_selected
#print axioms chunks_selected
#print axioms checkpoint_selected
#print axioms checkpoint_selected_sized
#print axioms checkpoint_selected_a3
#print axioms checkpoint_selected_points

end FvapiProof.Store.F2Consumers
