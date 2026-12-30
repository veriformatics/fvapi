import FvapiProof.Store.F2Chunks

open private Fvapi.Store.checkpointChunks Fvapi.Store.refreshKindChunks
  Fvapi.Store.refreshViewsChunks Fvapi.Store.refreshKind from FvapiRef.Store.Seal
open private Fvapi.Store.viewValue from Fvapi.Store.Seal
open private Fvapi.Store.Startup.reconstruct Fvapi.Store.Startup.history Fvapi.Store.Startup.view
  from FvapiRef.Store.Startup

/-! Store walks SW-K2, covered provenance (contract K6: each kind's exact covered stored partition;
reviewer-26 V1's covered companion): a view's recorded checkpoint stays the stored covered
partition. This part: the production history reader is monotone in the world and in a state
whose stream generations only grow; restricting a grown state to an old covered count keeps the
covered prefix's index; that index's item refs are roots of the covered authority prefix. -/
namespace FvapiProof.Store.K2Covered

open Fvapi.Store FvapiProof.Store.K2Clean FvapiProof.Store.K2Index FvapiProof.Store.LiveSeal
  FvapiProof.Store.F2History FvapiProof.Store.F2Seal

variable {hash : Fvapi.Store.Hash}

section Reader

theorem blockGeneration_mono {s s' : State} {w w' : World} {st : Stream} {b : Block}
    (records : ∀ r p, w.records r = some p → w'.records r = some p)
    (gens : ∀ pos g, expectedStreamGeneration s st pos = some g →
      expectedStreamGeneration s' st pos = some g)
    (ok : blockGeneration s w st b = true) : blockGeneration s' w' st b = true := by
  unfold blockGeneration at ok ⊢
  by_cases streamIs : b.stream ≠ st
  · simp [streamIs] at ok
  · cases found : w.records b.ref with
    | none => simp [streamIs, found] at ok
    | some payload =>
      have found' := records _ _ found
      simp only [streamIs, found, found', ↓reduceIte] at ok ⊢
      by_cases segment : b.ref.kind = .segment
      · simp only [segment, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at ok ⊢
        exact ⟨ok.1, fun offset member => gens _ _ (ok.2 offset member)⟩
      · simp only [segment, ↓reduceIte] at ok ⊢
        exact ok

theorem directoryAt_mono {w w' : World}
    (records : ∀ r p, w.records r = some p → w'.records r = some p)
    (locals : ∀ ref payload, w'.records ref = some payload → PayloadAdmissible ref.kind payload)
    {st : Stream} {reference : RecordRef .historyNode} {d : Directory}
    (found : directoryAt? 8 w st reference = some d) : directoryAt? 8 w' st reference = some d := by
  obtain ⟨refIs, streamIs, valid, -⟩ :=
    FvapiProof.Store.Formats.directory_at_sound 8 w st reference d found
  have reads := readsDirectory_mono records (readsDirectory_of_at w st 8 reference d found)
  have at' := directoryAt_of_reads locals valid reads
  rw [streamIs, refIs] at at'
  exact at'

/-- The production history reader keeps its answer in a grown world under a state whose stream
generations only grow. -/
theorem historyHead_mono {s s' : State} {w w' : World} {hv : Fvapi.Json.Value} {st : Stream}
    {h : Head} (records : ∀ r p, w.records r = some p → w'.records r = some p)
    (locals : ∀ ref payload, w'.records ref = some payload → PayloadAdmissible ref.kind payload)
    (gens : ∀ pos g, expectedStreamGeneration s st pos = some g →
      expectedStreamGeneration s' st pos = some g)
    (read : historyHead? s w hv st = some h) : historyHead? s' w' hv st = some h := by
  by_cases headLocal : HeadLocal hv
  case neg => simp [historyHead?, headLocal] at read
  by_cases zero : numberAt hv "count" = 0
  · have identity : (⟨st, 0, 0, none⟩ : Head) = h := by
      simpa [historyHead?, headLocal, zero] using read
    rw [← identity]
    simp [historyHead?, headLocal, zero]
  cases referenceAt : historyRef? (field hv "root") with
  | none => simp [historyHead?, headLocal, zero, referenceAt] at read
  | some reference =>
    cases directoryAt : directoryAt? 8 w st reference with
    | none => simp [historyHead?, headLocal, zero, referenceAt, directoryAt] at read
    | some directory =>
      have directoryAt' := directoryAt_mono records locals directoryAt
      have checks : rootDirectoryValid directory = true ∧
          (field hv "root" = refValue directory.ref.erase ∧
           numberAt hv "level" = directory.level ∧
           numberAt hv "count" = directory.range.count ∧
           numberAt hv "blocks" = directory.blocks) ∧
          directory.flatten.all (blockGeneration s w st) = true ∧
          (⟨st, directory.range.count, directory.blocks, some directory⟩ : Head) = h := by
        simpa only [historyHead?, headLocal, zero, not_true_eq_false, ite_false,
          referenceAt, directoryAt, bind, Option.bind, Option.ite_none_right_eq_some,
          Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, and_assoc] using read
      obtain ⟨rootValid, ⟨rootField, levelField, countField, blocksField⟩, generations,
        identity⟩ := checks
      have generations' : directory.flatten.all (blockGeneration s' w' st) = true :=
        List.all_eq_true.mpr fun b member =>
          blockGeneration_mono records gens (List.all_eq_true.mp generations b member)
      simpa only [historyHead?, headLocal, zero, not_true_eq_false, ite_false,
        referenceAt, directoryAt', bind, Option.bind, Option.ite_none_right_eq_some,
        Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, and_assoc] using
        ⟨rootValid, rootField, levelField, countField, blocksField, generations', identity⟩

theorem historyItems_mono {s s' : State} {w w' : World} {hv : Fvapi.Json.Value} {st : Stream}
    {items : List Fvapi.Json.Value}
    (records : ∀ r p, w.records r = some p → w'.records r = some p)
    (locals : ∀ ref payload, w'.records ref = some payload → PayloadAdmissible ref.kind payload)
    (gens : ∀ pos g, expectedStreamGeneration s st pos = some g →
      expectedStreamGeneration s' st pos = some g)
    (read : historyItems? s w hv st = some items) : historyItems? s' w' hv st = some items := by
  cases headIs : historyHead? s w hv st with
  | none => simp [historyItems?, headIs] at read
  | some h =>
    rw [historyItems_of_head headIs] at read
    rw [historyItems_of_head (historyHead_mono records locals gens headIs), ← read]
    congr 1
    rcases historyHead_facts headIs with empty | ⟨d, hIs, found, -, streamIs, -⟩
    · subst empty
      rfl
    · subst hIs
      have valid := (FvapiProof.Store.Formats.directory_at_sound 8 w st d.ref d found).2.2.1
      have stored := readsDirectory_blocks valid (readsDirectory_of_at w st 8 d.ref d found)
      rw [headItems_blocks, headItems_blocks]
      exact flatMap_items records (st := st) fun b member => by
        rw [← streamIs]
        exact stored b (by simpa using member)

end Reader

section Restrict

/-- A list whose suffix maps (uniquely) outside the selected refs filters to its prefix's filter. -/
theorem filter_prefix {α : Type} (ref : α → FvapiSpec.Store.LogicalRef) {xs t : List α}
    {selected : List FvapiSpec.Store.LogicalRef}
    (inPrefix : ∀ l ∈ selected, l ∈ t.map ref → l ∈ xs.map ref)
    (unique : (xs.map ref ++ t.map ref).Nodup) :
    (xs ++ t).filter (fun y => selected.contains (ref y)) =
      xs.filter (fun y => selected.contains (ref y)) := by
  rw [List.filter_append]
  have none : t.filter (fun y => selected.contains (ref y)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y member contains
    have inT : ref y ∈ t.map ref := List.mem_map_of_mem member
    have inXs := inPrefix _ (List.elem_iff.mp contains) inT
    exact (List.nodup_append.mp unique).2.2 _ inXs _ inT rfl
  rw [none, List.append_nil]

/-- Restricting a grown spec state (authority + entries, origins, revisions extended) to a count
within the old authority selects the same entries, origins and revisions (`AuthorityExact`: each
family's records = its authority roots in order, all roots distinct). -/
theorem restrict_families_extend {S S' : FvapiSpec.Store.State}
    (auth : FvapiSpec.Store.AuthorityExact S) (auth' : FvapiSpec.Store.AuthorityExact S')
    (pre : S.authority <+: S'.authority) (entries : S.entries <+: S'.entries)
    (origins : S.origins <+: S'.origins) (rows : S.revisions <+: S'.revisions) {c : Nat}
    (le : c ≤ S.authority.length) :
    (FvapiSpec.Store.restrict S' c).entries = (FvapiSpec.Store.restrict S c).entries ∧
      (FvapiSpec.Store.restrict S' c).origins = (FvapiSpec.Store.restrict S c).origins ∧
      (FvapiSpec.Store.restrict S' c).revisions = (FvapiSpec.Store.restrict S c).revisions := by
  have rootsEq : FvapiSpec.Store.selectedRoots S' c = FvapiSpec.Store.selectedRoots S c := by
    obtain ⟨t, ht⟩ := pre
    unfold FvapiSpec.Store.selectedRoots
    rw [← ht, List.take_append_of_le_length le]
  have inAuthority : ∀ l ∈ FvapiSpec.Store.selectedRoots S c,
      l ∈ S.authority.flatMap FvapiSpec.Store.Event.roots := by
    intro l member
    unfold FvapiSpec.Store.selectedRoots at member
    obtain ⟨e, eIn, lIn⟩ := List.mem_flatMap.mp member
    exact List.mem_flatMap.mpr ⟨e, List.mem_of_mem_take eIn, lIn⟩
  have nodup' := auth'.2.1
  simp only [FvapiSpec.Store.restrict, rootsEq]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := entries
    rw [← ht]
    apply filter_prefix (fun (e : FvapiSpec.Store.Entry) =>
      FvapiSpec.Store.LogicalRef.entry e.identity)
    · intro l inSelected inT
      rw [← FvapiProof.Store.Model.authorityEntryReferences S auth]
      refine List.mem_filter.mpr ⟨inAuthority l inSelected, ?_⟩
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp inT
      rfl
    · rw [← List.map_append, ht, ← FvapiProof.Store.Model.authorityEntryReferences S' auth']
      exact nodup'.sublist List.filter_sublist
  · obtain ⟨t, ht⟩ := origins
    rw [← ht]
    apply filter_prefix (fun (o : FvapiSpec.Store.Origin) =>
      FvapiSpec.Store.LogicalRef.origin o.caller o.id)
    · intro l inSelected inT
      rw [← FvapiProof.Store.Model.authorityOriginReferences S auth]
      refine List.mem_filter.mpr ⟨inAuthority l inSelected, ?_⟩
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp inT
      rfl
    · rw [← List.map_append, ht, ← FvapiProof.Store.Model.authorityOriginReferences S' auth']
      exact nodup'.sublist List.filter_sublist
  · obtain ⟨t, ht⟩ := rows
    rw [← ht]
    apply filter_prefix (fun (r : FvapiSpec.Store.Row) =>
      FvapiSpec.Store.LogicalRef.row r.caller r.id r.revision)
    · intro l inSelected inT
      rw [← FvapiProof.Store.Model.authorityRowReferences S auth]
      refine List.mem_filter.mpr ⟨inAuthority l inSelected, ?_⟩
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp inT
      rfl
    · rw [← List.map_append, ht, ← FvapiProof.Store.Model.authorityRowReferences S' auth']
      exact nodup'.sublist List.filter_sublist

/-- `index` reads a state's entries, origins and revisions alone. -/
theorem index_congr {x y : State} (e : x.entries = y.entries) (o : x.origins = y.origins)
    (r : x.revisions = y.revisions) (kind : IndexKind) : index x kind = index y kind := by
  have current : rowIsCurrent x = rowIsCurrent y := by
    funext row
    simp only [rowIsCurrent, r]
  cases kind <;>
    simp only [index, indexCandidates, currentRows, latestEntryRevision, current, e, o, r]

open FvapiSpec.StoreModel in
/-- The covered prefix's index of a grown valid state = that of the old one (same authority
prefix, extended entries, revisions + origins). -/
theorem restrict_index_extend {s s' : State} (valid : (toState s).Valid)
    (valid' : (toState s').Valid) (grown : Grows s s')
    (extended : s.authority.toList <+: s'.authority.toList) {c : Nat}
    (le : c ≤ s.authority.toList.length) (kind : IndexKind) :
    index (restrict s' c) kind = index (restrict s c) kind := by
  obtain ⟨entries, origins, rows⟩ := restrict_families_extend valid.2.2.1 valid'.2.2.1
    (by simpa only [toState, chron_eq] using extended.map toEvent)
    (by simpa only [toState, chron_eq] using grown.entries.map toEntry)
    (by simpa only [toState, chron_eq] using grown.origins.map toOrigin)
    (by simpa only [toState, chron_eq] using grown.revisions.map toRow)
    (by simpa only [toState, chron_eq, List.length_map] using le)
  rw [← FvapiProof.Store.Model.restrictExact, ← FvapiProof.Store.Model.restrictExact]
    at entries origins rows
  apply index_congr
  · apply FvapiProof.Store.Hist.ext_toList
    have back := congrArg (List.map fromEntry) entries
    simpa only [toState, chron_eq, List.map_map, Function.comp_def, entryRoundTrip,
      List.map_id'] using back
  · apply FvapiProof.Store.Hist.ext_toList
    have back := congrArg (List.map fromOrigin) origins
    simpa only [toState, chron_eq, List.map_map, Function.comp_def, originRoundTrip,
      List.map_id'] using back
  · apply FvapiProof.Store.Hist.ext_toList
    have back := congrArg (List.map fromRow) rows
    simpa only [toState, chron_eq, List.map_map, Function.comp_def, rowRoundTrip,
      List.map_id'] using back

/-- Every ref of an item of the covered prefix's index is a root of the covered authority
prefix (`restrict` keeps exactly the records those roots name). -/
theorem restrict_item_roots {s : State} {c : Nat} {kind : IndexKind} {item : IndexItem}
    (member : item ∈ index (restrict s c) kind) {l : LogicalRef} (inRefs : l ∈ itemRefs item) :
    l ∈ (s.authority.toList.take c).flatMap Event.roots := by
  have named := FvapiProof.Store.K2CleanStartup.item_refs_named (restrict s c) kind
    ((FvapiProof.Store.K2Index.mem_index (restrict s c) kind item).mp member) inRefs
  have selected : (selectedRoots s c).contains l = true := by
    rcases named with ⟨e, eIn, rfl⟩ | ⟨r, rIn, rfl⟩ | ⟨o, oIn, rfl⟩
    · simp only [restrict, FvapiProof.Store.Hist.toList_keep, List.mem_filter] at eIn
      exact eIn.2
    · simp only [restrict, FvapiProof.Store.Hist.toList_keep, List.mem_filter] at rIn
      exact rIn.2
    · simp only [restrict, FvapiProof.Store.Hist.toList_keep, List.mem_filter] at oIn
      exact oIn.2
  unfold selectedRoots at selected
  rw [FvapiProof.Store.Hist.flatMap_eq, FvapiProof.Store.Hist.toList_keepPrefix] at selected
  exact List.elem_iff.mp selected

end Restrict

section Views

/-- A quiet kind's refreshed view keeps its checkpoint + covered count (only the tail runs on). -/
theorem refreshKind_quiet_view {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {freshCount freshBytes : Nat}
    {next : CandidateData × IndexView}
    (quiet : ¬ FvapiProof.Store.K2Seal.Crosses limits view freshCount freshBytes)
    (ran : Fvapi.Store.refreshKind founder hash limits state authority data kind view freshCount
      freshBytes = .ok next) :
    next.2.checkpoint = view.checkpoint ∧ next.2.covered = view.covered := by
  unfold Fvapi.Store.refreshKind at ran
  by_cases early : state.counters.operation < view.covered
  · simp only [early, ↓reduceIte, reduceCtorEq] at ran
  · have still : ¬ (limits.tailOperations < (runningTail view freshCount freshBytes).1 ∨
        limits.tailBytes < (runningTail view freshCount freshBytes).2) := quiet
    simp only [early, still, ↓reduceIte, Except.ok.injEq] at ran
    subst ran
    exact ⟨rfl, rfl⟩

/-- The shipped seal keeps a quiet kind's checkpoint + covered count (reviewer-31 D2: which
checkpoint persists, not only that some checkpoint does). -/
theorem sealBatchChunks_quietView {founder : String} {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root)
    (kind : IndexKind)
    (quiet : ¬ FvapiProof.Store.K2Seal.Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    (root.layout.views.get kind).checkpoint = (before.layout.views.get kind).checkpoint ∧
      (root.layout.views.get kind).covered = (before.layout.views.get kind).covered := by
  obtain ⟨d4, authority, views, side, d5, -, refreshed, -, -, viewsIs, -, -⟩ :=
    sealBatchChunks_steps sealed
  rw [FvapiProof.Store.K2Seal.refreshViewsChunks_fold] at refreshed
  obtain ⟨mid, out, -, outAt, -, viewAt, -⟩ :=
    fold_at (k := kind) indexKinds _ _ indexKinds_nodup
      (FvapiProof.Store.TierB.mem_indexKinds kind) refreshed
  rw [FvapiProof.Store.K2Seal.refreshKindChunks_quiet quiet] at outAt
  obtain ⟨next, kindAt, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok outAt
  rw [viewsIs, viewAt]
  exact refreshKind_quiet_view quiet kindAt

/-- A crossing's directory blocks hold as many short (< 512 items) blocks as the parts do. -/
theorem blocksOf_short (kind : IndexKind) :
    ∀ (n : Nat) (ps : List (List KeyAtom × IndexPart)),
      ((blocksOf kind n ps).filter fun b => b.range.count < 512).length =
        (ps.filter fun e => e.2.items.length < 512).length
  | _, [] => rfl
  | n, (k, p) :: rest => by
    have ih := blocksOf_short kind (n + p.items.length) rest
    by_cases short : p.items.length < 512 <;> simp [blocksOf, short, ih]

end Views

section Stored

open FvapiProof.Store.F2Consumers

/-- A stored view as `Startup.view` reads it: covered count, tail count + bytes, and the
checkpoint member's typed reference (absent ↔ no checkpoint). -/
def ViewDecodes (value : Fvapi.Json.Value) (view : IndexView) : Prop :=
  numberAt value "covered_operation" = view.covered ∧
    numberAt value "tail_count" = view.tailCount ∧
    numberAt value "tail_bytes" = view.tailBytes ∧
    match view.checkpoint with
    | none => member value "checkpoint" = none
    | some c => ∃ r, member value "checkpoint" = some r ∧ objectRefOf r = some (.record c)

/-- `view`'s checkpoint arm at `root`: no checkpoint and nothing covered, or a stored
index-checkpoint record of the kind whose source operation = the covered count, whose source
authority head reads the covered authority prefix and whose chunk head reads the covered prefix's
`index`, both under the root's own state, world and bindings, the directory that chunk head selects
holding at most one block of fewer than 512 items (spec `ViewRepresentation`'s checkpoint arm). -/
def CheckpointStored (root : SealedRoot) (kind : IndexKind) (view : IndexView) : Prop :=
  (view.checkpoint = none ∧ view.covered = 0) ∨
  ∃ c checkpoint, view.checkpoint = some c ∧ c.kind = .indexCheckpoint ∧
    root.data.world.records c = some checkpoint ∧ textAt checkpoint "index" = indexName kind ∧
    numberAt (field checkpoint "source") "operation" = view.covered ∧
    SourceMatches root checkpoint root.data.address ∧
    ChunkHistory root kind checkpoint root.data.address ∧
    ∀ h d, historyHead? root.state root.data.world (field checkpoint "chunks")
        (.checkpoint kind) = some h → h.root = some d →
      (d.flatten.filter fun b => b.range.count < 512).length ≤ 1

/-- SW-K2 covered provenance (contract K6; reviewer-26 V1's covered companion; reviewer-31 F1):
the generation at `root.reference` stores this kind's view as the cached one (read as
`Startup.view` reads it), and that view's checkpoint is the stored covered partition. The tail
facts stay in `RootInv.tails`. -/
def ViewStored (root : SealedRoot) (kind : IndexKind) : Prop :=
  (∃ g, root.data.world.records root.reference = some g ∧
    ViewDecodes (field (field g "views") (indexName kind)) (root.layout.views.get kind)) ∧
  CheckpointStored root kind (root.layout.views.get kind)

theorem viewValue_decodes (v : IndexView) : ViewDecodes (Fvapi.Store.viewValue v) v := by
  unfold ViewDecodes Fvapi.Store.viewValue
  cases checkIs : v.checkpoint with
  | none =>
    simp [numberAt, FvapiProof.Store.StartupProject.member_object, optionalValue]
  | some c =>
    simp [numberAt, FvapiProof.Store.StartupProject.member_object, optionalValue,
      FvapiProof.Store.Formats.object_ref_value]

theorem generation_views (founder : String) (state : State) (layout : RootLayout)
    (previous : Option AnyRecordRef) (now : Nat) (kind : IndexKind) :
    field (field (Fvapi.Store.generationValue founder state layout previous now) "views")
      (indexName kind) = Fvapi.Store.viewValue (layout.views.get kind) := by
  unfold Fvapi.Store.generationValue
  cases previous <;> cases kind <;>
    simp [field, optionalValue, FvapiProof.Store.StartupProject.member_object, indexKinds,
      indexName]

/-- The shipped seal's generation stores every kind's cached view. -/
theorem seal_selected (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (spine : FvapiProof.Store.N4Spine.SpineInv hash before) (keeps : Keeps before.data candidate)
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    ∃ g, root.data.world.records root.reference = some g ∧ ∀ kind,
      ViewDecodes (field (field g "views") (indexName kind)) (root.layout.views.get kind) := by
  obtain ⟨_, _, -, -, -, put, -⟩ := sealBatchChunks_authority shape callerValid spine keeps sealed
  obtain ⟨-, genAt⟩ := FvapiProof.Store.F2Authority.putRecord_reads put
  refine ⟨_, genAt, fun kind => ?_⟩
  rw [generation_views]
  exact viewValue_decodes _

/-- Genesis: the generation stores every (empty) view; nothing is covered. -/
theorem genesis_covered {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder hash store now = .ok root) (kind : IndexKind) :
    ViewStored root kind := by
  unfold sealGenesisLive at sealed
  have put := finishLive_put sealed
  obtain ⟨-, layoutIs, -, -, -⟩ := FvapiProof.Store.N4Spine.finishLive_spec sealed
  obtain ⟨-, genAt⟩ := FvapiProof.Store.F2Authority.putRecord_reads put
  refine ⟨⟨_, genAt, ?_⟩, .inl ⟨?_, ?_⟩⟩
  · rw [generation_views, layoutIs]
    exact viewValue_decodes _
  · rw [layoutIs]
    cases kind <;> rfl
  · rw [layoutIs]
    cases kind <;> rfl

theorem checkpointStored_congr {root : SealedRoot} {kind : IndexKind} {v w : IndexView}
    (checkpointIs : v.checkpoint = w.checkpoint) (coveredIs : v.covered = w.covered)
    (stored : CheckpointStored root kind v) : CheckpointStored root kind w := by
  unfold CheckpointStored at stored ⊢
  rw [← checkpointIs, ← coveredIs]
  exact stored

/-- The authority stream's generation stamps only grow along an authority prefix. -/
theorem authority_gens {s s' : State} (extended : s.authority.toList <+: s'.authority.toList) :
    ∀ pos g, expectedStreamGeneration s .authority pos = some g →
      expectedStreamGeneration s' .authority pos = some g := by
  intro pos g found
  unfold expectedStreamGeneration at found ⊢
  by_cases zero : pos = 0
  · simp [zero] at found
  · simp only [zero, ↓reduceIte, FvapiProof.Store.Hist.getElem?_eq] at found ⊢
    obtain ⟨t, ht⟩ := extended
    cases atIs : s.authority.toList[pos - 1]? with
    | none =>
      rw [atIs] at found
      cases found
    | some e =>
      obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp atIs
      rw [← ht, List.getElem?_append_left lt]
      exact found

/-- A checkpoint stream carries no stamp to check (`expectedStreamGeneration` = none). -/
theorem checkpoint_gens {s s' : State} {kind : IndexKind} :
    ∀ pos g, expectedStreamGeneration s (.checkpoint kind) pos = some g →
      expectedStreamGeneration s' (.checkpoint kind) pos = some g := by
  intro pos g found
  unfold expectedStreamGeneration at found
  split at found <;> cases found

/-- A quiet kind's retained checkpoint stays the stored covered partition at the new root: the
record and both reads persist (world grown; the covered authority prefix, its generation stamps
and its index kept; the covered roots' bindings kept). -/
theorem quiet_checkpoint {before root : SealedRoot} {kind : IndexKind} {view : IndexView}
    (old : CheckpointStored before kind view)
    (le : view.covered ≤ before.state.authority.toList.length)
    (validBefore : (FvapiSpec.StoreModel.toState before.state).Valid)
    (valid : (FvapiSpec.StoreModel.toState root.state).Valid)
    (grown : Grows before.state root.state)
    (extended : before.state.authority.toList <+: root.state.authority.toList)
    (keeps : Keeps before.data root.data) (logical : LogicalKeeps before.data root.data)
    (bound : ∀ l ∈ before.state.authority.flatMap Event.roots, BoundIn before.data l) :
    CheckpointStored root kind view := by
  rcases old with empty | ⟨c, checkpoint, viewIs, cKind, recordAt, indexAt, sourceOp, source,
    chunks, occupancy⟩
  · exact .inl empty
  have records : ∀ r p, before.data.world.records r = some p →
      root.data.world.records r = some p := fun _ _ found => keeps_records keeps found
  have locals := world_admissible root.data
  have boundList : ∀ l ∈ before.state.authority.toList.flatMap Event.roots,
      BoundIn before.data l := by
    intro l member
    exact bound l (by rw [FvapiProof.Store.Hist.flatMap_eq]; exact member)
  have takeIs : root.state.authority.toList.take view.covered =
      before.state.authority.toList.take view.covered := by
    obtain ⟨t, ht⟩ := extended
    rw [← ht, List.take_append_of_le_length le]
  refine .inr ⟨c, checkpoint, viewIs, cKind, records _ _ recordAt, indexAt, sourceOp, ?_, ?_, ?_⟩
  · unfold SourceMatches at source ⊢
    rw [historyItems_mono records locals (authority_gens extended) source, sourceOp, takeIs]
    congr 1
    apply List.map_congr_left
    intro e member
    exact (FvapiProof.Store.F2Authority.eventValue_keeps logical fun l inRoots => boundList l
      (List.mem_flatMap.mpr ⟨e, List.mem_of_mem_take member, inRoots⟩)).symm
  · unfold ChunkHistory at chunks ⊢
    rw [historyItems_mono records locals checkpoint_gens chunks, sourceOp,
      restrict_index_extend validBefore valid grown extended le kind]
    congr 1
    apply List.map_congr_left
    intro item member
    apply itemValue_congr
    intro l inRefs
    have inPrefix := restrict_item_roots member inRefs
    exact (FvapiProof.Store.F2Authority.address_keeps logical (boundList l (by
      obtain ⟨e, eIn, lIn⟩ := List.mem_flatMap.mp inPrefix
      exact List.mem_flatMap.mpr ⟨e, List.mem_of_mem_take eIn, lIn⟩))).symm
  · intro h d read rootIs
    cases headIs : historyHead? before.state before.data.world (field checkpoint "chunks")
        (.checkpoint kind) with
    | none => simp [ChunkHistory, historyItems?, headIs] at chunks
    | some h₀ =>
      have again := historyHead_mono (s' := root.state) records locals checkpoint_gens headIs
      rw [read] at again
      have same : h = h₀ := Option.some.inj again
      subst same
      exact occupancy h d headIs rootIs

/-- A crossing's built checkpoint directory flattens to the parts' blocks. -/
theorem checkpoint_flat (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {kind : IndexKind}
    {ps : List (List KeyAtom × IndexPart)} {head : Head}
    (built : buildDirectory founder hash (.checkpoint kind) (blocksOf kind 0 ps) = .ok head) :
    ∀ d, head.root = some d → d.flatten = blocksOf kind 0 ps := by
  have emptyValid : (⟨.checkpoint kind, 0, 0, none⟩ : Head).Valid :=
    ⟨trivial, .inl ⟨rfl, rfl, rfl⟩⟩
  rw [FvapiProof.Store.K2Directory.buildDirectory_eq shape founder callerValid (.checkpoint kind)
    trivial] at built
  have relation := appendDirectory_rel shape callerValid emptyValid built
  have flat : head.root.toList.flatMap Directory.flatten = blocksOf kind 0 ps := by
    simpa using relation.2.2.2.1.symm
  intro d rootIs
  rw [← flat, rootIs]
  simp

open FvapiProof.Store.K2Tree in
/-- A crossed kind's emitted checkpoint is the stored covered partition (`checkpoint_selected`'s
reading at the root's own map) and its directory holds at most one short block (the parts'
`Shape`). Premises = facts `batch_seal_inv` / `demand_seal_inv` hold + the actual crossing. -/
theorem cross_checkpoint (shape : FvapiSpec.Store.Formats.HashShape hash) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (validBefore : (FvapiSpec.StoreModel.toState before.state).Valid)
    (valid : (FvapiSpec.StoreModel.toState state).Valid) (grown : Grows before.state state)
    (extended : before.state.authority.toList <+: state.authority.toList)
    (exact : FvapiProof.Store.K2Seal.ChunksExact before.chunks before.state)
    (clean : CleanRefs before.state.founder hash before.chunks before.data)
    (spine : FvapiProof.Store.N4Spine.SpineInv hash before)
    (authority : FvapiProof.Store.F2Authority.AuthorityStored before)
    (bound : ∀ l ∈ before.state.authority.flatMap Event.roots, BoundIn before.data l)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (indexBound : IndexBound state candidate)
    (sealed : sealBatchChunks before.state.founder hash limits before state candidate
      now = .ok root)
    (kind : IndexKind)
    (crossed : FvapiProof.Store.K2Seal.Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    CheckpointStored root kind (root.layout.views.get kind) := by
  have callerValid := FvapiProof.Store.G4Step.founder_token validBefore
  obtain ⟨c, head, viewIs, directory, stored, checkpointRef, bytes, partsHeld, shapeIs,
    flattenIs⟩ := sealBatchChunks_checkpoint sealed exact grown valid clean keeps logical
      indexBound kind crossed
  obtain ⟨head', directory', value, decodes⟩ := sealBatchChunks_decodes sealed kind crossed
  rw [directory] at directory'
  have same : head = head' := Except.ok.inj directory'
  subst same
  have cleanRoot := sealBatchChunks_clean sealed exact grown valid clean keeps logical indexBound
  obtain ⟨stateIs, -, -⟩ := FvapiProof.Store.G4Step.sealBatchChunks_root sealed
  have authorityRoot :=
    seal_authority shape callerValid spine authority keeps logical bound extended sealed
  have rootValid : (FvapiSpec.StoreModel.toState root.state).Valid := by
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
    exact (FvapiProof.Store.G4Step.operation_count valid).symm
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
  have flat := checkpoint_flat shape callerValid directory
  refine .inr ⟨c, _, by rw [viewIs], cKind, record, ?_, ?_, ?_, ?_, ?_⟩
  · simp [checkpointValue, textAt, FvapiProof.Store.StartupProject.member_object]
  · simp only [sourceOperation, viewIs]
  · unfold SourceMatches
    rw [sourceAuthority, sourceOperation, ← count, List.take_length]
    exact authorityRoot.items
  · unfold ChunkHistory
    rw [chunksHead, sourceOperation, historyItems_of_head headRead, itemsRead]
    unfold IndexChunks.flatten at flattenIs
    rw [flattenIs, ← stateIs, restrict_full_index rootValid]
  · intro h d read rootIs
    rw [chunksHead, headRead] at read
    have same : head = h := Option.some.inj read
    subst same
    rw [flat d rootIs, blocksOf_short]
    exact shapeIs.occupancy

/-- Every shipped seal: the generation stores each cached view; a crossed kind's emitted
checkpoint and a quiet kind's retained checkpoint are the stored covered partition (reviewer-31 G2:
the quiet kind keeps its checkpoint + covered count, `sealBatchChunks_quietView`). Premises = facts
`batch_seal_inv` / `demand_seal_inv` hold (old root's invariant parts, the prepared batch's growth
and the shipped seal). -/
theorem seal_covered (shape : FvapiSpec.Store.Formats.HashShape hash) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (stored : ∀ kind, ViewStored before kind)
    (tails : ∀ kind, FvapiProof.Store.TierB.TailExact (eventValue before.data.address)
      before.state (before.layout.views.get kind))
    (validBefore : (FvapiSpec.StoreModel.toState before.state).Valid)
    (valid : (FvapiSpec.StoreModel.toState state).Valid) (grown : Grows before.state state)
    (extended : before.state.authority.toList <+: state.authority.toList)
    (exact : FvapiProof.Store.K2Seal.ChunksExact before.chunks before.state)
    (clean : CleanRefs before.state.founder hash before.chunks before.data)
    (spine : FvapiProof.Store.N4Spine.SpineInv hash before)
    (authority : FvapiProof.Store.F2Authority.AuthorityStored before)
    (bound : ∀ l ∈ before.state.authority.flatMap Event.roots, BoundIn before.data l)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (indexBound : IndexBound state candidate)
    (sealed : sealBatchChunks before.state.founder hash limits before state candidate
      now = .ok root)
    (kind : IndexKind) : ViewStored root kind := by
  have callerValid := FvapiProof.Store.G4Step.founder_token validBefore
  obtain ⟨g, genAt, decodes⟩ := seal_selected shape callerValid spine keeps sealed
  refine ⟨⟨g, genAt, decodes kind⟩, ?_⟩
  by_cases crossed : FvapiProof.Store.K2Seal.Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))
  · exact cross_checkpoint shape validBefore valid grown extended exact clean spine authority
      bound keeps logical indexBound sealed kind crossed
  · obtain ⟨checkpointIs, coveredIs⟩ := sealBatchChunks_quietView sealed kind crossed
    obtain ⟨stateIs, -, grownRoot⟩ := FvapiProof.Store.G4Step.sealBatchChunks_root sealed
    have le : (before.layout.views.get kind).covered ≤ before.state.authority.toList.length := by
      rw [← FvapiProof.Store.G4Step.operation_count validBefore]
      exact (tails kind).1
    have kept := quiet_checkpoint (stored kind).2 le validBefore (by rw [stateIs]; exact valid)
      (by rw [stateIs]; exact grown) (by rw [stateIs]; exact extended)
      (keeps_trans keeps grownRoot.1)
      (logicalKeeps_trans logical (logicalKeeps_of_same grownRoot.2)) bound
    exact checkpointStored_congr checkpointIs.symm coveredIs.symm kept

theorem record_facts {world : World} {value : Fvapi.Json.Value} {kind : Kind}
    {ref : AnyRecordRef} {payload : Fvapi.Json.Value}
    (ran : Fvapi.Store.Startup.record world value kind = .ok (ref, payload)) :
    objectRefOf value = some (.record ref) ∧ ref.kind = kind ∧
      world.records ref = some payload := by
  unfold Fvapi.Store.Startup.record at ran
  cases refAt : objectRefOf value with
  | none => simp [refAt, Fvapi.Store.Startup.graph] at ran
  | some obj =>
    cases obj with
    | blob b => simp [refAt, Fvapi.Store.Startup.graph] at ran
    | record r =>
      by_cases kindIs : r.kind = kind
      · cases found : world.records r with
        | none =>
          simp [refAt, kindIs, found, Fvapi.Store.Startup.required, Fvapi.Store.Startup.graph,
            bind, Except.bind] at ran
        | some p =>
          simp [refAt, kindIs, found, Fvapi.Store.Startup.required, bind, Except.bind, pure,
            Except.pure] at ran
          obtain ⟨rfl, rfl⟩ := ran
          exact ⟨rfl, kindIs, found⟩
      · simp [refAt, kindIs, Fvapi.Store.Startup.graph] at ran

/-- The startup occupancy check bounds the directory the chunk head selects. -/
theorem chunkOccupancy_head {s : State} {w : World} {hv : Fvapi.Json.Value} {kind : IndexKind}
    (ok : Fvapi.Store.Startup.chunkOccupancy w hv kind = .ok ()) {h : Head} {d : Directory}
    (read : historyHead? s w hv (.checkpoint kind) = some h) (rootIs : h.root = some d) :
    (d.flatten.filter fun b => b.range.count < 512).length ≤ 1 := by
  by_cases headLocal : HeadLocal hv
  case neg => simp [historyHead?, headLocal] at read
  by_cases zero : numberAt hv "count" = 0
  · have identity : (⟨.checkpoint kind, 0, 0, none⟩ : Head) = h := by
      simpa [historyHead?, headLocal, zero] using read
    rw [← identity] at rootIs
    cases rootIs
  cases referenceAt : historyRef? (field hv "root") with
  | none => simp [historyHead?, headLocal, zero, referenceAt] at read
  | some reference =>
    cases directoryAt : directoryAt? 8 w (.checkpoint kind) reference with
    | none => simp [historyHead?, headLocal, zero, referenceAt, directoryAt] at read
    | some directory =>
      have checks : rootDirectoryValid directory = true ∧
          (field hv "root" = refValue directory.ref.erase ∧
           numberAt hv "level" = directory.level ∧
           numberAt hv "count" = directory.range.count ∧
           numberAt hv "blocks" = directory.blocks) ∧
          directory.flatten.all (blockGeneration s w (.checkpoint kind)) = true ∧
          (⟨.checkpoint kind, directory.range.count, directory.blocks, some directory⟩ : Head) =
            h := by
        simpa only [historyHead?, headLocal, zero, not_true_eq_false, ite_false,
          referenceAt, directoryAt, bind, Option.bind, Option.ite_none_right_eq_some,
          Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, and_assoc] using read
      obtain ⟨-, -, -, identity⟩ := checks
      rw [← identity] at rootIs
      have same : directory = d := Option.some.inj rootIs
      subst same
      unfold Fvapi.Store.Startup.chunkOccupancy at ok
      simp only [zero, ↓reduceIte, referenceAt, directoryAt, Fvapi.Store.Startup.required,
        bind, Except.bind] at ok
      split at ok
      · assumption
      · simp [Fvapi.Store.Startup.graph] at ok

/-- What a successful startup `view` check certifies about the stored view `value` it returns:
its fields decode to the view, and the view's checkpoint reads back under `state`, `world` and
`data`'s bindings (`Startup.lean` view). -/
theorem view_check_facts {limits : Limits} {s : State} {data : CandidateData} {world : World}
    {kind : IndexKind} {value : Fvapi.Json.Value} {v : IndexView}
    (ran : Fvapi.Store.Startup.view limits s data world kind value = .ok v) :
    ViewDecodes value v ∧ ((v.checkpoint = none ∧ v.covered = 0) ∨
      ∃ c checkpoint, v.checkpoint = some c ∧ c.kind = .indexCheckpoint ∧
        world.records c = some checkpoint ∧ textAt checkpoint "index" = indexName kind ∧
        numberAt (field checkpoint "source") "operation" = v.covered ∧
        historyItems? s world (field (field checkpoint "source") "authority") .authority =
          some ((s.authority.toList.take v.covered).map (eventValue data.address)) ∧
        historyItems? s world (field checkpoint "chunks") (.checkpoint kind) =
          some ((index (restrict s v.covered) kind).map (indexItemValue data.address)) ∧
        ∀ h d, historyHead? s world (field checkpoint "chunks") (.checkpoint kind) = some h →
          h.root = some d → (d.flatten.filter fun b => b.range.count < 512).length ≤ 1) := by
  unfold Fvapi.Store.Startup.view at ran
  obtain ⟨-, ran⟩ := FvapiProof.Store.StartupSound.guard_ok ran
  cases checkpointAt : member value "checkpoint" with
  | none =>
    simp only [checkpointAt] at ran
    split at ran
    · rename_i zero
      simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact ⟨⟨rfl, rfl, rfl, checkpointAt⟩, .inl ⟨rfl, zero⟩⟩
    · simp [Fvapi.Store.Startup.graph] at ran
  | some reference =>
    simp only [checkpointAt] at ran
    obtain ⟨⟨ref, checkpoint⟩, recordAt, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
    obtain ⟨guard, ran⟩ := FvapiProof.Store.StartupSound.guard_ok ran
    obtain ⟨sourceHead, sourceAt, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
    obtain ⟨chunkHead, chunksAt, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
    obtain ⟨⟨⟩, occupancyAt, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    obtain ⟨refOf, refKind, found⟩ := record_facts recordAt
    obtain ⟨indexIs, operationIs⟩ := not_or.mp guard
    obtain ⟨sourceRead, sourceItems⟩ := FvapiProof.Store.F2Startup.history_ok sourceAt
    obtain ⟨chunksRead, chunksItems⟩ := FvapiProof.Store.F2Startup.history_ok chunksAt
    refine ⟨⟨rfl, rfl, rfl, ⟨reference, checkpointAt, refOf⟩⟩, .inr ⟨ref, checkpoint, rfl,
      refKind, found, Decidable.of_not_not indexIs, Decidable.of_not_not operationIs, ?_, ?_,
      fun h d read rootIs => chunkOccupancy_head occupancyAt read rootIs⟩⟩
    · rw [historyItems_of_head sourceRead, sourceItems, FvapiProof.Store.Hist.take_eq]
    · rw [historyItems_of_head chunksRead, chunksItems]

/-- A startup-checked stored view at the root's own state, data and world is `ViewStored`. -/
theorem view_stored_of_check {root : SealedRoot} {limits : Limits} {kind : IndexKind}
    {g : Fvapi.Json.Value} (genAt : root.data.world.records root.reference = some g)
    (check : Fvapi.Store.Startup.view limits root.state root.data root.data.world kind
      (field (field g "views") (indexName kind)) = .ok (root.layout.views.get kind)) :
    ViewStored root kind := by
  obtain ⟨decodes, arm⟩ := view_check_facts check
  refine ⟨⟨g, genAt, decodes⟩, ?_⟩
  rcases arm with empty | ⟨c, checkpoint, viewIs, cKind, found, indexIs, operationIs, sourceRead,
    chunksRead, occupancy⟩
  · exact .inl empty
  · refine .inr ⟨c, checkpoint, viewIs, cKind, found, indexIs, operationIs, ?_, ?_, occupancy⟩
    · unfold SourceMatches
      rw [operationIs]
      exact sourceRead
    · unfold ChunkHistory
      rw [operationIs]
      exact chunksRead

/-- What a startup read + checked on the way to its root (F2 startup's unpacking, factored): the
control value, the closure below the generation it names, that generation's record. -/
structure Opened (hash : Hash) (limits : Limits) (current : Bytes) (objects : ObjectObservations)
    (sealed : SealedRoot) (value generation : Fvapi.Json.Value) (cache : ReadCache)
    (selected : List ObjectKey) : Prop where
  decoded : decodeCurrent current = .ok value
  chosen : objectRefOf (field value "generation") = some (.record sealed.reference)
  numbers : numberAt value "number" = numberAt generation "number"
  visit : visitList hash objects [] [.record sealed.reference] = (.ok cache, selected)
  reconstructed : Fvapi.Store.Startup.reconstruct hash limits value generation sealed.reference
    cache selected = .ok sealed
  world : sealed.data.world = cacheWorld cache
  record : sealed.data.world.records sealed.reference = some generation

/-- Both startup routes open a root at the generation `reconstruct` read. -/
theorem startup_opened {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    ∃ value generation cache selected,
      Opened hash limits current objects sealed value generation cache selected := by
  unfold startup at opened
  rcases decoded : decodeCurrent current with error | value
  · rw [decoded] at opened
    simp at opened
  rw [decoded] at opened
  dsimp only at opened
  rcases after : Startup.afterCurrent hash limits value objects with ⟨result, vreads, checked⟩
  rw [after] at opened
  simp only [Prod.mk.injEq] at opened
  obtain ⟨rfl, rfl⟩ := opened
  unfold Startup.afterCurrent at after
  rcases chosen : objectRefOf (field value "generation") with _ | ref
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases ref with blobRef | root
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases visit : visitList hash objects [] [.record root] with ⟨loaded, visitReads⟩
  simp only [chosen, visit] at after
  rcases loaded with error | cache
  · simp at after
  rcases record : (cacheWorld cache).records root with _ | generation
  · simp [record, Fvapi.Store.Startup.graph] at after
  simp only [record] at after
  by_cases numbers : numberAt value "number" = numberAt generation "number"
  case neg => simp [numbers] at after
  simp only [numbers, ne_eq, not_true_eq_false, ↓reduceIte, Prod.mk.injEq] at after
  obtain ⟨recon, -, -⟩ := after
  obtain ⟨-, refEq, -⟩ := FvapiProof.Store.LiveStartup.reconstruct_live recon
  obtain ⟨values, initial, -, retainedAt, replayed⟩ :=
    (FvapiProof.Store.StartupSound.reconstruct_ok recon).replay
  have physical := FvapiProof.Store.LiveStartup.replayGroups_physical _ _ _ _ _ _ _ replayed
  have worldIs : sealed.data.world = cacheWorld cache :=
    FvapiProof.Store.SnapshotRetain.observe_world sealed.data cache fun key => by
      rw [physical.1, FvapiProof.Store.LiveStartup.visit_retained visit retainedAt key]
  exact ⟨value, generation, cache, _, decoded, by rw [refEq]; exact chosen, numbers,
    by rw [refEq]; exact visit, by rw [refEq]; exact recon, worldIs,
    by rw [worldIs, refEq]; exact record⟩

/-- Both startup routes: the per-kind `Startup.view` check over the generation `reconstruct` read
(`K2Startup.reconstruct_chunks`) is `ViewStored`. -/
theorem startup_covered {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) (kind : IndexKind) :
    ViewStored sealed kind := by
  obtain ⟨_, _, _, _, facts⟩ := startup_opened opened
  have check := (FvapiProof.Store.K2Startup.reconstruct_chunks facts.reconstructed).2 kind
  rw [← facts.world] at check
  exact view_stored_of_check facts.record check

theorem viewDecodes_unique {value : Fvapi.Json.Value} {v w : IndexView}
    (left : ViewDecodes value v) (right : ViewDecodes value w) : v = w := by
  obtain ⟨cv, tv, bv, pv⟩ := left
  obtain ⟨cw, tw, bw, pw⟩ := right
  have checkpoint : v.checkpoint = w.checkpoint := by
    cases hv : v.checkpoint with
    | none =>
      simp only [hv] at pv
      cases hw : w.checkpoint with
      | none => rfl
      | some c =>
        simp only [hw] at pw
        obtain ⟨r, memberAt, -⟩ := pw
        rw [pv] at memberAt
        cases memberAt
    | some c =>
      simp only [hv] at pv
      obtain ⟨r, memberAt, refOf⟩ := pv
      cases hw : w.checkpoint with
      | none =>
        simp only [hw] at pw
        rw [pw] at memberAt
        cases memberAt
      | some c' =>
        simp only [hw] at pw
        obtain ⟨r', memberAt', refOf'⟩ := pw
        rw [memberAt] at memberAt'
        have rSame : r = r' := Option.some.inj memberAt'
        subst rSame
        rw [refOf] at refOf'
        simp only [Option.some.injEq, ObjectRef.record.injEq] at refOf'
        rw [refOf']
  cases v
  cases w
  simp only [IndexView.mk.injEq]
  exact ⟨checkpoint, cv.symm.trans cw, tv.symm.trans tw, bv.symm.trans bw⟩

/-- A chunk head the reader selects, its directory holding at most one short block, passes the
startup occupancy check. -/
theorem chunkOccupancy_of_head {s : State} {w : World} {hv : Fvapi.Json.Value}
    {kind : IndexKind} {h : Head} (read : historyHead? s w hv (.checkpoint kind) = some h)
    (occupancy : ∀ d, h.root = some d →
      (d.flatten.filter fun b => b.range.count < 512).length ≤ 1) :
    Fvapi.Store.Startup.chunkOccupancy w hv kind = .ok () := by
  by_cases headLocal : HeadLocal hv
  case neg => simp [historyHead?, headLocal] at read
  by_cases zero : numberAt hv "count" = 0
  · unfold Fvapi.Store.Startup.chunkOccupancy
    simp [zero, pure, Except.pure]
  cases referenceAt : historyRef? (field hv "root") with
  | none => simp [historyHead?, headLocal, zero, referenceAt] at read
  | some reference =>
    cases directoryAt : directoryAt? 8 w (.checkpoint kind) reference with
    | none => simp [historyHead?, headLocal, zero, referenceAt, directoryAt] at read
    | some directory =>
      have checks : rootDirectoryValid directory = true ∧
          (field hv "root" = refValue directory.ref.erase ∧
           numberAt hv "level" = directory.level ∧
           numberAt hv "count" = directory.range.count ∧
           numberAt hv "blocks" = directory.blocks) ∧
          directory.flatten.all (blockGeneration s w (.checkpoint kind)) = true ∧
          (⟨.checkpoint kind, directory.range.count, directory.blocks, some directory⟩ : Head) =
            h := by
        simpa only [historyHead?, headLocal, zero, not_true_eq_false, ite_false,
          referenceAt, directoryAt, bind, Option.bind, Option.ite_none_right_eq_some,
          Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, and_assoc] using read
      obtain ⟨-, -, -, identity⟩ := checks
      have bound := occupancy directory (by rw [← identity])
      unfold Fvapi.Store.Startup.chunkOccupancy
      simp [zero, referenceAt, directoryAt, Fvapi.Store.Startup.required, bound, bind,
        Except.bind, pure, Except.pure]

open FvapiProof.Store.StartupViewsComplete in
/-- Reopen at the reader level (reviewer-31 F1's consumer): the generation at `root.reference`
stores this kind's view, and with the tail exact and within the reopening limits, the production
`Startup.view` check over the root's state, data and world accepts it and returns exactly the
cached view. -/
theorem view_accepts {root : SealedRoot} {limits : Limits} {kind : IndexKind}
    {g : Fvapi.Json.Value} (stored : ViewStored root kind)
    (genAt : root.data.world.records root.reference = some g)
    (tail : FvapiProof.Store.TierB.TailExact (eventValue root.data.address) root.state
      (root.layout.views.get kind))
    (countCap : (root.layout.views.get kind).tailCount ≤ limits.tailOperations)
    (bytesCap : (root.layout.views.get kind).tailBytes ≤ limits.tailBytes) :
    Fvapi.Store.Startup.view limits root.state root.data root.data.world kind
      (field (field g "views") (indexName kind)) = .ok (root.layout.views.get kind) := by
  obtain ⟨⟨g', genAt', decodes⟩, arm⟩ := stored
  rw [genAt] at genAt'
  have same : g = g' := Option.some.inj genAt'
  subst same
  have decoded := decodes
  obtain ⟨coveredIs, countIs, bytesIs, checkpointMember⟩ := decodes
  obtain ⟨le, countEq, bytesEq⟩ := tail
  obtain ⟨b, ran, -⟩ : ∃ b, Fvapi.Store.Startup.view limits root.state root.data
      root.data.world kind (field (field g "views") (indexName kind)) = .ok b ∧ True := by
    unfold Fvapi.Store.Startup.view
    refine guard_into ?_ ?_
    · refine not_not_intro ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [coveredIs]
        exact le
      · rw [countIs, coveredIs]
        exact countEq
      · rw [bytesIs, coveredIs, FvapiProof.Store.Hist.drop_eq]
        exact bytesEq
      · rw [countIs]
        exact countCap
      · rw [bytesIs]
        exact bytesCap
    rcases arm with ⟨absent, zero⟩ | ⟨c, checkpoint, present, cKind, found, indexIs,
      operationIs, source, chunks, occupancy⟩
    · simp only [absent] at checkpointMember
      simp only [checkpointMember, coveredIs, zero, reduceIte]
      exact ⟨_, rfl, trivial⟩
    simp only [present] at checkpointMember
    obtain ⟨r, memberAt, refOf⟩ := checkpointMember
    have sourceFound : historyItems? root.state root.data.world
        (field (field checkpoint "source") "authority") .authority =
        some ((root.state.authority.take (numberAt (field (field g "views") (indexName kind))
          "covered_operation")).map (eventValue root.data.address)) := by
      rw [FvapiProof.Store.Hist.take_eq, coveredIs, ← operationIs]
      exact source
    have chunksFound : historyItems? root.state root.data.world (field checkpoint "chunks")
        (.checkpoint kind) = some ((index (restrict root.state
          (numberAt (field (field g "views") (indexName kind)) "covered_operation"))
          kind).map (indexItemValue root.data.address)) := by
      rw [coveredIs, ← operationIs]
      exact chunks
    obtain ⟨_, sourceOk⟩ := history_of_items sourceFound
    obtain ⟨_, chunksOk⟩ := history_of_items chunksFound
    have occupancyOk : Fvapi.Store.Startup.chunkOccupancy root.data.world
        (field checkpoint "chunks") kind = .ok () := by
      cases headIs : historyHead? root.state root.data.world (field checkpoint "chunks")
          (.checkpoint kind) with
      | none => simp [ChunkHistory, historyItems?, headIs] at chunks
      | some h => exact chunkOccupancy_of_head headIs fun d rootIs => occupancy h d headIs rootIs
    simp only [memberAt]
    refine bind_into (record_complete refOf cKind found) ?_
    refine guard_into ?_ ?_
    · exact not_or.mpr ⟨not_not_intro indexIs, not_not_intro (operationIs.trans coveredIs.symm)⟩
    refine bind_into sourceOk ?_
    refine bind_into chunksOk ?_
    refine bind_into occupancyOk ?_
    exact ⟨_, rfl, trivial⟩
  rw [ran, viewDecodes_unique (view_check_facts ran).1 decoded]

/-- reviewer-31 G2: at a quiet kind the shipped seal keeps the retained checkpoint's record and
the chunk head it selects (the same ordered seed blocks for a later startup). -/
theorem seal_quiet_head {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root)
    (keeps : Keeps before.data candidate) (kind : IndexKind)
    (quiet : ¬ FvapiProof.Store.K2Seal.Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length)))
    {c : AnyRecordRef} {checkpoint : Fvapi.Json.Value} {h : Head}
    (present : (before.layout.views.get kind).checkpoint = some c)
    (found : before.data.world.records c = some checkpoint)
    (read : historyHead? before.state before.data.world (field checkpoint "chunks")
      (.checkpoint kind) = some h) :
    (root.layout.views.get kind).checkpoint = some c ∧
      (root.layout.views.get kind).covered = (before.layout.views.get kind).covered ∧
      root.data.world.records c = some checkpoint ∧
      historyHead? root.state root.data.world (field checkpoint "chunks") (.checkpoint kind) =
        some h := by
  obtain ⟨checkpointIs, coveredIs⟩ := sealBatchChunks_quietView sealed kind quiet
  obtain ⟨-, -, grownRoot⟩ := FvapiProof.Store.G4Step.sealBatchChunks_root sealed
  have records : ∀ r p, before.data.world.records r = some p →
      root.data.world.records r = some p :=
    fun _ _ hit => keeps_records (keeps_trans keeps grownRoot.1) hit
  exact ⟨checkpointIs.trans present, coveredIs, records _ _ found,
    historyHead_mono records (world_admissible root.data) checkpoint_gens read⟩

end Stored

#print axioms restrict_index_extend
#print axioms seal_covered
#print axioms startup_covered
#print axioms genesis_covered
#print axioms view_accepts
#print axioms seal_quiet_head
#print axioms historyHead_mono
#print axioms historyItems_mono

end FvapiProof.Store.K2Covered
