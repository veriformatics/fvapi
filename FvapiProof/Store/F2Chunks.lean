import FvapiProof.Store.K2CleanStartup
import FvapiProof.Store.StartupBind
import FvapiProof.Store.SurfaceBatchExact
import FvapiProof.Store.Model.PreservesComplete
import FvapiProof.Store.N6Chain
import FvapiProof.Store.ModelDemand
import FvapiProof.Store.F2Authority
import FvapiProof.Store.F2Startup
import FvapiProof.Store.K2Directory

open private Fvapi.Store.attemptHeadIdx Fvapi.Store.attemptHead from Fvapi.Store.Prepare
open private Fvapi.Store.preparedLoopWith Fvapi.Store.propose Fvapi.Store.typedProposal
  Fvapi.Store.checkedWith Fvapi.Store.preparedLoop Fvapi.Store.finalizeOutcomes
  from Fvapi.Store.Apply
open private Fvapi.Store.writeDirectory from Fvapi.Store.Prepare
open private Fvapi.Store.Startup.view Fvapi.Store.Startup.graph from Fvapi.Store.Startup
open private Fvapi.Store.CandidateData.logical Fvapi.Store.logicalAddress
  Fvapi.Store.logicalCompare Fvapi.Store.insertObject Fvapi.Store.CandidateData.objects
  Fvapi.Store.objectCompare Fvapi.Store.objectAddress from Fvapi.Store.Candidates
open private Fvapi.Store.checkpointChunks Fvapi.Store.refreshKindChunks
  Fvapi.Store.refreshViewsChunks from Fvapi.Store.Seal

/-! Store walks SW-K2 F2, reader layer below `G4Step` (moved from `F2Consumers` + `G4Step`,
full names kept): valid-state facts, the shipped seal's root, the crossing checkpoint's decode +
chunk reads, and the checkpoint readings `SourceMatches` / `ChunkHistory` that `RootInv.covered`
states. -/
namespace FvapiProof.Store.G4Step

open Fvapi.Store Std FvapiProof.Store.LiveSeal FvapiProof.Store.K2Clean FvapiProof.Store.K2Index
  FvapiProof.Store.K2Seal FvapiProof.Store.F2Authority
open FvapiSpec.StoreModel FvapiProof.Store.N6Index FvapiProof.Store.N4Spine
  FvapiProof.Store.LiveExact

/-- A valid state's founder is a token (State.Valid's founder conjunct). -/
theorem founder_token {state : State} (valid : (toState state).Valid) :
    FvapiSpec.Store.ScalarDenotes .token (.str state.founder) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, token, _⟩ := valid
  exact token

/-- The shipped seal's root: the sealed state under the seal's founder, its data keeping the
candidate's bytes + bindings. -/
theorem sealBatchChunks_root {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder limits before state candidate now = .ok root) :
    root.state = state ∧ root.state.founder = founder ∧ Grown candidate root.data := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, stateIs⟩ := sealBatchChunks_steps sealed
  refine ⟨stateIs, ?_, sealBatchChunks_rel grownRel sealed⟩
  unfold sealBatchChunks at sealed
  dsimp only at sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  try dsimp only at sealed
  obtain ⟨sealedRoot, finished, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  obtain ⟨stateIs', -, founderIs, -, -⟩ := finishLive_spec finished
  show sealedRoot.state.founder = founder
  rw [stateIs']
  exact founderIs.symm

/-- A valid state's operation counter = its authority length (`AuthorityExact`). -/
theorem operation_count {s : State} (valid : (toState s).Valid) :
    s.counters.operation = s.authority.toList.length := by
  obtain ⟨_, _, ⟨_, _, _, _, _, count, _⟩, _⟩ := valid
  simpa [toState, toCounters] using count

end FvapiProof.Store.G4Step

namespace FvapiProof.Store.F2Consumers

open Fvapi.Store FvapiProof.Store.K2Clean FvapiProof.Store.K2Seal FvapiProof.Store.K2Tree
  FvapiProof.Store.K2Index FvapiProof.Store.LiveSeal FvapiProof.Store.F2History
  FvapiProof.Store.F2Authority FvapiProof.Store.F2Seal FvapiProof.Store.G4Step

section Restrict

open FvapiSpec.StoreModel in
/-- Restricting a valid state to all of its operations keeps every index. -/
theorem restrict_full_index {s : State} (valid : (toState s).Valid) (kind : IndexKind) :
    index (restrict s s.counters.operation) kind = index s kind := by
  have count := operation_count valid
  have rootsAll : ∀ l ∈ s.authority.flatMap Event.roots,
      (selectedRoots s s.counters.operation).contains l = true := by
    intro l member
    unfold selectedRoots
    rw [FvapiProof.Store.Hist.flatMap_eq, FvapiProof.Store.Hist.toList_keepPrefix, count,
      List.take_length]
    rw [FvapiProof.Store.Hist.flatMap_eq] at member
    exact List.elem_iff.mpr member
  have entriesSame : (s.entries.keep fun e =>
      (selectedRoots s s.counters.operation).contains (.entry e.identity)) = s.entries := by
    apply FvapiProof.Store.Hist.ext_toList
    rw [FvapiProof.Store.Hist.toList_keep]
    apply List.filter_eq_self.mpr
    intro e member
    exact rootsAll _ (FvapiProof.Store.K2CleanStartup.named_root valid (Or.inl ⟨e, member, rfl⟩))
  have originsSame : (s.origins.keep fun o =>
      (selectedRoots s s.counters.operation).contains (.origin o.caller o.id)) = s.origins := by
    apply FvapiProof.Store.Hist.ext_toList
    rw [FvapiProof.Store.Hist.toList_keep]
    apply List.filter_eq_self.mpr
    intro o member
    exact rootsAll _
      (FvapiProof.Store.K2CleanStartup.named_root valid (Or.inr (Or.inr ⟨o, member, rfl⟩)))
  have rowsSame : (s.revisions.keep fun r =>
      (selectedRoots s s.counters.operation).contains (.row r.caller r.id r.revision)) =
        s.revisions := by
    apply FvapiProof.Store.Hist.ext_toList
    rw [FvapiProof.Store.Hist.toList_keep]
    apply List.filter_eq_self.mpr
    intro r member
    exact rootsAll _
      (FvapiProof.Store.K2CleanStartup.named_root valid (Or.inr (Or.inl ⟨r, member, rfl⟩)))
  unfold restrict
  simp only [entriesSame, originsSame, rowsSame]
  cases kind <;> rfl

end Restrict

section Crossing

/-- `checkpointChunks_spec`'s directory, with the checkpoint record's decode (from its put). -/
theorem checkpointChunks_decodes {founder : String} {hash : Hash} {state : State}
    {authority : Head} {initial : CandidateData} {kind : IndexKind} {chunks : IndexChunks}
    {sealed : CandidateData} {reference : AnyRecordRef} {out : IndexChunks}
    (ran : Fvapi.Store.checkpointChunks founder hash state authority initial kind chunks =
      .ok (sealed, reference, out)) :
    ∃ head, buildDirectory founder (.checkpoint kind) (blocksOf kind 0 out.parts.toList) =
        .ok head ∧
      ∃ value, decodeRecord .indexCheckpoint (encodeRecord .indexCheckpoint
        (checkpointValue founder kind state authority head)) = .ok value := by
  unfold Fvapi.Store.checkpointChunks at ran
  dsimp only at ran
  obtain ⟨⟨d, ps, b, n⟩, loopRan, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  have nodupKeys : (chunks.parts.toList.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (toList_sorted chunks.parts).imp fun {a b} (less : keyCompare a.1 b.1 = .lt)
      (same : a.1 = b.1) => keyLt_irrefl b.1 (same ▸ less)
  have loopFacts := crossing_loop (kind := kind) ?step
    chunks.parts.toList _ _ nodupKeys (fun x member => (mem_toList _ _ _).mp member) loopRan
  case step =>
    rintro ⟨at_, part⟩ ⟨d₀, p₀, b₀, n₀⟩ out₀ ran₀
    dsimp only at ran₀
    split at ran₀
    · rename_i r refIs
      simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      refine ⟨r, d₀, Or.inr refIs, ?_⟩
      simp [refIs]
    · rename_i refNone
      obtain ⟨⟨w, r⟩, put, ran₀⟩ := FvapiProof.Store.TierB.bind_eq_ok ran₀
      simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      refine ⟨r, w, Or.inl refNone, ?_⟩
      simp [refNone]
  obtain ⟨rs, lengths, -, blocks, recorded, untouched⟩ := loopFacts
  dsimp only at blocks recorded untouched
  have psList := recorded_toList lengths recorded untouched
  have blocksIs : b.toList = blocksOf kind 0 ps.toList := by
    rw [blocks, psList, blocksOf_recorded kind 0 _ _ lengths]
    simp
  split at ran
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · rename_i head built
    simp only [pure_bind] at ran
    rw [blocksIs] at built
    split at ran
    · obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      obtain ⟨-, -, decodes, -⟩ := FvapiProof.Store.N4Spine.putRecord_held put
      exact ⟨head, built, decodes⟩
    · obtain ⟨d', -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      obtain ⟨-, -, decodes, -⟩ := FvapiProof.Store.N4Spine.putRecord_held put
      exact ⟨head, built, decodes⟩

/-- A crossing kind's checkpoint record decodes (its directory = `sealBatchChunks_checkpoint`'s). -/
theorem sealBatchChunks_decodes {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder limits before state candidate now = .ok root)
    (kind : IndexKind)
    (crossed : Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    ∃ head, buildDirectory founder (.checkpoint kind)
        (blocksOf kind 0 (root.chunks.get kind).parts.toList) = .ok head ∧
      ∃ value, decodeRecord .indexCheckpoint (encodeRecord .indexCheckpoint
        (checkpointValue founder kind state root.layout.authority head)) = .ok value := by
  obtain ⟨d4, authority, views, side, d5, -, refreshed, chunksIs, last, viewsIs, authorityIs,
    -⟩ := sealBatchChunks_steps sealed
  rw [refreshViewsChunks_fold] at refreshed
  obtain ⟨mid, out, -, outAt, -, -, sideAt⟩ :=
    fold_at (k := kind) indexKinds _ _ indexKinds_nodup
      (FvapiProof.Store.TierB.mem_indexKinds kind) refreshed
  obtain ⟨c, -, built⟩ := refreshKindChunks_crossed crossed outAt
  obtain ⟨head, directory, decodes⟩ := checkpointChunks_decodes built
  refine ⟨head, ?_, ?_⟩
  · rw [chunksIs]
    dsimp only at sideAt
    rw [sideAt]
    exact directory
  · rw [authorityIs]
    exact decodes

end Crossing

section Chunks

/-- The candidate world reads a record from its held bytes. -/
theorem records_of_observe {data : CandidateData} {r : AnyRecordRef} {bytes : Bytes}
    (observed : data.observe (objectKey (.record r)) = .bytes bytes) :
    data.world.records r = (decodeRecord r.kind bytes).toOption := by
  unfold CandidateData.observe at observed
  cases got : (Fvapi.Store.CandidateData.objects data).get?
      (Fvapi.Store.objectAddress (objectKey (.record r))) with
  | none =>
    rw [got] at observed
    cases observed
  | some held =>
    rw [got] at observed
    simp only [Option.map_some, Option.getD_some, SourceRead.bytes.injEq] at observed
    subst observed
    change Option.bind _ (fun bytes => (decodeRecord r.kind bytes).toOption) = _
    rw [got]
    rfl

/-- Held canonical record bytes that decode read back their exact payload. -/
theorem records_of_held {data : CandidateData} {r : AnyRecordRef} {kind : Kind}
    {p v : Fvapi.Json.Value} (kindIs : r.kind = kind)
    (observed : data.observe (objectKey (.record r)) = .bytes (encodeRecord kind p))
    (decodes : decodeRecord kind (encodeRecord kind p) = .ok v) :
    data.world.records r = some p := by
  rw [records_of_observe observed, kindIs, decodes, decodeRecord_encode decodes]
  rfl

theorem chunkValue_items (founder : String) (kind : IndexKind) (address : AddressMap)
    (items : List IndexItem) :
    arrayAt (chunkValue founder kind address items) "items" =
      items.map (indexItemValue address) := by
  simp [chunkValue, arrayAt, FvapiProof.Store.StartupProject.member_object]

theorem chunkValue_index (founder : String) (kind : IndexKind) (address : AddressMap)
    (items : List IndexItem) :
    textAt (chunkValue founder kind address items) "index" = indexName kind := by
  simp [chunkValue, textAt, FvapiProof.Store.StartupProject.member_object]

/-- The checkpoint blocks of recorded parts: each block is stored, passes the checkpoint
generation check, and reads its part's items. -/
theorem blocksOf_reads {data : CandidateData} {founder : String} {kind : IndexKind}
    {address : AddressMap} {s : State} :
    ∀ (n : Nat) (ps : List (List KeyAtom × IndexPart)),
      (∀ e ∈ ps, ∃ r, e.2.ref = some r ∧ r.kind = .indexChunk ∧
        data.world.records r = some (chunkValue founder kind address e.2.items)) →
      (∀ b ∈ blocksOf kind n ps, blockStored data.world (.checkpoint kind) b = true ∧
        blockGeneration s data.world (.checkpoint kind) b = true) ∧
      (blocksOf kind n ps).flatMap (blockItems data.world) =
        (ps.flatMap fun e => e.2.items).map (indexItemValue address)
  | _, [], _ => ⟨(fun _ member => nomatch member), rfl⟩
  | n, (key, p) :: rest, parts => by
    obtain ⟨r, refIs, kindIs, found⟩ := parts (key, p) (List.mem_cons_self ..)
    obtain ⟨restFacts, restItems⟩ := blocksOf_reads (n + p.items.length) rest
      (fun e member => parts e (List.mem_cons_of_mem _ member))
    have admissible := world_admissible data r _ found
    have refAt : p.ref.getD ⟨.indexChunk, ⟨""⟩, 0⟩ = r := by rw [refIs]; rfl
    refine ⟨fun b member => ?_, ?_⟩
    · simp only [blocksOf, List.mem_cons] at member
      rcases member with rfl | later
      · refine ⟨(FvapiProof.Store.Formats.block_stored_iff _ _ _).mpr
          ⟨chunkValue founder kind address p.items, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [refAt]
          exact found
        · simp only [refAt]
          exact admissible
        · simp only [chunkValue_items, List.length_map]
        · exact chunkValue_index founder kind address p.items
        · simp [blockGeneration, refAt, found, kindIs, chunkValue_index]
      · exact restFacts b later
    · simp only [blocksOf, List.flatMap_cons, blockItems, refAt, found, Option.map_some,
        Option.getD_some, chunkValue_items, List.map_append]
      rw [restItems]

/-- A checkpoint chunk directory the writer built + stored reads back exactly. -/
theorem chunk_reads (shape : FvapiSpec.Store.Formats.Sha256Output32) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {s : State}
    {R : CandidateData} {kind : IndexKind} {address : AddressMap} {head : Head}
    {ps : List (List KeyAtom × IndexPart)}
    (built : buildDirectory founder (.checkpoint kind) (blocksOf kind 0 ps) = .ok head)
    (nodes : ∀ d, head.root = some d → FvapiProof.Store.N4Spine.NodeStored founder sha256 R d)
    (parts : ∀ e ∈ ps, ∃ r, e.2.ref = some r ∧ r.kind = .indexChunk ∧
      R.world.records r = some (chunkValue founder kind address e.2.items)) :
    historyHead? s R.world (headValue head) (.checkpoint kind) = some head ∧
      headItems R.world head = (ps.flatMap fun e => e.2.items).map (indexItemValue address) := by
  have emptyValid : (⟨.checkpoint kind, 0, 0, none⟩ : Head).Valid :=
    ⟨trivial, .inl ⟨rfl, rfl, rfl⟩⟩
  rw [FvapiProof.Store.K2Directory.buildDirectory_eq shape founder callerValid (.checkpoint kind)
    trivial] at built
  have relation := appendDirectory_rel shape callerValid emptyValid built
  have valid := relation.2.1
  have streamIs : head.stream = .checkpoint kind := relation.2.2.1.symm
  have flat : head.root.toList.flatMap Directory.flatten = blocksOf kind 0 ps := by
    simpa using relation.2.2.2.1.symm
  obtain ⟨blocksFacts, itemsIs⟩ := blocksOf_reads (s := s) 0 ps parts
  have items : headItems R.world head =
      (ps.flatMap fun e => e.2.items).map (indexItemValue address) := by
    rw [headItems_blocks, flat, itemsIs]
  refine ⟨?_, items⟩
  rw [← streamIs]
  cases rootIs : head.root with
  | none => exact historyHead_empty valid rootIs
  | some d =>
    have blocksIs : d.flatten = blocksOf kind 0 ps := by
      rw [← flat, rootIs]
      simp
    rcases valid.2 with ⟨absent, -, -⟩ | ⟨d', rootIs', rootValid, streamD, -, -⟩
    · rw [rootIs] at absent
      cases absent
    · have e : d' = d := Option.some.inj (rootIs'.symm.trans rootIs)
      subst e
      have reads := reads_of_nodeStored (nodes d' rootIs) rootValid.1 fun b member => by
        rw [streamD, streamIs]
        rw [blocksIs] at member
        exact (blocksFacts b member).1
      refine historyHead_of_reads (world_admissible R) valid rootIs reads
        (List.all_eq_true.mpr fun b member => ?_)
      rw [streamIs]
      rw [blocksIs] at member
      exact (blocksFacts b member).2

end Chunks

section Checkpoint

/-- A checkpoint's source prefix, read at its recorded authority head under `A`. -/
def SourceMatches (root : SealedRoot) (checkpoint : Fvapi.Json.Value) (A : AddressMap) : Prop :=
  historyItems? root.state root.data.world (field (field checkpoint "source") "authority")
      .authority =
    some ((root.state.authority.toList.take (numberAt (field checkpoint "source") "operation")).map
      (eventValue A))

/-- A checkpoint's chunk stream, read at its recorded chunk head: the covered prefix's index,
in order, encoded under `A`. -/
def ChunkHistory (root : SealedRoot) (kind : IndexKind) (checkpoint : Fvapi.Json.Value)
    (A : AddressMap) : Prop :=
  historyItems? root.state root.data.world (field checkpoint "chunks") (.checkpoint kind) =
    some ((index (restrict root.state (numberAt (field checkpoint "source") "operation"))
      kind).map (indexItemValue A))

theorem checkpoint_fields (founder : String) (kind : IndexKind) (state : State)
    (authority head : Head) :
    field (field (checkpointValue founder kind state authority head) "source") "authority" =
        headValue authority ∧
      numberAt (field (checkpointValue founder kind state authority head) "source")
        "operation" = state.counters.operation ∧
      field (checkpointValue founder kind state authority head) "chunks" = headValue head := by
  simp [checkpointValue, field, numberAt, FvapiProof.Store.StartupProject.member_object]

end Checkpoint

#print axioms restrict_full_index
#print axioms sealBatchChunks_decodes
#print axioms chunk_reads

end FvapiProof.Store.F2Consumers
