import FvapiProof.Store.StartupViews
import FvapiProof.Store.WriterLoop
import FvapiProof.Store.WriterSeal

/-! O1, writer side: every root the writer installs represents its state. `Recorded` = what the
seal keeps beside the writer's own invariant (the state is replayable from genesis, the histories +
the generation read back, the record laws hold below the generation); with the invariant and the
limits it is the reviewed `Representation` of the state over the root's own data. -/
namespace FvapiProof.Store.WriterRepresent

open Fvapi.Store FvapiProof.Store.G4Step FvapiProof.Store.K2Clean FvapiProof.Store.LiveSeal
open FvapiProof.Store.WriterLoop (Replayable frozenBatch_replayable driverBatch_replayable
  demandBatch_replayable)
open FvapiProof.Store.WriterStreams (Published StreamsStored seal_streams genesis_streams)
open FvapiProof.Store.WriterSeal
open FvapiProof.Store.StartupSound (modelAddress model_mapping)
open FvapiSpec.StoreModel (toState OwnerBridge)
open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}



structure Recorded (hash : Fvapi.Store.Hash) (root : SealedRoot) : Prop where
  replayable : Replayable hash root.state root.data
  streams : StreamsStored root
  selected : Selected root
  sound : SoundAt hash root.state root.data (.record root.reference)

/-- The sidecars of a root say nothing here. -/
theorem Recorded.same {a b : SealedRoot} (recorded : Recorded hash a) (state : b.state = a.state)
    (data : b.data = a.data) (layout : b.layout = a.layout)
    (reference : b.reference = a.reference) : Recorded hash b := by
  obtain ⟨replayable, ⟨⟨r1, i1⟩, ⟨r2, i2⟩, ⟨r3, i3⟩⟩, ⟨kindIs, names⟩, sound⟩ := recorded
  refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals
    first
    | rw [reference]; assumption
    | rw [state, data]; assumption
    | rw [state, data, layout]; assumption
    | rw [data, layout, state]; assumption
    | rw [data, reference, state, layout]; assumption
    | rw [state, data, reference]; assumption

/-- The inner seal keeps `Recorded` over a batch that is replayable + published. -/
theorem seal_recorded (shape : FvapiSpec.Store.Formats.HashShape hash) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (inv : RootInv hash before) (recorded : Recorded hash before)
    (replayable : Replayable hash state candidate) (published : Published before.state state)
    (grown : FvapiProof.Store.K2Index.Grows before.state state)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (indexBound : IndexBound state candidate) (rootsBound : RootsBound state candidate)
    (sealed : sealBatchChunks before.state.founder hash limits before state candidate
      now = .ok root) :
    Recorded hash root := by
  have callerValid := founder_token inv.valid
  obtain ⟨stateIs, founderIs, grownRoot⟩ := sealBatchChunks_root sealed
  have replayed : Replayable hash root.state root.data := by
    rw [stateIs]
    exact replayable.grow rootsBound (dataGrows_of_grown grownRoot)
  have founder : state.founder = before.state.founder := by rw [← stateIs, founderIs]
  obtain ⟨selected, sound⟩ := seal_sound shape (live_closure inv.live) inv.spine inv.authority
    recorded.streams recorded.selected recorded.sound inv.chunks inv.clean published founder grown
    keeps logical indexBound sealed replayed.logical.1
  exact ⟨replayed, seal_streams shape callerValid inv.spine recorded.streams keeps logical inv.roots
    published sealed, selected, sound⟩

/-- The shipped seal is the inner one with more sidecars. -/
theorem points_inner {limits : Limits} {before root : SealedRoot} {state : State}
    {candidate : CandidateData} {now : Nat} (inv : RootInv hash before)
    (sealed : sealBatchPoints before.state.founder hash limits before state candidate
      now = .ok root) :
    ∃ inner, sealBatchChunks before.state.founder hash limits before state candidate
      now = .ok inner ∧
      root.state = inner.state ∧ root.data = inner.data ∧ root.layout = inner.layout ∧
      root.reference = inner.reference ∧ root.current = inner.current := by
  obtain ⟨a3, a3Ran, rfl⟩ := FvapiProof.Store.A2Points.sealBatchPoints_ok sealed
  obtain ⟨sized, sizedRan, rfl⟩ := FvapiProof.Store.A3Seal.sealBatchA3_ok a3Ran
  rw [FvapiProof.Store.K2Sizes.sealBatchChunksSized_eq
    (fun k => FvapiProof.Store.K2Sizes.partSize_extend inv.clean inv.sizes k)] at sizedRan
  obtain ⟨frozenRoot, frozen, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sizedRan
  exact ⟨frozenRoot, frozen, rfl, rfl, rfl, rfl, rfl⟩

/-- The pure driver's batch + the shipped seal. -/
theorem driver_recorded (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.HashShape hash) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : PreparedBatch}
    (inv : RootInv hash before) (recorded : Recorded hash before)
    (stagedGrows : DataGrows before.data staged)
    (ran : decideBatchPreparedWith (constructionValidIdx before.gens before.rows before.state)
      implementation hash before.state now entropy staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder hash) =
        .ok batch)
    (sealed : sealBatchPoints before.state.founder hash limits before batch.state batch.data clock =
      .ok root) : Recorded hash root := by
  obtain ⟨grown, valid, keeps, logical, indexBound, rootsBound⟩ := driverBatch_premises
    implementation policy bridge inv.gens inv.rows inv.valid inv.roots stagedGrows ran
  obtain ⟨replayable, published⟩ := driverBatch_replayable implementation policy bridge inv.gens
    inv.rows recorded.replayable inv.roots stagedGrows ran
  obtain ⟨inner, innerRan, stateIs, dataIs, layoutIs, referenceIs, -⟩ := points_inner inv sealed
  exact (seal_recorded shape inv recorded replayable published grown keeps logical indexBound
    rootsBound innerRan).same stateIs dataIs layoutIs referenceIs

/-- The writer's demand batch + the shipped seal. -/
theorem demand_recorded (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.HashShape hash) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {ids tape rest : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : DemandBatch}
    (inv : RootInv hash before) (recorded : Recorded hash before)
    (stagedGrows : DataGrows before.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx before.gens before.rows
      before.state) implementation hash before.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder hash)).run
        tape = (.ok batch, rest))
    (sealed : sealBatchPoints before.state.founder hash limits before batch.state batch.data clock =
      .ok root) : Recorded hash root := by
  obtain ⟨grown, valid, keeps, logical, indexBound, rootsBound⟩ := demandBatch_premises
    implementation policy bridge inv.gens inv.rows inv.valid inv.roots stagedGrows hids htape ran
  obtain ⟨replayable, published⟩ := demandBatch_replayable implementation policy bridge inv.gens
    inv.rows recorded.replayable inv.roots stagedGrows hids htape ran
  obtain ⟨inner, innerRan, stateIs, dataIs, layoutIs, referenceIs, -⟩ := points_inner inv sealed
  exact (seal_recorded shape inv recorded replayable published grown keeps logical indexBound
    rootsBound innerRan).same stateIs dataIs layoutIs referenceIs

/-- Nothing lies below nothing. -/
theorem closure_nil {hash : FvapiSpec.Store.Hash} {w : FvapiSpec.Store.World} :
    FvapiSpec.Store.ClosureValid hash w [] ∧ ∀ r, ¬ FvapiSpec.Store.Reachable w [] r := by
  have none : ∀ r, ¬ FvapiSpec.Store.Reachable w [] r := by
    intro r reached
    induction reached with
    | root member => simp at member
    | child _ _ ih => exact ih
  exact ⟨⟨[], by simp, fun ref => ⟨by simp, fun reached => absurd reached (none ref)⟩, by simp,
    fun _ => 0, by simp⟩, none⟩

/-- Genesis: an empty state, four empty histories, a generation without references. -/
theorem genesis_recorded {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder hash store now = .ok root)
    (storeValid : FvapiSpec.Store.Hex 32 store)
    (founderValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) : Recorded hash root := by
  have inv := genesis_inv sealed storeValid founderValid
  have streams := genesis_streams sealed
  have stateIs := FvapiProof.Store.N6Seal.finishLive_state sealed
  have noEvents : (toState root.state).authority = [] := by
    rw [stateIs]
    rfl
  have noRoots : FvapiProof.Store.WriterLogical.rootRefs (toState root.state)
      (modelAddress root.data.address) = [] := by
    simp [FvapiProof.Store.WriterLogical.rootRefs, noEvents]
  have both : Selected root ∧ SoundAt hash root.state root.data (.record root.reference) := by
    unfold sealGenesisLive at sealed
    obtain ⟨-, layoutIs, founderIs, -, -⟩ := FvapiProof.Store.N4Spine.finishLive_spec sealed
    have put := FvapiProof.Store.F2Seal.finishLive_put sealed
    rw [← stateIs, ← layoutIs, show founder = root.state.founder by rw [stateIs]] at put
    obtain ⟨selected, sound⟩ := generation_sound put (fun head member d rootIs => by
        rw [layoutIs] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> cases rootIs)
      (fun kind c present => by
        rw [layoutIs] at present
        cases kind <;> cases present)
    exact ⟨⟨selected.1, selected.2⟩, sound⟩
  refine ⟨⟨⟨inv.valid, by rw [stateIs]; rfl⟩, ⟨toState root.state, ⟨?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩, streams, both.1, both.2⟩
  · rw [stateIs]
    exact storeValid
  · rw [stateIs]
    rfl
  · rw [stateIs]
    exact founderValid
  · rw [noEvents]
    exact .nil
  · rw [noRoots]
    exact closure_nil.1
  · intro logical member
    rw [noEvents] at member
    simp at member
  · intro ref reached
    rw [noRoots] at reached
    exact absurd reached ((closure_nil (hash := Convert.hash hash)).2 _)
  · intro ref reached
    rw [noRoots] at reached
    exact absurd reached ((closure_nil (hash := Convert.hash hash)).2 _)
  · rw [stateIs]
    simp [StartupCongruence.EntriesAdmitted, toState]

/-- The generation reference as the reviewed typed one. -/
def generationRef (root : SealedRoot) : FvapiSpec.Store.RecordRef .generation :=
  ⟨Convert.digest root.reference.digest, root.reference.bytes⟩

theorem generationRef_erase {root : SealedRoot} (kindIs : root.reference.kind = .generation) :
    (generationRef root).erase = Convert.record root.reference := by
  simp only [generationRef, FvapiSpec.Store.RecordRef.erase, Convert.record, kindIs]
  rfl

/-- An installed root represents its state over its own data, under any limits its tails meet. -/
theorem represents {limits : FvapiSpec.Store.Limits} {root : SealedRoot}
    (limitsValid : limits.Valid) (inv : RootInv hash root) (recorded : Recorded hash root)
    (caps : ∀ kind, (root.layout.views.get kind).tailCount ≤
        (FvapiSpec.StoreModel.fromLimits limits).tailOperations ∧
      (root.layout.views.get kind).tailBytes ≤
        (FvapiSpec.StoreModel.fromLimits limits).tailBytes) :
    FvapiSpec.Store.Representation (Convert.hash hash) limits (toState root.state)
      (modelAddress root.data.address) (Convert.world root.data.world) (generationRef root) := by
  obtain ⟨⟨committed, replayed, logical, _⟩, streams, ⟨kindIs, g, found, names⟩, sound⟩ := recorded
  have mapping := model_mapping root.data.address
  have found' : (Convert.world root.data.world).records (Convert.record root.reference) =
      some g := by
    simpa [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using found
  have historyAt : ∀ {st : Fvapi.Store.Stream} {h : Head} {items : List Fvapi.Json.Value},
      historyHead? root.state root.data.world (headValue h) st = some h →
      FvapiProof.Store.F2Seal.headItems root.data.world h = items →
      FvapiSpec.Store.HistoryAt (toState root.state) (Convert.world root.data.world) (headValue h)
        (FvapiSpec.StoreModel.toStream st) items := by
    intro st h items read same
    refine FvapiProof.Store.Formats.history_items_sound _ _ _ _ _ ?_
    rw [FvapiProof.Store.F2Seal.historyItems_of_head read, same]
  unfold FvapiSpec.Store.Representation
  rw [generationRef_erase kindIs]
  refine ⟨limitsValid, committed, replayed,
    (FvapiProof.Store.Formats.delivery_events_exact root.state root.data.address _ mapping).mp
      inv.delivery, live_closure inv.live, logical.meaning,
    fun ref reached p here => (sound ref reached p here).1, g, found', ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ref reached structural p here
    rw [(sound ref reached p here).2 structural, FvapiProof.Store.Formats.text_equal]
    exact names.caller.symm
  · rw [FvapiProof.Store.Formats.text_equal]
    exact names.caller
  · rw [FvapiProof.Store.Formats.text_equal]
    exact names.store
  · rw [FvapiProof.Store.Formats.number_equal]
    exact names.number
  · rw [FvapiProof.Store.Formats.number_equal]
    exact names.operation
  · rw [FvapiProof.Store.Formats.number_equal]
    exact names.request
  · rw [FvapiProof.Store.Formats.number_equal]
    exact names.answer
  · rw [FvapiProof.Store.Formats.number_equal]
    exact names.change
  · rw [FvapiProof.Store.Formats.number_equal]
    exact names.catalog
  · rw [FvapiProof.Store.Formats.field_equal, names.authority]
    refine historyAt (st := .authority) inv.authority.head ?_
    have items := inv.authority.items
    unfold FvapiProof.Store.F2Authority.AuthorityItems at items
    rw [FvapiProof.Store.F2Seal.historyItems_of_head inv.authority.head] at items
    rw [Option.some.inj items]
    simp only [toState, FvapiSpec.StoreModel.chron_eq, List.map_map, Function.comp_def,
      FvapiProof.Store.Formats.event_value_exact _ _ mapping]
  · rw [FvapiProof.Store.Formats.field_equal, names.requests]
    refine historyAt (st := .requests) streams.requests.read (streams.requests.items.trans ?_)
    have named : ∀ ordinal, modelAddress root.data.address (.audit ordinal) =
        Convert.record (root.data.address (.audit ordinal)) := fun ordinal =>
      mapping (.audit ordinal)
    simp only [toState, FvapiSpec.StoreModel.chron_eq, List.map_map, Function.comp_def, named,
      FvapiProof.Store.Formats.ref_value_exact]
    rfl
  · rw [FvapiProof.Store.Formats.field_equal, names.answers]
    refine historyAt (st := .answers) streams.answers.read (streams.answers.items.trans ?_)
    have named : ∀ caller id, modelAddress root.data.address (.answer caller id) =
        Convert.record (root.data.address (.answer caller id)) := fun caller id =>
      mapping (.answer caller id)
    simp only [toState, FvapiSpec.StoreModel.chron_eq, List.map_map, Function.comp_def, named,
      FvapiProof.Store.Formats.ref_value_exact]
    rfl
  · rw [FvapiProof.Store.Formats.field_equal, names.changes]
    refine historyAt (st := .changes) streams.changes.read (streams.changes.items.trans ?_)
    have named : ∀ caller id revision, modelAddress root.data.address (.row caller id revision) =
        Convert.record (root.data.address (.row caller id revision)) := fun caller id revision =>
      mapping (.row caller id revision)
    simp only [toState, FvapiSpec.StoreModel.chron_eq, List.map_map, Function.comp_def, named,
      FvapiProof.Store.Formats.ref_value_exact]
    rfl
  · intro kind _
    have view : ∀ k : IndexKind, FvapiSpec.Store.ViewRepresentation limits (toState root.state)
        (modelAddress root.data.address) (Convert.world root.data.world)
        (FvapiSpec.StoreModel.toIndexKind k) (field (field g "views") (indexName k)) := fun k =>
      FvapiProof.Store.StartupViews.view_sound inv.valid
        (FvapiProof.Store.K2Covered.view_accepts (inv.covered k) found (inv.tails k) (caps k).1
          (caps k).2)
    rw [FvapiProof.Store.Formats.field_equal, FvapiProof.Store.Formats.field_equal]
    cases kind
    · exact view .entries
    · exact view .entryHeads
    · exact view .spec
    · exact view .digest
    · exact view .subject
    · exact view .rows
    · exact view .openMiss
    · exact view .idempotency

#print axioms driver_recorded
#print axioms demand_recorded
#print axioms genesis_recorded
#print axioms represents

end FvapiProof.Store.WriterRepresent
