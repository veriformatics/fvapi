import FvapiProof.Store.StartupSound
import FvapiProof.Store.WriterSound

open private Fvapi.Store.viewValue from Fvapi.Store.Seal

/-! The seal keeps the record laws: everything the new generation reaches is an old piece (reached
by the old generation, carried by growth), a record the seal wrote (its payload is known, its
references are pieces again), or a logical root (its own half). -/
namespace FvapiProof.Store.WriterSeal

open Fvapi.Store FvapiProof.Store.N4Spine FvapiProof.Store.StartupProject FvapiProof.Store.F2Seal
  FvapiProof.Store.F2Authority FvapiProof.Store.K2Clean FvapiProof.Store.LiveSeal
  FvapiProof.Store.WriterSound FvapiProof.Store.K2Covered
open FvapiProof.Store.History (headBlocks headFacts)
open FvapiProof.Store.StartupSound (modelAddress model_mapping)
open FvapiProof.Store.WriterLogical (LogicalRep world_grows data_source_world closure_sub)
open FvapiSpec.StoreModel (toState toLogicalRef)
open FvapiSpec.Store.Formats
open Fvapi.Json (Value)

variable {hash : Fvapi.Store.Hash}

section Records

/-- `Sound` over the writer's own state + data. -/
def SoundAt (hash : Fvapi.Store.Hash) (state : State) (data : CandidateData) (r : ObjectRef) :
    Prop :=
  Sound (Convert.hash hash) (toState state) (Convert.world data.world) (Convert.object r)

/-- A structural record of the writer: the founder's payload + sound references. -/
theorem soundAt_step {state : State} {data : CandidateData} {r : AnyRecordRef} {p : Value}
    (kindIs : r.kind ∈ [Kind.segment, .historyNode, .indexChunk, .indexCheckpoint, .generation])
    (found : data.world.records r = some p) (owner : textAt p "caller_id" = state.founder)
    (edges : ∀ c ∈ payloadEdges r.kind p, SoundAt hash state data c) :
    SoundAt hash state data (.record r) := by
  refine sound_step (r := Convert.record r) (p := p) ?_ ?_ ?_ ?_
  · simpa [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using found
  · show FvapiSpec.Store.CrossRecord _ _ _ (Convert.kind r.kind) p
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kindIs
    rcases kindIs with same | same | same | same | same <;> rw [same] <;> trivial
  · intro _
    rw [FvapiProof.Store.Formats.text_equal]
    exact owner
  · intro c inside
    rw [show (Convert.record r).kind = Convert.kind r.kind from rfl,
      ← FvapiProof.Store.Formats.payload_edges_exact] at inside
    obtain ⟨c', member, rfl⟩ := List.mem_map.mp inside
    exact edges c' member

theorem edges_plain {kind : Kind} (other : kind ≠ .generation) (p : Value) :
    payloadEdges kind p = references p := by
  unfold payloadEdges
  simp only [other, ↓reduceIte]

/-- The writer's own tree over sound blocks is sound. -/
theorem tree_sound {state : State} {data : CandidateData} {d : Directory}
    (stored : NodeStored state.founder hash data d)
    (blocks : ∀ b ∈ d.flatten, SoundAt hash state data (.record b.ref)) :
    SoundAt hash state data (.record d.ref.erase) := by
  induction stored with
  | leaf ok =>
    obtain ⟨kindIs, found⟩ := putRecord_reads ok
    refine soundAt_step (by rw [kindIs]; simp) found
      (by simp [payloadOf, textAt, member_object]) fun c inside => ?_
    rw [kindIs, edges_plain (by simp)] at inside
    obtain ⟨v, member, below⟩ := refs_node inside
    simp only [Directory.childrenValue, List.mem_map] at member
    obtain ⟨b, bIn, rfl⟩ := member
    rw [refs_edge below]
    exact blocks b (by simpa only [Directory.flatten] using bIn)
  | branch ok _ ih =>
    obtain ⟨kindIs, found⟩ := putRecord_reads ok
    refine soundAt_step (by rw [kindIs]; simp) found
      (by simp [payloadOf, textAt, member_object]) fun c inside => ?_
    rw [kindIs, edges_plain (by simp)] at inside
    obtain ⟨v, member, below⟩ := refs_node inside
    simp only [Directory.childrenValue, List.mem_map] at member
    obtain ⟨child, childIn, rfl⟩ := member
    rw [refs_edge below]
    exact ih child childIn fun b inChild => blocks b (by
      simp only [Directory.flatten]
      exact List.mem_flatMap.mpr ⟨child, childIn, inChild⟩)

theorem segment_sound {state : State} {data : CandidateData} {b : Block} {st : Stream}
    {generation : Nat} (kindIs : b.ref.kind = .segment)
    (stamped : StampedAt data.world state.founder st generation b)
    (items : ∀ v ∈ blockItems data.world b, ∀ c ∈ references v, SoundAt hash state data c) :
    SoundAt hash state data (.record b.ref) := by
  obtain ⟨first, last, count, xs, found⟩ := stamped
  refine soundAt_step (by rw [kindIs]; simp) found
    (by simp [segmentValue, textAt, member_object]) fun c inside => ?_
  rw [kindIs, edges_plain (by simp)] at inside
  obtain ⟨v, member, below⟩ := refs_segment inside
  exact items v (by simpa [blockItems, found, segmentValue, arrayAt, member_object] using member) c
    below

/-- A logical root's record is sound by the logical half. -/
theorem name_sound {state : State} {data : CandidateData}
    (rep : LogicalRep (Convert.hash hash) (toState state) (modelAddress data.address)
      (Convert.world data.world)) {l : LogicalRef}
    (member : l ∈ state.authority.flatMap Event.roots) :
    SoundAt hash state data (.record (data.address l)) := by
  rw [FvapiProof.Store.Hist.flatMap_eq] at member
  obtain ⟨e, eIn, lIn⟩ := List.mem_flatMap.mp member
  have sound := logical_sound rep (l := toLogicalRef l) (by
    simp only [toState, FvapiSpec.StoreModel.chron_eq, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨e, eIn, rfl⟩, by
      simp only [FvapiSpec.StoreModel.toEvent, List.mem_map]
      exact ⟨l, lIn, rfl⟩⟩)
  rw [model_mapping] at sound
  exact sound

theorem chunk_sound {state : State} {data : CandidateData}
    (rep : LogicalRep (Convert.hash hash) (toState state) (modelAddress data.address)
      (Convert.world data.world)) {r : AnyRecordRef} {kind : IndexKind} {items : List IndexItem}
    (kindIs : r.kind = .indexChunk)
    (found : data.world.records r = some (chunkValue state.founder kind data.address items))
    (named : ∀ item ∈ items, ∀ l ∈ itemRefs item, l ∈ state.authority.flatMap Event.roots) :
    SoundAt hash state data (.record r) := by
  refine soundAt_step (by rw [kindIs]; simp) found
    (by simp [chunkValue, textAt, member_object]) fun c inside => ?_
  rw [kindIs, edges_plain (by simp)] at inside
  obtain ⟨item, itemIn, l, lIn, rfl⟩ := refs_chunk inside
  exact name_sound rep (named item itemIn l lIn)

end Records

section Pieces

/-- What an appended head reaches: its old pieces, its new nodes + segments. -/
theorem appended_sound (shape : FvapiSpec.Store.Formats.HashShape hash) {state : State}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str state.founder)) {st : Stream}
    (segmented : Segmented st) {generation : Nat} {initial data R : CandidateData}
    {old head : Head} {values : List Value} (valid : old.Valid) (streamIs : old.stream = st)
    (appended : Appended hash state.founder generation initial data old head values)
    (keeps : Keeps data R)
    (oldRoot : ∀ d, old.root = some d → SoundAt hash state R (.record d.ref.erase))
    (oldBlocks : ∀ b ∈ headBlocks old, SoundAt hash state R (.record b.ref))
    (items : ∀ v ∈ values, ∀ c ∈ references v, SoundAt hash state R c) :
    ∀ d, head.root = some d → SoundAt hash state R (.record d.ref.erase) := by
  by_cases empty : values = []
  · subst empty
    have ran := appended.ran
    rw [appendItems_nil] at ran
    simp only [Except.ok.injEq, Prod.mk.injEq] at ran
    rw [← ran.2]
    exact oldRoot
  · obtain ⟨added, relation, -, stamped, itemsAre⟩ :=
      appendItems_blocks shape callerValid segmented valid streamIs appended.ran
    have mono : ∀ r p, data.world.records r = some p → R.world.records r = some p :=
      fun _ _ found => keeps_records keeps found
    have flat : headBlocks old ++ added = headBlocks head := relation.2.2.2.1
    have streamHead : head.stream = st := relation.2.2.1.symm.trans streamIs
    intro d rootIs
    refine tree_sound ((headStored_keeps (appended.nodes empty) keeps).2 d rootIs)
      fun b inside => ?_
    have member : b ∈ headBlocks head := by
      unfold headBlocks
      rw [rootIs]
      simpa using inside
    have kindIs := ((headFacts head relation.2.1).2.2.2.2.2 b member).2.2.2
    rw [streamHead, segmented_kind segmented] at kindIs
    rw [← flat] at member
    rcases List.mem_append.mp member with before | new
    · exact oldBlocks b before
    · obtain ⟨stored, stamp⟩ := stamped b new
      obtain ⟨-, itemsSame⟩ := blockStored_mono mono stored
      refine segment_sound kindIs (stampedAt_mono mono stamp) fun v held => items v ?_
      rw [itemsSame] at held
      rw [← itemsAre]
      exact List.mem_flatMap.mpr ⟨b, new, held⟩

/-- An exact live set's root has a valid closure. -/
theorem live_closure {data : CandidateData} {live : LiveSet} {root : AnyRecordRef}
    (exact_ : FvapiProof.Store.LiveExact.LiveExact hash data.observe live root) :
    FvapiSpec.Store.ClosureValid (Convert.hash hash) (Convert.world data.world)
      [Convert.object (.record root)] := by
  obtain ⟨final, reads, keys, visited, -, -⟩ := exact_
  have trace := (FvapiProof.Store.Traversal.visit_list_exact hash data.observe []
    [.record root] (.ok final) reads).mp visited
  exact Traversal.success_closure _ _ _ (data_source_world data) _ _ _ (by
    simpa only [Convert.cache, List.map_nil, Except.map, Except.mapError, List.map_cons] using
      trace)

open FvapiProof.Store.SnapshotLocal (Within within_ref within_member directory_transfer agree_refl)

/-- What a readable cached head reaches: its root node + every block. -/
theorem head_reached {hash : FvapiSpec.Store.Hash} {W : World}
    {roots : List FvapiSpec.Store.ObjectRef}
    (closed : FvapiSpec.Store.ClosureValid hash (Convert.world W) roots) {s : State} {st : Stream}
    {L : Head} (read : historyHead? s W (headValue L) st = some L)
    (within : Within (Convert.world W) roots (headValue L)) :
    (∀ d, L.root = some d → FvapiSpec.Store.Reachable (Convert.world W) roots
      (Convert.object (.record d.ref.erase))) ∧
    ∀ b ∈ headBlocks L, FvapiSpec.Store.Reachable (Convert.world W) roots
      (Convert.object (.record b.ref)) := by
  have top : ∀ d, L.root = some d → FvapiSpec.Store.Reachable (Convert.world W) roots
      (Convert.object (.record d.ref.erase)) := by
    intro d rootIs
    have plain : FvapiSpec.Store.objectRefOf (headValue L) = none := by
      rw [← FvapiProof.Store.Formats.object_ref_of, headValue, object_plain (by
        rw [rootIs]
        simp)]
      rfl
    refine within_ref (within_member (name := "root") (c := refValue d.ref.erase) within plain
      ?_) ?_
    · rw [FvapiProof.Store.Formats.member_equal, headValue, rootIs, member_object]
      simp
    · rw [← FvapiProof.Store.Formats.object_ref_of, FvapiProof.Store.Formats.object_ref_value]
      rfl
  refine ⟨top, fun b member => ?_⟩
  rcases historyHead_facts read with empty | ⟨d, whole, dirAt, -⟩
  · rw [empty] at member
    simp [headBlocks] at member
  · have rootIs : L.root = some d := by rw [whole]
    obtain ⟨-, -, -, stored⟩ := FvapiProof.Store.Formats.directory_at_sound 8 W st d.ref d dirAt
    have below := (directory_transfer (agree_refl (w := Convert.world W)) closed stored (by
      simpa [Convert.object] using top d rootIs)).2
    rw [FvapiProof.Store.Formats.directory_flatten_exact] at below
    have inside : b ∈ d.flatten := by
      unfold headBlocks at member
      rw [rootIs] at member
      simpa using member
    exact below _ (List.mem_map_of_mem inside)

end Pieces

section Generation

/-- What a root's generation record says of its state + cached layout. -/
structure Names (state : State) (layout : RootLayout) (g : Value) : Prop where
  caller : textAt g "caller_id" = state.founder
  store : textAt g "store_id" = state.store
  number : numberAt g "number" = state.generation
  operation : numberAt g "last_operation" = state.counters.operation
  request : numberAt g "last_request" = state.counters.request
  answer : numberAt g "last_answer" = state.counters.answer
  change : numberAt g "last_change_seq" = state.counters.change
  catalog : numberAt g "catalog_revision" = state.counters.catalog
  authority : field g "authority" = headValue layout.authority
  requests : field g "requests" = headValue layout.requests
  answers : field g "answers" = headValue layout.answers
  changes : field g "changes" = headValue layout.changes
  viewsPlain : objectRefOf (field g "views") = none
  viewPlain : ∀ kind, objectRefOf (field (field g "views") (indexName kind)) = none
  views : ∀ kind, ViewDecodes (field (field g "views") (indexName kind)) (layout.views.get kind)

theorem generation_names (state : State) (layout : RootLayout) (previous : Option AnyRecordRef)
    (now : Nat) : Names state layout
      (Fvapi.Store.generationValue state.founder state layout previous now) := by
  have viewsAre : field (Fvapi.Store.generationValue state.founder state layout previous now)
      "views" = .object (indexKinds.map fun kind =>
        (indexName kind, Fvapi.Store.viewValue (layout.views.get kind))) := by
    unfold Fvapi.Store.generationValue
    cases previous <;> simp [field, optionalValue, member_object]
  constructor
  case viewsPlain =>
    rw [viewsAre]
    refine object_plain fun kv inside => ?_
    obtain ⟨kind, _, rfl⟩ := List.mem_map.mp inside
    cases kind <;> simp [indexName]
  case viewPlain =>
    intro kind
    rw [generation_views]
    unfold Fvapi.Store.viewValue
    refine object_plain ?_
    cases (layout.views.get kind).checkpoint <;> simp [optionalValue]
  case views =>
    intro kind
    rw [generation_views]
    exact viewValue_decodes _
  all_goals
    unfold Fvapi.Store.generationValue
    cases previous <;> simp [textAt, numberAt, field, optionalValue, member_object]

/-- The generation at the root's reference names its state, cached heads + views. -/
structure Selected (root : SealedRoot) : Prop where
  kind : root.reference.kind = .generation
  generation : ∃ g, root.data.world.records root.reference = some g ∧
    Names root.state root.layout g

/-- The root's generation reaches `x`. -/
def Reached (root : SealedRoot) (x : ObjectRef) : Prop :=
  FvapiSpec.Store.Reachable (Convert.world root.data.world)
    [Convert.object (.record root.reference)] (Convert.object x)

open FvapiProof.Store.SnapshotLocal (Within within_ref within_member within_field reached_plain
  within_payload_field)
open FvapiProof.Store.WriterStreams (StreamsStored)

/-- The pieces a root's generation names: its four histories' nodes + blocks, its checkpoints. -/
theorem root_pieces {hash : FvapiSpec.Store.Hash} {root : SealedRoot}
    (closed : FvapiSpec.Store.ClosureValid hash (Convert.world root.data.world)
      [Convert.object (.record root.reference)])
    (selected : Selected root) (authority : AuthorityStored root) (streams : StreamsStored root) :
    (∀ head ∈ [root.layout.authority, root.layout.requests, root.layout.answers,
        root.layout.changes], (∀ d, head.root = some d → Reached root (.record d.ref.erase)) ∧
      ∀ b ∈ headBlocks head, Reached root (.record b.ref)) ∧
    ∀ kind c, (root.layout.views.get kind).checkpoint = some c → Reached root (.record c) := by
  obtain ⟨g, found, names⟩ := selected.generation
  have top : FvapiSpec.Store.Reachable (Convert.world root.data.world)
      [Convert.object (.record root.reference)] (.record (Convert.record root.reference)) :=
    .root (List.mem_singleton.mpr rfl)
  have found' : (Convert.world root.data.world).records (Convert.record root.reference) =
      some g := by
    simpa [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using found
  have plain := reached_plain closed top found'
  have fields : ∀ name, name ≠ "previous" → Within (Convert.world root.data.world)
      [Convert.object (.record root.reference)] (field g name) := by
    intro name named
    rw [← FvapiProof.Store.Formats.field_equal]
    exact within_payload_field top found' plain named
  constructor
  · intro head member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact head_reached closed authority.head (by
        rw [← names.authority]
        exact fields _ (by simp))
    · exact head_reached closed streams.requests.read (by
        rw [← names.requests]
        exact fields _ (by simp))
    · exact head_reached closed streams.answers.read (by
        rw [← names.answers]
        exact fields _ (by simp))
    · exact head_reached closed streams.changes.read (by
        rw [← names.changes]
        exact fields _ (by simp))
  · intro kind c present
    have decodes := (names.views kind).2.2.2
    rw [present] at decodes
    obtain ⟨r, memberIs, shape⟩ := decodes
    have view : Within (Convert.world root.data.world)
        [Convert.object (.record root.reference)] (field (field g "views") (indexName kind)) := by
      rw [← FvapiProof.Store.Formats.field_equal]
      refine within_field (fields _ (by simp)) ?_
      rw [← FvapiProof.Store.Formats.object_ref_of, names.viewsPlain]
      rfl
    refine within_ref (within_member (name := "checkpoint") (c := r) view ?_ ?_) ?_
    · rw [← FvapiProof.Store.Formats.object_ref_of, names.viewPlain kind]
      rfl
    · rw [FvapiProof.Store.Formats.member_equal]
      exact memberIs
    · rw [← FvapiProof.Store.Formats.object_ref_of, shape]
      rfl

end Generation

section Seal

open FvapiProof.Store.WriterStreams (StreamsStored Published)
open FvapiProof.Store.K2Index (Grows mem_index)
open FvapiProof.Store.K2Seal (ChunksExact Crosses)

/-- The checkpoint a crossed kind writes: the founder's record over the new authority head + a
directory of the kind's chunks, whose items name committed objects. -/
theorem crossed_sound (shape : FvapiSpec.Store.Formats.HashShape hash) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (validBefore : (toState before.state).Valid) (valid : (toState state).Valid)
    (grown : Grows before.state state) (exact_ : ChunksExact before.chunks before.state)
    (clean : CleanRefs before.state.founder hash before.chunks before.data)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (indexBound : IndexBound state candidate)
    (sealed : sealBatchChunks before.state.founder hash limits before state candidate
      now = .ok root)
    (founder : root.state.founder = before.state.founder)
    (rep : LogicalRep (Convert.hash hash) (toState root.state) (modelAddress root.data.address)
      (Convert.world root.data.world))
    (authority : ∀ d, root.layout.authority.root = some d →
      SoundAt hash root.state root.data (.record d.ref.erase))
    (kind : IndexKind)
    (crossed : Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    ∀ c, (root.layout.views.get kind).checkpoint = some c →
      SoundAt hash root.state root.data (.record c) := by
  have callerValid := FvapiProof.Store.G4Step.founder_token validBefore
  obtain ⟨c, head, viewIs, directory, stored, checkpointRef, bytes, partsHeld, -, flattenIs⟩ :=
    sealBatchChunks_checkpoint sealed exact_ grown valid clean keeps logical indexBound kind crossed
  obtain ⟨head', directory', value, decodes⟩ :=
    FvapiProof.Store.F2Consumers.sealBatchChunks_decodes sealed kind crossed
  rw [directory] at directory'
  cases directory'
  have cleanRoot := sealBatchChunks_clean sealed exact_ grown valid clean keeps logical indexBound
  obtain ⟨stateIs, -, -⟩ := FvapiProof.Store.G4Step.sealBatchChunks_root sealed
  have cKind : c.kind = .indexCheckpoint := by
    rw [checkpointRef]
    rfl
  have record := FvapiProof.Store.F2Consumers.records_of_held cKind bytes decodes
  have parts : ∀ e ∈ (root.chunks.get kind).parts.toList, ∃ r, e.2.ref = some r ∧
      SoundAt hash root.state root.data (.record r) := by
    intro e member
    obtain ⟨r, refIs, refEq, -, observed⟩ := partsHeld e member
    obtain ⟨-, -, ⟨v, chunkDecodes⟩, -, -⟩ :=
      cleanRoot kind e.1 e.2 ((FvapiProof.Store.K2Tree.mem_toList _ e.1 e.2).mp member) r refIs
    have rKind : r.kind = .indexChunk := by
      rw [refEq]
      rfl
    have held := FvapiProof.Store.F2Consumers.records_of_held rKind observed chunkDecodes
    rw [← founder] at held
    refine ⟨r, refIs, chunk_sound rep rKind held fun item itemIn l lIn => ?_⟩
    have inIndex : item ∈ index state kind := by
      rw [← flattenIs]
      unfold IndexChunks.flatten
      exact List.mem_flatMap.mpr ⟨e, member, itemIn⟩
    rw [stateIs]
    exact FvapiProof.Store.K2CleanStartup.named_root valid
      (FvapiProof.Store.K2CleanStartup.item_refs_named state kind ((mem_index _ _ _).mp inIndex)
        lIn)
  intro c' present
  rw [viewIs] at present
  cases present
  refine soundAt_step (by rw [cKind]; simp) record (by
    rw [founder]
    simp [checkpointValue, textAt, member_object]) fun x inside => ?_
  rw [cKind, edges_plain (by simp)] at inside
  rcases refs_checkpoint inside with ⟨d, rootIs, rfl⟩ | ⟨d, rootIs, rfl⟩
  · exact authority d rootIs
  · have tree := stored d rootIs
    rw [← founder] at tree
    refine tree_sound tree fun b inside => ?_
    rw [checkpoint_flat shape callerValid directory d rootIs] at inside
    have named : ∀ (n : Nat) (es : List (List KeyAtom × IndexPart)),
        (∀ e ∈ es, ∃ r, e.2.ref = some r ∧ SoundAt hash root.state root.data (.record r)) →
        ∀ b ∈ blocksOf kind n es, SoundAt hash root.state root.data (.record b.ref) := by
      intro n es
      induction es generalizing n with
      | nil => intro _ b inside; simp [blocksOf] at inside
      | cons e rest ih =>
        intro each b inside
        obtain ⟨k, p⟩ := e
        simp only [blocksOf, List.mem_cons] at inside
        rcases inside with rfl | later
        · obtain ⟨r, refIs, sound⟩ := each _ (List.mem_cons_self ..)
          have here : p.ref = some r := refIs
          simpa [here] using sound
        · exact ih _ (fun e member => each e (List.mem_cons_of_mem _ member)) b later
    exact named 0 _ parts b inside

/-- The generation a writer puts names its state + layout; over sound pieces it is sound. -/
theorem generation_sound {state : State} {layout : RootLayout} {initial data : CandidateData}
    {reference : AnyRecordRef} {previous : Option AnyRecordRef} {now : Nat}
    (put : initial.putRecord hash .generation
      (Fvapi.Store.generationValue state.founder state layout previous now) =
        .ok (data, reference))
    (heads : ∀ head ∈ [layout.authority, layout.requests, layout.answers, layout.changes],
      ∀ d, head.root = some d → SoundAt hash state data (.record d.ref.erase))
    (views : ∀ kind c, (layout.views.get kind).checkpoint = some c →
      SoundAt hash state data (.record c)) :
    (reference.kind = .generation ∧ ∃ g, data.world.records reference = some g ∧
      Names state layout g) ∧ SoundAt hash state data (.record reference) := by
  obtain ⟨kindIs, found⟩ := putRecord_reads put
  have names := generation_names state layout previous now
  refine ⟨⟨kindIs, _, found, names⟩, ?_⟩
  refine soundAt_step (by rw [kindIs]; simp) found names.caller fun c inside => ?_
  rw [kindIs] at inside
  rcases refs_generation inside with ⟨head, member, d, rootIs, rfl⟩ | ⟨kind, r, present, rfl⟩
  · exact heads head member d rootIs
  · exact views kind r present

/-- The seal keeps the record laws below the generation, whose record names the new root. -/
theorem seal_sound (shape : FvapiSpec.Store.Formats.HashShape hash) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (closed : FvapiSpec.Store.ClosureValid (Convert.hash hash)
      (Convert.world before.data.world) [Convert.object (.record before.reference)])
    (spine : SpineInv hash before) (authority : AuthorityStored before)
    (streams : StreamsStored before) (selected : Selected before)
    (sound : SoundAt hash before.state before.data (.record before.reference))
    (exact_ : ChunksExact before.chunks before.state)
    (clean : CleanRefs before.state.founder hash before.chunks before.data)
    (published : Published before.state state) (founder : state.founder = before.state.founder)
    (grown : Grows before.state state) (keeps : Keeps before.data candidate)
    (logical : LogicalKeeps before.data candidate) (indexBound : IndexBound state candidate)
    (sealed : sealBatchChunks before.state.founder hash limits before state candidate
      now = .ok root)
    (rep : LogicalRep (Convert.hash hash) (toState root.state) (modelAddress root.data.address)
      (Convert.world root.data.world)) :
    Selected root ∧ SoundAt hash root.state root.data (.record root.reference) := by
  have callerValid := FvapiProof.Store.G4Step.founder_token published.old
  obtain ⟨d1, d2, d3, d4, dPre, a1, a2, a3, a4, last, put, stateIs⟩ :=
    sealBatchChunks_streams shape callerValid spine keeps sealed
  have address := sealBatchChunks_address sealed
  have k4 : Keeps d4 root.data := keeps_trans last (putRecord_keeps put)
  have k3 : Keeps d3 root.data := keeps_trans a4.keeps k4
  have k2 : Keeps d2 root.data := keeps_trans a3.keeps k3
  have k1 : Keeps d1 root.data := keeps_trans a2.keeps k2
  have kOld : Keeps before.data root.data := keeps_trans keeps (keeps_trans a1.keeps k1)
  have b1 : d1.address = root.data.address := a1.bindings.trans address.symm
  have b2 : d2.address = root.data.address := a2.bindings.trans b1
  have b3 : d3.address = root.data.address := a3.bindings.trans b2
  have owner : root.state.founder = before.state.founder := by rw [stateIs, founder]
  obtain ⟨heads, checkpoints⟩ := root_pieces closed selected authority streams
  have carry : ∀ x, Reached before x → SoundAt hash root.state root.data x := fun x reached =>
    sound_carry (sound_below sound reached) closed reached
      (by rw [stateIs]; exact published.grows) (by rw [stateIs]; exact founder.symm)
      (world_grows kOld)
  have dropped : ∀ {α : Type} {xs : Hist α} {n : Nat} {x : α}, x ∈ xs.drop n → x ∈ xs.toList := by
    intro α xs n x member
    rw [FvapiProof.Store.Hist.drop_eq] at member
    exact List.mem_of_mem_drop member
  have named : ∀ {l : LogicalRef}, l ∈ state.authority.flatMap Event.roots →
      SoundAt hash root.state root.data (.record (root.data.address l)) := fun {l} member =>
    name_sound rep (by rw [stateIs]; exact member)
  have streamOf : ∀ {st : Stream} {L : Head},
      historyHead? before.state before.data.world (headValue L) st = some L → L.stream = st := by
    intro st L read
    rcases historyHead_facts read with whole | ⟨d, whole, -⟩ <;> rw [whole]
  obtain ⟨⟨validA, validR, validAn, validC⟩, -⟩ := spine
  rw [← owner] at callerValid a1 a2 a3 a4 put
  have oldHead : ∀ head ∈ [before.layout.authority, before.layout.requests, before.layout.answers,
      before.layout.changes], (∀ d, head.root = some d →
        SoundAt hash root.state root.data (.record d.ref.erase)) ∧
      ∀ b ∈ headBlocks head, SoundAt hash root.state root.data (.record b.ref) := fun head member =>
    ⟨fun d rootIs => carry _ ((heads head member).1 d rootIs),
      fun b inside => carry _ ((heads head member).2 b inside)⟩
  have s1 := appended_sound shape callerValid (st := .authority) trivial validA
    (streamOf authority.head) a1 k1 (oldHead _ (by simp)).1 (oldHead _ (by simp)).2 (by
      intro v member c inside
      obtain ⟨e, eIn, rfl⟩ := List.mem_map.mp member
      obtain ⟨l, lIn, rfl⟩ := refs_event inside
      rw [← address]
      refine named ?_
      rw [FvapiProof.Store.Hist.flatMap_eq]
      exact List.mem_flatMap.mpr ⟨e, dropped eIn, lIn⟩)
  have s2 := appended_sound shape callerValid (st := .requests) trivial validR
    (streamOf streams.requests.read) a2 k2 (oldHead _ (by simp)).1 (oldHead _ (by simp)).2 (by
      intro v member c inside
      obtain ⟨a, aIn, rfl⟩ := List.mem_map.mp member
      rw [refs_ref] at inside
      rw [List.mem_singleton.mp inside, b1]
      exact named (WriterStreams.audit_named published.new (dropped aIn)))
  have s3 := appended_sound shape callerValid (st := .answers) trivial validAn
    (streamOf streams.answers.read) a3 k3 (oldHead _ (by simp)).1 (oldHead _ (by simp)).2 (by
      intro v member c inside
      obtain ⟨a, aIn, rfl⟩ := List.mem_map.mp member
      rw [refs_ref] at inside
      rw [List.mem_singleton.mp inside, b2]
      exact named (WriterStreams.answer_named published.new (dropped aIn)))
  have s4 := appended_sound shape callerValid (st := .changes) trivial validC
    (streamOf streams.changes.read) a4 k4 (oldHead _ (by simp)).1 (oldHead _ (by simp)).2 (by
      intro v member c inside
      obtain ⟨r, rIn, rfl⟩ := List.mem_map.mp member
      rw [refs_ref] at inside
      rw [List.mem_singleton.mp inside, b3]
      exact named (WriterStreams.row_named published.new (dropped rIn)))
  have views : ∀ kind c, (root.layout.views.get kind).checkpoint = some c →
      SoundAt hash root.state root.data (.record c) := by
    intro kind c present
    by_cases crossed : Crosses limits (before.layout.views.get kind)
        (state.authority.drop before.state.authority.length).length
        (tailBytes (eventValue candidate.address)
          (state.authority.drop before.state.authority.length))
    · exact crossed_sound shape published.old published.new grown exact_ clean keeps logical
        indexBound sealed owner rep s1 kind crossed c present
    · rw [(sealBatchChunks_quietView sealed kind crossed).1] at present
      exact carry _ (checkpoints kind c present)
  rw [show root.state.founder = state.founder by rw [stateIs]] at put
  obtain ⟨selected, sound⟩ := generation_sound put (fun head member d rootIs => by
      rw [← stateIs]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact s1 d rootIs
      · exact s2 d rootIs
      · exact s3 d rootIs
      · exact s4 d rootIs) (fun kind r present => by rw [← stateIs]; exact views kind r present)
  rw [← stateIs] at selected sound
  exact ⟨⟨selected.1, selected.2⟩, sound⟩

end Seal

end FvapiProof.Store.WriterSeal
