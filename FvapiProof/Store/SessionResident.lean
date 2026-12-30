import FvapiProof.Store.CrashClosure
import Fvapi.Store.Session

open private Fvapi.Store.CandidateData.objects Fvapi.Store.CandidateData.logical
  Fvapi.Store.objectAddress Fvapi.Store.logicalAddress from Fvapi.Store.Candidates

/-! U4B, B5: at rest a session keeps its root over the objects of its own closure alone (contract
`docs/contracts/U4B-native.md` R6: `SealedRoot.resident`). Each law of an installed root reads its
data inside that closure ⇒ the root that stays is installed too (`resident_installed`), given that
the chunks + sizes its sidecars name lie below its checkpoints (`Backed`, which every producer of a
root keeps). -/
namespace FvapiProof.Store.SessionResident

open Fvapi.Store FvapiSpec.Store.Formats
open FvapiSpec.StoreModel (toState toStream)
open FvapiSpec.Store (Reachable ClosureValid)
open FvapiProof.Store.LiveExact (LiveExact)
open FvapiProof.Store.LivePin (frozenReads)
open FvapiProof.Store.LiveSeal (Keeps)
open FvapiProof.Store.SnapshotLocal (Agree Within)
open FvapiProof.Store.F2Seal (headItems historyItems_of_head keeps_records)
open FvapiProof.Store.F2History (ReadsDirectory world_admissible)
open FvapiProof.Store.N4Spine (NodeOk NodeStored HeadStored)
open FvapiProof.Store.CrashClosure (closureOf walk_reaches)
open FvapiProof.Store.WriterSeal (Reached)

variable {hash : Fvapi.Store.Hash}

section Reading

variable {law : FvapiSpec.Store.Hash} {data slim : CandidateData}
  {roots : List FvapiSpec.Store.ObjectRef} {state : State} {head : Fvapi.Json.Value}
  {stream : Stream}

/-- The items below a head of a closure are read in every data that has this closure. -/
theorem items_local (closed : ClosureValid law (Convert.world data.world) roots)
    (agree : Agree (Convert.world data.world) (Convert.world slim.world)
      (Reachable (Convert.world data.world) roots)) {items : List Fvapi.Json.Value}
    (within : Within (Convert.world data.world) roots head)
    (plain : FvapiSpec.Store.objectRefOf head = none)
    (read : historyItems? state data.world head stream = some items) :
    historyItems? state slim.world head stream = some items := by
  have shape : HeadLocal head := by
    by_cases shape : HeadLocal head
    · exact shape
    · simp [historyItems?, historyHead?, shape] at read
  exact FvapiProof.Store.Formats.history_items_complete state slim.world (world_admissible slim)
    head shape stream items (FvapiProof.Store.SnapshotLocal.history_transfer agree closed within
      plain (FvapiProof.Store.Formats.history_items_sound state data.world head stream items read))

/-- The same for the head itself, its directory + its items. -/
theorem head_local (closed : ClosureValid law (Convert.world data.world) roots)
    (agree : Agree (Convert.world data.world) (Convert.world slim.world)
      (Reachable (Convert.world data.world) roots)) (fewer : Keeps slim data) {selected : Head}
    (within : Within (Convert.world data.world) roots head)
    (plain : FvapiSpec.Store.objectRefOf head = none)
    (read : historyHead? state data.world head stream = some selected) :
    historyHead? state slim.world head stream = some selected ∧
      headItems slim.world selected = headItems data.world selected := by
  have items := items_local closed agree within plain (historyItems_of_head read)
  cases found : historyHead? state slim.world head stream with
  | none => simp [historyItems?, found] at items
  | some other =>
    have again := FvapiProof.Store.K2Covered.historyHead_mono (fun _ _ => keeps_records fewer)
      (world_admissible data) (fun _ _ same => same) found
    rw [read] at again
    obtain rfl := Option.some.inj again
    rw [historyItems_of_head found] at items
    exact ⟨rfl, Option.some.inj items⟩

/-- A tree the writer holds is held in a smaller data that reads it. -/
theorem nodes_local {founder : String} (fewer : Keeps slim data) {d : Directory}
    (stored : NodeStored founder hash data d) (reads : ReadsDirectory slim.world d) :
    NodeStored founder hash slim d := by
  have one : ∀ {node : Directory} {payload : Fvapi.Json.Value}, NodeOk founder hash data node →
      slim.world.records node.ref.erase = some payload → NodeOk founder hash slim node := by
    intro node payload ok found
    obtain ⟨is, valid, decodes, held⟩ := FvapiProof.Store.N4Spine.putRecord_held ok
    have here : ∃ bytes, slim.observe (objectKey (.record node.ref.erase)) = .bytes bytes := by
      unfold CandidateData.world at found
      unfold CandidateData.observe
      cases seen : (Fvapi.Store.CandidateData.objects slim).get?
          (Fvapi.Store.objectAddress (objectKey (.record node.ref.erase))) with
      | none =>
        dsimp only at found
        rw [seen] at found
        cases found
      | some bytes => exact ⟨bytes, rfl⟩
    obtain ⟨bytes, there⟩ := here
    have same := fewer _ _ there
    rw [held, SourceRead.bytes.injEq] at same
    subst same
    rw [is] at valid there
    unfold NodeOk
    rw [is]
    exact FvapiProof.Store.N4Spine.putRecord_of_held valid decodes there
  induction stored with
  | leaf ok =>
    cases reads with
    | leaf found => exact .leaf (one ok found)
  | branch ok _ ih =>
    cases reads with
    | branch found _ below =>
      exact .branch (one ok found) fun child inside => ih child inside (below child inside)

theorem stored_local {founder : String} (fewer : Keeps slim data) {selected : Head}
    (stored : HeadStored hash founder data selected)
    (read : historyHead? state slim.world head stream = some selected) :
    HeadStored hash founder slim selected := by
  refine ⟨stored.1, fun d inside => ?_⟩
  rcases FvapiProof.Store.F2Seal.historyHead_facts read with empty | ⟨other, whole, found, -⟩
  · rw [empty] at inside
    cases inside
  · rw [whole] at inside
    obtain rfl := Option.some.inj inside
    exact nodes_local fewer (stored.2 _ (by rw [whole]; rfl))
      (FvapiProof.Store.F2Seal.readsDirectory_of_at _ _ 8 _ _ found)

/-- Data that read an object alike read its record alike. -/
theorem records_same {a b : CandidateData} {reference : AnyRecordRef}
    (same : a.observe (objectKey (.record reference)) =
      b.observe (objectKey (.record reference))) :
    a.world.records reference = b.world.records reference := by
  unfold CandidateData.observe at same
  unfold CandidateData.world
  dsimp only
  cases first : (Fvapi.Store.CandidateData.objects a).get?
      (Fvapi.Store.objectAddress (objectKey (.record reference))) <;>
    cases second : (Fvapi.Store.CandidateData.objects b).get?
      (Fvapi.Store.objectAddress (objectKey (.record reference))) <;>
    rw [first, second] at same <;> cases same <;> rfl

theorem head_plain (selected : Head) :
    FvapiSpec.Store.objectRefOf (headValue selected) = none := by
  rw [← FvapiProof.Store.Formats.object_ref_of, headValue,
    FvapiProof.Store.WriterSound.object_plain (by cases selected.root <;> simp)]
  rfl

end Reading

section Resident

variable {root : SealedRoot}

section Closure

variable (exact : LiveExact hash root.data.observe root.live root.reference)
include exact

/-- The root that stays = the root over the objects its closure walk reads. -/
theorem resident_data :
    root.resident.data = root.data.restrict (frozenReads hash root) := by
  have same : (Fvapi.Store.CandidateData.objects (root.data.over root.live.backing)) =
      Fvapi.Store.CandidateData.objects (root.data.restrict (frozenReads hash root)) :=
    Std.ExtTreeMap.ext_getElem? fun {address} => by
      have here := FvapiProof.Store.LivePin.pin_get exact address
      simpa only [Std.ExtTreeMap.get?_eq_getElem?] using here
  show root.data.over root.live.backing = _
  unfold CandidateData.over CandidateData.restrict at same ⊢
  exact congrArg (fun objects => { root.data with objects := objects }) same

theorem resident_observe (key : ObjectKey) : root.resident.data.observe key =
    if key ∈ frozenReads hash root then root.data.observe key else .missing := by
  rw [resident_data exact, FvapiProof.Store.LiveUse.restrict_observe]

/-- It holds nothing that the root does not hold. -/
theorem resident_fewer : Keeps root.resident.data root.data := by
  intro key bytes held
  rw [resident_observe exact] at held
  split at held
  · exact held
  · cases held

theorem resident_selected {key : ObjectKey} (selected : ∃ bytes, closureOf root key bytes) :
    root.resident.data.observe key = root.data.observe key := by
  rw [resident_observe exact, ite_eq_left
    ((FvapiProof.Store.CrashClosure.closure_reads exact).mpr selected)]

theorem resident_reads {reference : FvapiSpec.Store.ObjectRef}
    (reached : Reachable (Convert.world root.data.world)
      [Convert.object (.record root.reference)] reference) :
    root.resident.data.observe (Convert.keyBack (FvapiSpec.Store.objectKey reference)) =
      root.data.observe (Convert.keyBack (FvapiSpec.Store.objectKey reference)) := by
  have inside : Convert.keyBack (FvapiSpec.Store.objectKey reference) ∈ frozenReads hash root :=
    ((walk_reaches exact).1 _).mpr ⟨_, reached, rfl⟩
  rw [resident_observe exact, ite_eq_left inside]

/-- The two data agree on the whole closure. -/
theorem resident_agree :
    Agree (Convert.world root.data.world) (Convert.world root.resident.data.world)
      (Reachable (Convert.world root.data.world) [Convert.object (.record root.reference)]) := by
  have first := FvapiProof.Store.WriterLogical.data_source_world root.data
  have second := FvapiProof.Store.WriterLogical.data_source_world root.resident.data
  have bytes : ∀ reference, Reachable (Convert.world root.data.world)
      [Convert.object (.record root.reference)] reference →
      (Convert.world root.data.world).bytes reference =
        (Convert.world root.resident.data.world).bytes reference := by
    intro reference reached
    rw [first.bytes, second.bytes, resident_reads exact reached]
  refine ⟨bytes, fun reference reached => Option.ext fun payload => ?_⟩
  rw [first.records, second.records, bytes _ reached]

theorem resident_record {reference : AnyRecordRef} (reached : Reached root (.record reference)) :
    root.resident.data.world.records reference = root.data.world.records reference := by
  have same := (resident_agree exact).records _ reached
  simpa [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using same.symm

theorem resident_reaches {reference : FvapiSpec.Store.ObjectRef} :
    Reachable (Convert.world root.resident.data.world)
        [Convert.object (.record root.reference)] reference ↔
      Reachable (Convert.world root.data.world)
        [Convert.object (.record root.reference)] reference :=
  ⟨FvapiProof.Store.SnapshotLocal.reach_backward (resident_agree exact),
    FvapiProof.Store.SnapshotLocal.reach_forward (resident_agree exact)⟩

/-- The same objects are selected, with the same bytes. -/
theorem resident_closure (key : ObjectKey) (bytes : Fvapi.Store.Bytes) :
    closureOf root.resident key bytes ↔ closureOf root key bytes := by
  constructor
  · rintro ⟨⟨reference, reached, same⟩, held⟩
    exact ⟨⟨reference, (resident_reaches exact).mp reached, same⟩, resident_fewer exact _ _ held⟩
  · rintro ⟨⟨reference, reached, same⟩, held⟩
    refine ⟨⟨reference, (resident_reaches exact).mpr reached, same⟩, ?_⟩
    rw [← same, resident_reads exact reached, same]
    exact held

/-- The live set is exact for the data that stay. -/
theorem resident_live :
    LiveExact hash root.resident.data.observe root.live root.reference := by
  have still := resident_observe exact
  obtain ⟨final, reads, keys, visited, same, E⟩ := exact
  have readsIs : frozenReads hash root = reads := by
    unfold frozenReads
    rw [visited]
  rw [readsIs] at still
  have trace := (FvapiProof.Store.Traversal.visit_list_exact hash root.data.observe []
    [.record root.reference] (.ok final) reads).mp visited
  refine ⟨final, reads, keys, (FvapiProof.Store.Traversal.visit_list_exact hash _ []
    [.record root.reference] (.ok final) reads).mpr
      (FvapiProof.Store.StartupVisit.visit_list_agree _ _ _ _ _ _ _ trace fun key inside => ?_),
    same, { E with entry := fun key entry found => ?_, backing := fun key => ?_ }⟩
  · obtain ⟨own, member, rfl⟩ := List.mem_map.mp inside
    rw [FvapiProof.Store.Formats.key_roundtrip_prod, still, ite_eq_left member]
  · obtain ⟨keyIs, bytes, value, observed, read, edges⟩ := E.entry key entry found
    refine ⟨keyIs, bytes, value, ?_, read, edges⟩
    rw [still, ite_eq_left ((same key).mp ((E.support key).mp ⟨entry, found⟩))]
    exact observed
  · rw [E.backing key]
    by_cases inside : key ∈ keys
    · simp only [inside, ↓reduceIte]
      rw [still, ite_eq_left ((same key).mp inside)]
    · simp only [inside, ↓reduceIte]

end Closure

section Backed

open FvapiProof.Store.WriterInstalled (Installed ceilings)
open FvapiProof.Store.K2Covered (CheckpointStored ViewStored)
open FvapiProof.Store.F2Consumers (SourceMatches ChunkHistory)

/-- `reference` lies below the checkpoint of its kind. -/
def Below (root : SealedRoot) (kind : IndexKind) (reference : AnyRecordRef) : Prop :=
  ∃ c, (root.layout.views.get kind).checkpoint = some c ∧
    Reachable (Convert.world root.data.world) [Convert.object (.record c)]
      (Convert.object (.record reference))

/-- What a root's sidecars name lies below its checkpoints: the stored chunk that a part still
equals, the chunk whose size is remembered. -/
structure Backed (root : SealedRoot) : Prop where
  chunks : ∀ (kind : IndexKind) (key : List KeyAtom) (part : IndexPart) (reference : AnyRecordRef),
    (root.chunks.get kind).parts[key]? = some part → part.ref = some reference →
      Below root kind reference
  sizes : ∀ (kind : IndexKind) (digest : String) (count : Nat),
    (root.sizes.get kind).get? digest = some count →
      ∃ reference, reference.digest.hex = digest ∧ Below root kind reference

section Installed

variable (inv : Installed hash root)
include inv

/-- What an installed root's generation names: its four heads, its checkpoints. -/
theorem installed_pieces :
    (∀ selected ∈ [root.layout.authority, root.layout.requests, root.layout.answers,
        root.layout.changes], Within (Convert.world root.data.world)
          [Convert.object (.record root.reference)] (headValue selected)) ∧
      ∀ kind c, (root.layout.views.get kind).checkpoint = some c → Reached root (.record c) := by
  have closed := FvapiProof.Store.WriterSeal.live_closure inv.live
  refine ⟨?_, (FvapiProof.Store.WriterSeal.root_pieces closed inv.recorded.selected inv.authority
    inv.recorded.streams).2⟩
  obtain ⟨-, g, found, names⟩ := inv.recorded.selected
  have top : Reachable (Convert.world root.data.world) [Convert.object (.record root.reference)]
      (.record (Convert.record root.reference)) := .root (List.mem_singleton.mpr rfl)
  have found' : (Convert.world root.data.world).records (Convert.record root.reference) =
      some g := by
    simpa [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using found
  have plain := FvapiProof.Store.SnapshotLocal.reached_plain closed top found'
  have fields : ∀ name, name ≠ "previous" → Within (Convert.world root.data.world)
      [Convert.object (.record root.reference)] (field g name) := by
    intro name named
    rw [← FvapiProof.Store.Formats.field_equal]
    exact FvapiProof.Store.SnapshotLocal.within_payload_field top found' plain named
  intro selected member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rw [← names.authority]
    exact fields _ (by decide)
  · rw [← names.requests]
    exact fields _ (by decide)
  · rw [← names.answers]
    exact fields _ (by decide)
  · rw [← names.changes]
    exact fields _ (by decide)

theorem below_reached {kind : IndexKind} {reference : AnyRecordRef}
    (below : Below root kind reference) : Reached root (.record reference) := by
  obtain ⟨c, viewIs, reached⟩ := below
  exact FvapiProof.Store.WriterLogical.reach_mono (fun r member => by
    rw [List.mem_singleton.mp member]
    exact (installed_pieces inv).2 kind c viewIs) reached

theorem resident_at {reference : AnyRecordRef} (reached : Reached root (.record reference)) :
    root.resident.data.observe (objectKey (.record reference)) =
      root.data.observe (objectKey (.record reference)) := by
  have same := resident_reads inv.live reached
  rwa [← FvapiProof.Store.Formats.key_back_of_object,
    FvapiProof.Store.Formats.object_roundtrip_prod] at same

/-- A checkpoint is read within the closure alone. -/
theorem checkpoint_resident {kind : IndexKind} (stored : CheckpointStored root kind
    (root.layout.views.get kind)) :
    CheckpointStored root.resident kind (root.layout.views.get kind) := by
  rcases stored with empty | ⟨c, checkpoint, viewIs, cKind, present, indexAt, operationAt, source,
    chunks, occupancy⟩
  · exact .inl empty
  have closed := FvapiProof.Store.WriterSeal.live_closure inv.live
  have agree := resident_agree inv.live
  have here := (installed_pieces inv).2 kind c viewIs
  have present' : (Convert.world root.data.world).records (Convert.record c) =
      some checkpoint := by
    simpa [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using present
  have admissible := FvapiProof.Store.SnapshotLocal.admissible_of_reached closed here present'
  rw [show (Convert.record c).kind = .indexCheckpoint by
    simp only [Convert.record, cKind]; rfl] at admissible
  have plain := FvapiProof.Store.SnapshotLocal.payload_plain admissible
  have sourceWithin := FvapiProof.Store.SnapshotLocal.within_payload_field here present' plain
    (name := "source") (by decide)
  have sourcePlain : FvapiSpec.Store.objectRefOf (FvapiSpec.Store.field checkpoint "source") =
      none := FvapiProof.Store.SnapshotLocal.field_plain admissible.1
    (List.mem_of_getElem? (i := 2) rfl) (by decide)
  have authorityWithin := FvapiProof.Store.SnapshotLocal.within_field (name := "authority")
    sourceWithin sourcePlain
  have authorityPlain : FvapiSpec.Store.objectRefOf (FvapiSpec.Store.field
      (FvapiSpec.Store.field checkpoint "source") "authority") = none :=
    FvapiProof.Store.SnapshotLocal.nested_plain admissible.1 (List.mem_of_getElem? (i := 2) rfl)
      (List.mem_of_getElem? (i := 1) rfl) (by decide)
  have chunksWithin := FvapiProof.Store.SnapshotLocal.within_payload_field here present' plain
    (name := "chunks") (by decide)
  have chunksPlain : FvapiSpec.Store.objectRefOf (FvapiSpec.Store.field checkpoint "chunks") =
      none := FvapiProof.Store.SnapshotLocal.field_plain admissible.1
    (List.mem_of_getElem? (i := 3) rfl) (by decide)
  simp only [FvapiProof.Store.Formats.field_equal] at authorityWithin authorityPlain
  simp only [FvapiProof.Store.Formats.field_equal] at chunksWithin chunksPlain
  refine .inr ⟨c, checkpoint, viewIs, cKind, (resident_record inv.live here).trans present,
    indexAt, operationAt, items_local closed agree authorityWithin authorityPlain source,
    items_local closed agree chunksWithin chunksPlain chunks, fun h d read rootIs => ?_⟩
  exact occupancy h d (FvapiProof.Store.K2Covered.historyHead_mono
    (fun _ _ => keeps_records (resident_fewer inv.live)) (world_admissible root.data)
    (fun _ _ same => same) read) rootIs

/-- What the state's authority names is read within the closure alone. -/
theorem replayable_resident :
    FvapiProof.Store.WriterLoop.Replayable hash root.state root.resident.data := by
  have agree := resident_agree inv.live
  have replayed := inv.recorded.replayable
  have valid : (⟨100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100⟩ :
      FvapiSpec.Store.Limits).Valid := by
    simp [FvapiSpec.Store.Limits.Valid, FvapiSpec.Store.maxNumber]
  have named := FvapiProof.Store.SnapshotLocal.roots_reachable (inv.represents_ceilings valid)
  rw [FvapiProof.Store.WriterRepresent.generationRef_erase inv.recorded.selected.1] at named
  have sub : ∀ r, Reachable (Convert.world root.data.world)
      (FvapiProof.Store.WriterLogical.rootRefs (toState root.state)
        (FvapiProof.Store.StartupSound.modelAddress root.data.address)) r →
      Reachable (Convert.world root.data.world) [Convert.object (.record root.reference)] r :=
    fun r => FvapiProof.Store.WriterLogical.reach_mono fun x member => by
      obtain ⟨logical, inside, rfl⟩ := List.mem_map.mp member
      exact named logical inside
  exact ⟨replayed.committed, replayed.replayed,
    replayed.logical.1.carry replayed.committed.1 replayed.logical.2
      (FvapiProof.Store.StartupStep.Grows.refl _) rfl (fun _ _ => rfl)
      ⟨fun r reached => agree.bytes r (sub r reached),
        fun r reached => agree.records r (sub _ reached)⟩ rfl, replayed.logical.2⟩

/-- The graph below the generation is sound within the closure alone. -/
theorem sound_resident : FvapiProof.Store.WriterSeal.SoundAt hash root.state root.resident.data
    (.record root.reference) := by
  have closed := FvapiProof.Store.WriterSeal.live_closure inv.live
  have agree := resident_agree inv.live
  intro reference reached payload present
  have back := FvapiProof.Store.SnapshotLocal.reach_backward agree reached
  have there : (Convert.world root.data.world).records reference = some payload := by
    rw [agree.records _ back]
    exact present
  obtain ⟨cross, owner⟩ := inv.recorded.sound reference back payload there
  exact ⟨FvapiProof.Store.SnapshotLocal.cross_transfer agree closed back there cross, owner⟩

/-- An installed root over the objects of its own closure is installed. -/
theorem resident_installed (backed : Backed root) : Installed hash root.resident := by
  have closed := FvapiProof.Store.WriterSeal.live_closure inv.live
  have agree := resident_agree inv.live
  have fewer := resident_fewer inv.live
  obtain ⟨within, -⟩ := installed_pieces inv
  have top : Reached root (.record root.reference) := .root (List.mem_singleton.mpr rfl)
  obtain ⟨kindIs, g, found, names⟩ := inv.recorded.selected
  have found' := (resident_record inv.live top).trans found
  have heads : ∀ {selected : Head} {stream : Stream}, selected ∈ [root.layout.authority,
      root.layout.requests, root.layout.answers, root.layout.changes] →
      historyHead? root.state root.data.world (headValue selected) stream = some selected →
      historyHead? root.state root.resident.data.world (headValue selected) stream =
          some selected ∧
        headItems root.resident.data.world selected = headItems root.data.world selected :=
    fun member read => head_local closed agree fewer (within _ member) (head_plain _) read
  have authority := heads (by simp) inv.authority.head
  have requests := heads (by simp) inv.recorded.streams.requests.read
  have answers := heads (by simp) inv.recorded.streams.answers.read
  have changes := heads (by simp) inv.recorded.streams.changes.read
  have clean : FvapiProof.Store.K2Clean.CleanRefs root.state.founder hash root.chunks
      root.resident.data := by
    intro kind key part at' reference refIs
    obtain ⟨is, valid, decodes, bound, held⟩ := inv.clean kind key part at' reference refIs
    exact ⟨is, valid, decodes, bound, (resident_at inv (below_reached inv
      (backed.chunks kind key part reference at' refIs))).trans held⟩
  have sizes : FvapiProof.Store.K2Sizes.SizesStored root.sizes root.resident.data := by
    intro kind digest count known
    obtain ⟨r, p, rKind, digestIs, record, length⟩ := inv.sizes kind digest count known
    obtain ⟨reference, named, below⟩ := backed.sizes kind digest count known
    have key : objectKey (.record r) = objectKey (.record reference) := by
      have digests : r.digest = reference.digest := by
        cases first : r.digest
        cases second : reference.digest
        rw [first] at digestIs
        rw [second] at named
        exact congrArg _ (digestIs.trans named.symm)
      simp only [objectKey, digests]
    have same := resident_at inv (below_reached inv below)
    rw [← key] at same
    exact ⟨r, p, rKind, digestIs, (records_same same).trans record, length⟩
  have run : FvapiProof.Store.FrozenRun.OnRun hash root.resident :=
    FvapiProof.Store.FrozenRun.onRun_of (.kept inv.run (by
      show (root.state, root.resident.data, root.layout, root.reference, root.current) = _
      rw [resident_data inv.live]
      rfl))
  exact ⟨⟨⟨inv.valid, inv.chunks, clean, inv.roots, ⟨inv.spine.1,
      fun flag => stored_local fewer (inv.spine.2.1 flag) authority.1,
      fun flag => stored_local fewer (inv.spine.2.2.1 flag) requests.1,
      fun flag => stored_local fewer (inv.spine.2.2.2.1 flag) answers.1,
      fun flag => stored_local fewer (inv.spine.2.2.2.2 flag) changes.1⟩,
      resident_live inv.live, inv.gens, inv.rows, inv.tails,
      ⟨⟨kindIs, g, found', names.authority⟩, authority.1,
        items_local closed agree (within root.layout.authority (by simp)) (head_plain _)
          inv.authority.items⟩,
      fun kind => ⟨⟨g, found', names.views kind⟩, checkpoint_resident inv (inv.covered kind).2⟩,
      sizes, inv.delivery⟩, run, inv.positions, inv.points, inv.facts, inv.basis⟩,
    ⟨replayable_resident (root := root) inv,
      ⟨⟨requests.1, requests.2.trans inv.recorded.streams.requests.items⟩,
        ⟨answers.1, answers.2.trans inv.recorded.streams.answers.items⟩,
        ⟨changes.1, changes.2.trans inv.recorded.streams.changes.items⟩⟩,
      ⟨kindIs, g, found', names⟩, sound_resident (root := root) inv⟩, inv.control⟩

end Installed

section Producers

open FvapiProof.Store.History (headBlocks)
open FvapiProof.Store.K2Clean (blocksOf)

/-- The blocks below a head of a closure lie in the closure. -/
theorem blocks_reached {law : FvapiSpec.Store.Hash} {W : World}
    {roots : List FvapiSpec.Store.ObjectRef} (closed : ClosureValid law (Convert.world W) roots)
    {state : State} {head : Fvapi.Json.Value} {stream : Stream} {selected : Head}
    (within : Within (Convert.world W) roots head)
    (plain : FvapiSpec.Store.objectRefOf head = none)
    (read : historyHead? state W head stream = some selected) :
    ∀ block ∈ headBlocks selected, Reachable (Convert.world W) roots
      (Convert.object (.record block.ref)) := by
  intro block member
  rcases FvapiProof.Store.F2Seal.historyHead_facts read with empty | ⟨d, whole, found, -⟩
  · rw [empty] at member
    simp [headBlocks] at member
  · have rootIs : selected.root = some d := by rw [whole]
    have rootAt := ((FvapiProof.Store.F2Startup.historyHead_value read).2.2.2 d rootIs).2.2.1
    have top : Reachable (Convert.world W) roots (.record (Convert.record d.ref.erase)) := by
      have below := FvapiProof.Store.SnapshotLocal.within_field (name := "root") within plain
      rw [FvapiProof.Store.Formats.field_equal, rootAt] at below
      refine FvapiProof.Store.SnapshotLocal.within_ref below ?_
      rw [← FvapiProof.Store.Formats.object_ref_of, FvapiProof.Store.Formats.object_ref_value]
      rfl
    obtain ⟨-, -, -, stored⟩ :=
      FvapiProof.Store.Formats.directory_at_sound 8 W stream d.ref d found
    have below := (FvapiProof.Store.SnapshotLocal.directory_transfer
      (FvapiProof.Store.SnapshotLocal.agree_refl (w := Convert.world W)) closed stored
      (by simpa [Convert.object] using top)).2
    rw [FvapiProof.Store.Formats.directory_flatten_exact] at below
    have inside : block ∈ d.flatten := by
      unfold headBlocks at member
      rw [rootIs] at member
      simpa using member
    exact below _ (List.mem_map_of_mem inside)

/-- A checkpoint of an installed root, its own closure + the head of its chunks. -/
theorem checkpoint_below (inv : Installed hash root) {kind : IndexKind} {c : AnyRecordRef}
    (viewIs : (root.layout.views.get kind).checkpoint = some c) :
    ∃ checkpoint, root.data.world.records c = some checkpoint ∧
      ClosureValid (Convert.hash hash) (Convert.world root.data.world)
        [Convert.object (.record c)] ∧
      Within (Convert.world root.data.world) [Convert.object (.record c)]
        (field checkpoint "chunks") ∧
      FvapiSpec.Store.objectRefOf (field checkpoint "chunks") = none := by
  rcases (inv.covered kind).2 with ⟨empty, -⟩ | ⟨c', checkpoint, viewIs', cKind, present, -⟩
  · rw [viewIs] at empty
    cases empty
  rw [viewIs] at viewIs'
  obtain rfl := Option.some.inj viewIs'
  have closed := FvapiProof.Store.WriterLogical.closure_sub
    (FvapiProof.Store.WriterSeal.live_closure inv.live) (xs := [Convert.object (.record c)])
    fun r member => by
      rw [List.mem_singleton.mp member]
      exact (installed_pieces inv).2 kind c viewIs
  have here : Reachable (Convert.world root.data.world) [Convert.object (.record c)]
      (.record (Convert.record c)) := .root (List.mem_singleton.mpr rfl)
  have present' : (Convert.world root.data.world).records (Convert.record c) =
      some checkpoint := by
    simpa [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using present
  have admissible := FvapiProof.Store.SnapshotLocal.admissible_of_reached closed here present'
  rw [show (Convert.record c).kind = .indexCheckpoint by
    simp only [Convert.record, cKind]; rfl] at admissible
  have within := FvapiProof.Store.SnapshotLocal.within_payload_field here present'
    (FvapiProof.Store.SnapshotLocal.payload_plain admissible) (name := "chunks") (by decide)
  have plain : FvapiSpec.Store.objectRefOf (FvapiSpec.Store.field checkpoint "chunks") =
      none := FvapiProof.Store.SnapshotLocal.field_plain admissible.1
    (List.mem_of_getElem? (i := 3) rfl) (by decide)
  rw [FvapiProof.Store.Formats.field_equal] at within plain
  exact ⟨checkpoint, present, closed, within, plain⟩

/-- What lies below a checkpoint stays below it where the data grow + the checkpoint stays. -/
theorem below_carry {before after : SealedRoot} (inv : Installed hash before)
    (keeps : Keeps before.data after.data) {kind : IndexKind} {reference : AnyRecordRef}
    (same : (after.layout.views.get kind).checkpoint = (before.layout.views.get kind).checkpoint)
    (below : Below before kind reference) : Below after kind reference := by
  obtain ⟨c, viewIs, reached⟩ := below
  obtain ⟨-, -, closed, -⟩ := checkpoint_below inv viewIs
  exact ⟨c, same.trans viewIs, FvapiProof.Store.SnapshotLocal.reach_forward
    (FvapiProof.Store.WriterLogical.agree_of_grows closed
      (FvapiProof.Store.WriterLogical.world_grows keeps)) reached⟩

/-- The root that stays is backed as the root was. -/
theorem resident_backed (inv : Installed hash root) (backed : Backed root) :
    Backed root.resident := by
  have carry : ∀ {kind reference}, Below root kind reference →
      Below root.resident kind reference := by
    intro kind reference below
    obtain ⟨c, viewIs, reached⟩ := below
    have agree := resident_agree inv.live
    have sub : ∀ r, Reachable (Convert.world root.data.world) [Convert.object (.record c)] r →
        Reachable (Convert.world root.data.world) [Convert.object (.record root.reference)] r :=
      fun r => FvapiProof.Store.WriterLogical.reach_mono fun x member => by
        rw [List.mem_singleton.mp member]
        exact (installed_pieces inv).2 kind c viewIs
    exact ⟨c, viewIs, FvapiProof.Store.SnapshotLocal.reach_forward
      ⟨fun r here => agree.bytes r (sub r here), fun r here => agree.records r (sub _ here)⟩
      reached⟩
  exact ⟨fun kind key part reference at' refIs =>
    carry (backed.chunks kind key part reference at' refIs), fun kind digest count known =>
      let ⟨reference, named, below⟩ := backed.sizes kind digest count known
      ⟨reference, named, carry below⟩⟩

/-- A part's stored chunk is one of the directory's blocks. -/
theorem part_block (kind : IndexKind) {key : List KeyAtom} {part : IndexPart}
    {reference : AnyRecordRef} (refIs : part.ref = some reference) :
    ∀ (n : Nat) (parts : List (List KeyAtom × IndexPart)), (key, part) ∈ parts →
      ∃ block ∈ blocksOf kind n parts, block.ref = reference
  | n, (k, p) :: rest, member => by
    rcases List.mem_cons.mp member with same | later
    · cases same
      exact ⟨_, List.mem_cons_self, by simp [refIs]⟩
    · obtain ⟨block, inside, same⟩ := part_block kind refIs (n + p.items.length) rest later
      exact ⟨block, List.mem_cons_of_mem _ inside, same⟩

/-- The blocks of the directory that a crossing builds. -/
theorem crossing_blocks (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {kind : IndexKind}
    {parts : List (List KeyAtom × IndexPart)} {head : Head}
    (built : buildDirectory founder hash (.checkpoint kind) (blocksOf kind 0 parts) = .ok head) :
    headBlocks head = blocksOf kind 0 parts := by
  have emptyValid : (⟨.checkpoint kind, 0, 0, none⟩ : Head).Valid :=
    ⟨trivial, .inl ⟨rfl, rfl, rfl⟩⟩
  rw [FvapiProof.Store.K2Directory.buildDirectory_eq shape founder callerValid (.checkpoint kind)
    trivial] at built
  have relation := FvapiProof.Store.F2Seal.appendDirectory_rel shape callerValid emptyValid built
  unfold headBlocks
  simpa using relation.2.2.2.1.symm

/-- A kind whose tail fits goes on from its extended parts. -/
theorem quiet_chunks {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root)
    (kind : IndexKind)
    (quiet : ¬ FvapiProof.Store.K2Seal.Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    root.chunks.get kind = (before.chunks.extend before.state state).get kind := by
  obtain ⟨d4, authority, views, side, d5, -, refreshed, sideIs, -, -, -, -⟩ :=
    FvapiProof.Store.K2Clean.sealBatchChunks_steps sealed
  rw [FvapiProof.Store.K2Seal.refreshViewsChunks_fold] at refreshed
  obtain ⟨mid, out, -, outAt, -, -, sideAt⟩ :=
    FvapiProof.Store.K2Clean.fold_at (k := kind) indexKinds _ _
      FvapiProof.Store.K2Clean.indexKinds_nodup (FvapiProof.Store.TierB.mem_indexKinds kind)
      refreshed
  rw [FvapiProof.Store.K2Seal.refreshKindChunks_quiet quiet] at outAt
  obtain ⟨next, -, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok outAt
  rw [sideIs, sideAt]

/-- A batch's root is backed: a kind that crossed names the chunks of its new checkpoint alone, any
other goes on with chunks of the one it has. -/
theorem batch_backed (shape : FvapiSpec.Store.Formats.HashShape hash) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (inv : Installed hash before) (new : Installed hash root) (backed : Backed before)
    (keeps : Keeps before.data root.data)
    (sealed : sealBatchPoints before.state.founder hash limits before state candidate now =
      .ok root) : Backed root := by
  obtain ⟨a3, a3Ran, rfl⟩ := FvapiProof.Store.A2Points.sealBatchPoints_ok sealed
  obtain ⟨sized, sizedRan, rfl⟩ := FvapiProof.Store.A3Seal.sealBatchA3_ok a3Ran
  rw [FvapiProof.Store.K2Sizes.sealBatchChunksSized_eq
    (fun k => FvapiProof.Store.K2Sizes.partSize_extend inv.clean inv.sizes k)] at sizedRan
  obtain ⟨inner, frozen, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sizedRan
  have callerValid := FvapiProof.Store.G4Step.founder_token inv.valid
  have chunks : ∀ (kind : IndexKind) (key : List KeyAtom) (part : IndexPart)
      (reference : AnyRecordRef), (inner.chunks.get kind).parts[key]? = some part →
        part.ref = some reference → Below inner kind reference := by
    intro kind key part reference at' refIs
    by_cases crossed : FvapiProof.Store.K2Seal.Crosses limits (before.layout.views.get kind)
        (state.authority.drop before.state.authority.length).length
        (tailBytes (eventValue candidate.address)
          (state.authority.drop before.state.authority.length))
    · obtain ⟨c, head, viewIs, every, built, nodes, cIs, held⟩ :=
        FvapiProof.Store.K2Clean.sealBatchChunks_crossing frozen kind crossed
      obtain ⟨head', built', value, decodes⟩ :=
        FvapiProof.Store.F2Consumers.sealBatchChunks_decodes frozen kind crossed
      rw [built] at built'
      obtain rfl := Except.ok.inj built'
      have cKind : c.kind = .indexCheckpoint := by
        rw [cIs]
        rfl
      have record := FvapiProof.Store.F2Consumers.records_of_held cKind held decodes
      have view : (inner.layout.views.get kind).checkpoint = some c := by rw [viewIs]
      obtain ⟨checkpoint, present, closed, within, plain⟩ := checkpoint_below new
        (kind := kind) view
      have same := Option.some.inj (present.symm.trans record)
      rw [same, (FvapiProof.Store.F2Consumers.checkpoint_fields before.state.founder kind state
        inner.layout.authority head).2.2] at within plain
      have parts : ∀ e ∈ (inner.chunks.get kind).parts.toList, ∃ r, e.2.ref = some r ∧
          r.kind = .indexChunk ∧ inner.data.world.records r =
            some (FvapiProof.Store.K2Clean.chunkValue inner.state.founder kind
              inner.data.address e.2.items) := by
        intro e member
        obtain ⟨r, known⟩ := Option.isSome_iff_exists.mp (every e member)
        obtain ⟨is, -, ⟨v, chunkDecodes⟩, -, observed⟩ :=
          new.clean kind e.1 e.2 ((FvapiProof.Store.K2Tree.mem_toList _ e.1 e.2).mp member) r known
        have rKind : r.kind = .indexChunk := by
          rw [is]
          rfl
        exact ⟨r, known, rKind,
          FvapiProof.Store.F2Consumers.records_of_held rKind observed chunkDecodes⟩
      rw [(FvapiProof.Store.G4Step.sealBatchChunks_root frozen).2.1] at parts
      obtain ⟨read, -⟩ := FvapiProof.Store.F2Consumers.chunk_reads (s := inner.state) shape
        callerValid built nodes parts
      obtain ⟨block, inside, named⟩ := part_block kind refIs 0 _
        ((FvapiProof.Store.K2Tree.mem_toList _ key part).mpr at')
      rw [← crossing_blocks shape callerValid built] at inside
      refine ⟨c, view, ?_⟩
      rw [← named]
      exact blocks_reached closed within plain read block inside
    · rw [quiet_chunks frozen kind crossed] at at'
      rcases FvapiProof.Store.K2Clean.kept_sidecar before.chunks before.state state kind key part
        at' with none | ⟨key', old⟩
      · rw [none] at refIs
        cases refIs
      · exact below_carry inv keeps
          (FvapiProof.Store.K2Covered.sealBatchChunks_quietView frozen kind crossed).1
          (backed.chunks kind key' part reference old refIs)
  refine ⟨chunks, fun kind digest count known => ?_⟩
  have known' : ((sizesAfter before inner).get kind).get? digest = some count := known
  rw [FvapiProof.Store.K2Sizes.sizesAfter_get] at known'
  split at known'
  · obtain ⟨key, part, r, at', refIs, named, -⟩ :=
      FvapiProof.Store.K2Sizes.freshSizes_found known'
    exact ⟨r, named, chunks kind key part r at' refIs⟩
  · next same =>
    obtain ⟨reference, named, below⟩ := backed.sizes kind digest count known'
    exact ⟨reference, named, below_carry inv keeps (by simpa using same) below⟩

theorem genesis_backed {founder store : String} {now : Nat}
    (sealed : sealGenesisLive founder hash store now = .ok root) : Backed root := by
  have empty : root.chunks = {} := by
    unfold sealGenesisLive Fvapi.Store.finishLive at sealed
    dsimp only at sealed
    split at sealed
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at sealed
    · obtain ⟨_, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
      obtain ⟨_, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
      simp only [pure, Except.pure, Except.ok.injEq] at sealed
      subst sealed
      rfl
  refine ⟨fun kind key part reference at' _ => ?_, fun kind digest count known => ?_⟩
  · rw [empty] at at'
    cases kind <;> simp [IndexSidecar.get] at at'
  · rw [FvapiProof.Store.K2Sizes.sealGenesisLive_sizes sealed] at known
    cases kind <;> simp [IndexSizes.get] at known

/-- An opened root is backed: its parts start as the blocks of its checkpoints, edits forget the
chunk of the part they touch. -/
theorem startup_backed {limits : Limits} {current : Bytes} {objects : ObjectObservations}
    {reads : List ObjectKey} (opened : startup hash limits current objects = (.ok root, reads)) :
    Backed root := by
  have inv := FvapiProof.Store.WriterInstalled.startup_installed opened
  obtain ⟨value, generation, cache, selected, O⟩ :=
    FvapiProof.Store.K2Covered.startup_opened opened
  obtain ⟨chunksIs, viewsAt⟩ := FvapiProof.Store.K2Startup.reconstruct_chunks O.reconstructed
  refine ⟨fun kind key part reference at' refIs => ?_, fun kind digest count known => ?_⟩
  · rw [chunksIs, FvapiProof.Store.K2Startup.sidecars_get] at at'
    unfold IndexChunks.ofStartup at at'
    rcases FvapiProof.Store.K2Clean.kept_extend kind _ _ _ _ key part at' with none | ⟨k', old⟩
    · rw [none] at refIs
      cases refIs
    obtain ⟨itemsEq, blockFacts⟩ := FvapiProof.Store.K2CleanStartup.view_blocks (viewsAt kind)
    obtain ⟨block, inside, named, -, -⟩ := FvapiProof.Store.K2CleanStartup.ofCovered_parts
      (f := indexItemValue root.data.address) (g := blockItems (cacheWorld cache)) itemsEq.symm
      (fun b member => FvapiProof.Store.K2CleanStartup.block_count (blockFacts b member).2.1) old
    rw [refIs] at named
    obtain rfl := Option.some.inj named
    rw [← O.world] at inside
    unfold FvapiProof.Store.K2Startup.seedBlocks at inside
    split at inside
    · cases inside
    · next c viewIs =>
      obtain ⟨checkpoint, present, closed, within, plain⟩ := checkpoint_below inv viewIs
      rw [present, Option.bind_some] at inside
      split at inside
      · next head read =>
        exact ⟨c, viewIs, blocks_reached closed within plain read block inside⟩
      · cases inside
  · rw [FvapiProof.Store.K2Sizes.startup_sizes opened] at known
    cases kind <;> simp [IndexSizes.get] at known

end Producers

end Backed

end Resident

end FvapiProof.Store.SessionResident
