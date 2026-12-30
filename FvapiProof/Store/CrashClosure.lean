import FvapiProof.Store.CrashImage
import FvapiProof.Store.CrashPublication
import FvapiProof.Store.WriterInstalled

open private Fvapi.Store.CandidateData.objects Fvapi.Store.objectAddress from Fvapi.Store.Candidates

/-! U4B, B5: what an installed root selects (contract `docs/contracts/U4B-native.md` § 4, O2 + O4):
`closureOf` = every object its generation reaches, with the bytes its data hold. The CURRENT of an
installed root + this closure stand for its state (`installed_means`), and a batch's publication
brings all that the root before it does not select already (`published_covers`). -/
namespace FvapiProof.Store.CrashClosure

open Fvapi.Store FvapiSpec.Store.Formats
open FvapiSpec.StoreModel (toBytes fromBytes toState)
open FvapiProof.Store.LiveExact (LiveExact)
open FvapiProof.Store.LivePin (frozenReads)
open FvapiProof.Store.CrashObjects (Named)

variable {hash : Hash}

/-- The objects a root selects: all that its generation reaches, with the bytes its data hold. -/
def closureOf (root : SealedRoot) (key : ObjectKey) (bytes : Fvapi.Store.Bytes) : Prop :=
  (∃ reference, FvapiSpec.Store.Reachable (Convert.world root.data.world)
      [Convert.object (.record root.reference)] reference ∧
    Convert.keyBack (FvapiSpec.Store.objectKey reference) = key) ∧
    root.data.observe key = .bytes bytes

/-- A root's closure walk reads the keys of what its generation reaches, no other; each of these
objects is stored under its name. -/
theorem walk_reaches {data : CandidateData} {live : LiveSet} {top : AnyRecordRef}
    (exact : LiveExact hash data.observe live top) :
    (∀ key, key ∈ (visitList hash data.observe [] [.record top]).2 ↔
      ∃ reference, FvapiSpec.Store.Reachable (Convert.world data.world)
        [Convert.object (.record top)] reference ∧
      Convert.keyBack (FvapiSpec.Store.objectKey reference) = key) ∧
    ∀ reference, FvapiSpec.Store.Reachable (Convert.world data.world)
        [Convert.object (.record top)] reference →
      FvapiSpec.Store.Stored (Convert.hash hash) (Convert.world data.world) reference := by
  obtain ⟨final, reads, keys, visited, -, -⟩ := exact
  have trace := (FvapiProof.Store.Traversal.visit_list_exact hash data.observe []
    [.record top] (.ok final) reads).mp visited
  simp only [Convert.cache, List.map_nil, Except.map, Except.mapError, List.map_cons] at trace
  obtain ⟨rank, bound, good, selected⟩ := FvapiProof.Store.Traversal.visit_list_closed _ _ _
    (FvapiProof.Store.WriterLogical.data_source_world data) [Convert.object (.record top)] []
    (fun _ => 0) 0 (FvapiProof.Store.Traversal.closed_cache_empty _ _ _ _) _
    (fun _ member => .root member) _ _ trace
  rw [visited]
  refine ⟨fun key =>
    ⟨fun inside => ?_, fun ⟨reference, reached, same⟩ => ?_⟩, fun reference reached =>
    (FvapiProof.Store.Traversal.closed_reachable _ _ _ _ _ rank bound good selected reference
      reached).1⟩
  · rw [FvapiProof.Store.LiveClosure.visit_reads_keys visited] at inside
    obtain ⟨entry, held, rfl⟩ := List.mem_map.mp inside
    obtain ⟨reference, -, reached, same⟩ := good.rooted _ (List.mem_map_of_mem held)
    exact ⟨reference, reached, by
      rw [same]
      exact FvapiProof.Store.Formats.key_roundtrip_prod _⟩
  · have black := (FvapiProof.Store.Traversal.closed_reachable _ _ _ _ _ rank bound good selected
      reference reached).2
    have read := FvapiProof.Store.LiveClosure.black_read visited
      (reference := Convert.objectBack reference) (by
        rw [FvapiProof.Store.Formats.object_roundtrip_spec]
        exact black)
    rwa [FvapiProof.Store.Formats.key_back_of_object, same] at read

/-- The closure = the reads of the root's closure walk. -/
theorem closure_reads {root : SealedRoot}
    (exact : LiveExact hash root.data.observe root.live root.reference) {key : ObjectKey} :
    key ∈ frozenReads hash root ↔ ∃ bytes, closureOf root key bytes := by
  constructor
  · intro inside
    obtain ⟨-, -, -, -, held⟩ := FvapiProof.Store.LivePin.exact_reads exact
    obtain ⟨bytes, observed⟩ := held key inside
    exact ⟨bytes, ((walk_reaches exact).1 key).mp inside, observed⟩
  · rintro ⟨-, reached, -⟩
    exact ((walk_reaches exact).1 key).mpr reached

/-- Every selected object has the name of a digest. -/
theorem closure_named {root : SealedRoot}
    (exact : LiveExact hash root.data.observe root.live root.reference) (key : ObjectKey)
    (bytes : Fvapi.Store.Bytes) (selected : closureOf root key bytes) : Named key := by
  obtain ⟨⟨reference, reached, rfl⟩, -⟩ := selected
  obtain ⟨valid, -⟩ := (walk_reaches exact).2 reference reached
  cases reference with
  | blob blob => exact valid.1
  | record record => exact valid.1

section Meaning

open FvapiProof.Store.WriterInstalled

/-- The CURRENT of an installed root + its closure stand for its state, to a reader of any tail. -/
theorem installed_means {root : SealedRoot} (inv : Installed hash root)
    {limits : FvapiSpec.Store.Limits} (valid : limits.Valid) (inode : Nat) :
    FvapiProof.Store.CrashImage.Means (Convert.hash hash) (ceilings limits)
      ⟨inode, root.current.data.toList, closureOf root⟩ (toState root.state) := by
  obtain ⟨value, encoding, selects, number⟩ := inv.control
  have law := FvapiProof.Store.WriterLogical.data_source_world root.data
  refine ⟨_, _, _, value, inv.represents_ceilings valid, encoding, selects, number, law.records,
    fun reference reached => ?_⟩
  rw [FvapiProof.Store.WriterRepresent.generationRef_erase inv.recorded.selected.1] at reached
  obtain ⟨-, bytes, found, -⟩ := (walk_reaches inv.live).2 reference reached
  rw [law.bytes reference] at found
  cases seen : root.data.observe (Convert.keyBack (FvapiSpec.Store.objectKey reference)) with
  | bytes value =>
    exact ⟨value, by rw [law.bytes reference, seen]; rfl, ⟨reference, reached, rfl⟩, seen⟩
  | _ => simp [seen, Convert.source] at found

end Meaning

section Brought

open FvapiProof.Store.CrashPublication (Covers)
open FvapiProof.Store.LiveSeal (Keeps)

/-- Every object that a data's list of keys has a text for. -/
theorem mem_cacheFor {data : CandidateData} {keys : List ObjectKey} {item : CacheEntry} :
    item ∈ data.cacheFor keys → item.key ∈ keys ∧ data.observe item.key = .bytes item.bytes := by
  intro inside
  unfold CandidateData.cacheFor at inside
  obtain ⟨key, member, made⟩ := List.mem_filterMap.mp inside
  obtain ⟨bytes, found, rfl⟩ := Option.map_eq_some_iff.mp made
  refine ⟨List.mem_mergeSort.mp member, ?_⟩
  unfold CandidateData.observe
  rw [found]
  rfl

theorem cacheFor_mem {data : CandidateData} {keys : List ObjectKey} {key : ObjectKey}
    {bytes : Fvapi.Store.Bytes} (inside : key ∈ keys) (held : data.observe key = .bytes bytes) :
    ∃ item ∈ data.cacheFor keys, item.key = key ∧ item.bytes = bytes := by
  unfold CandidateData.observe at held
  cases found : (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress key) with
  | none =>
    rw [found] at held
    cases held
  | some value =>
    rw [found] at held
    simp only [Option.map_some, Option.getD_some, SourceRead.bytes.injEq] at held
    exact ⟨⟨key, value, .black⟩, List.mem_filterMap.mpr ⟨key, List.mem_mergeSort.mpr inside, by
      rw [found]
      rfl⟩, rfl, held⟩

variable {before after root : SealedRoot}

/-- A root's closure = its own generation, the objects its publication writes + what is there. -/
theorem brings_covers {picks : List FvapiProof.Store.CrashStands.Choice} {live : LiveSet}
    (exact : LiveExact hash root.data.observe root.live root.reference)
    (brings : root.fresh = (frozenReads hash root).filter fun key => !live.contains key)
    (there : ∀ key bytes, live.contains key = true → closureOf root key bytes →
      ∃ c ∈ picks, c.objects key bytes) {record : Fvapi.Store.Bytes}
    (generation : root.data.observe (objectKey (.record root.reference)) = .bytes record) :
    Covers picks (root.data.cacheFor (root.fresh.filter fun key =>
        key != objectKey (.record root.reference)))
      (objectKey (.record root.reference)) record (closureOf root) := by
  intro wanted bytes selected
  have here := selected.2
  by_cases top : wanted = objectKey (.record root.reference)
  · subst top
    rw [generation, SourceRead.bytes.injEq] at here
    exact .inr (.inr ⟨rfl, here.symm⟩)
  by_cases held : live.contains wanted = true
  · exact .inl (there _ _ held selected)
  · refine .inr (.inl (cacheFor_mem ?_ here))
    rw [brings]
    simp only [List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact ⟨⟨(closure_reads exact).mpr ⟨bytes, selected⟩, by simpa using held⟩, top⟩

/-- A changed root's closure = the closure of the root before it, its own generation + the objects
its publication writes. -/
theorem published_covers (old : LiveExact hash before.data.observe before.live before.reference)
    (new : LiveExact hash after.data.observe after.live after.reference)
    (keeps : Keeps before.data after.data)
    (brings : after.fresh = (frozenReads hash after).filter fun key => !before.live.contains key)
    {record : Fvapi.Store.Bytes}
    (generation : after.data.observe (objectKey (.record after.reference)) = .bytes record)
    (inode : Nat) :
    Covers [⟨inode, before.current.data.toList, closureOf before⟩]
      (after.data.cacheFor (after.fresh.filter fun key =>
        key != objectKey (.record after.reference)))
      (objectKey (.record after.reference)) record (closureOf after) := by
  refine brings_covers new brings (fun key bytes held selected => ?_) generation
  obtain ⟨keys, E, same, -, -⟩ := FvapiProof.Store.LivePin.exact_reads old
  obtain ⟨there, chosen⟩ := (closure_reads old).mp
    ((same _).mp ((E.support _).mp (FvapiProof.Store.LiveWalk.contains_iff.mp held)))
  have grown := keeps _ _ chosen.2
  rw [selected.2, SourceRead.bytes.injEq] at grown
  subst grown
  exact ⟨_, List.mem_singleton_self _, chosen⟩

/-- A first root brings its whole closure. -/
theorem genesis_brings {founder store : String} {now : Nat}
    (sealed : sealGenesisLive founder hash store now = .ok root) :
    root.fresh = (frozenReads hash root).filter fun key => !({} : LiveSet).contains key := by
  have refines := FvapiProof.Store.LiveSeal.sealGenesisLive_refines founder hash store now
  rw [sealed] at refines
  cases frozenAt : sealGenesis founder hash store now with
  | error failure =>
    rw [frozenAt] at refines
    cases refines
  | ok frozen =>
    rw [frozenAt] at refines
    obtain ⟨projected, refined⟩ := refines
    rwa [(FvapiProof.Store.LiveSeal.sealGenesis_selected frozenAt).trans
      (FvapiProof.Store.LiveWriter.frozenReads_project projected.symm)] at refined

theorem genesis_covers {founder store : String} {now : Nat}
    (exact : LiveExact hash root.data.observe root.live root.reference)
    (sealed : sealGenesisLive founder hash store now = .ok root) {record : Fvapi.Store.Bytes}
    (generation : root.data.observe (objectKey (.record root.reference)) = .bytes record) :
    Covers [] (root.data.cacheFor (root.fresh.filter fun key =>
        key != objectKey (.record root.reference)))
      (objectKey (.record root.reference)) record (closureOf root) :=
  brings_covers exact (genesis_brings sealed) (fun key _ held _ =>
    absurd ((FvapiProof.Store.LiveWriter.same_empty key).mp held) List.not_mem_nil) generation

/-- What a publication writes has the names of digests. -/
theorem brought_named (exact : LiveExact hash root.data.observe root.live root.reference)
    {fresh : ObjectKey → Bool} (brings : root.fresh = (frozenReads hash root).filter fresh)
    {other : ObjectKey → Bool} :
    ∀ item ∈ root.data.cacheFor (root.fresh.filter other), Named item.key := by
  intro item inside
  have member := (mem_cacheFor inside).1
  rw [brings] at member
  obtain ⟨bytes, selected⟩ := (closure_reads exact).mp
    (List.mem_filter.mp (List.mem_filter.mp member).1).1
  exact closure_named exact _ _ selected

theorem filterMap_sublist {α β : Type} {f : α → Option β} {g : β → α}
    (back : ∀ a b, f a = some b → g b = a) : ∀ xs : List α, ((xs.filterMap f).map g).Sublist xs
  | [] => .slnil
  | x :: xs => by
    cases is : f x with
    | none =>
      rw [List.filterMap_cons_none is]
      exact (filterMap_sublist back xs).cons _
    | some b =>
      rw [List.filterMap_cons_some is, List.map_cons, back x b is]
      exact (filterMap_sublist back xs).cons_cons _

/-- It writes each object once. -/
theorem brought_once (exact : LiveExact hash root.data.observe root.live root.reference)
    {fresh : ObjectKey → Bool} (brings : root.fresh = (frozenReads hash root).filter fresh)
    {other : ObjectKey → Bool} :
    ((root.data.cacheFor (root.fresh.filter other)).map CacheEntry.key).Nodup := by
  obtain ⟨-, -, -, once, -⟩ := FvapiProof.Store.LivePin.exact_reads exact
  unfold CandidateData.cacheFor
  refine (filterMap_sublist (fun key item made => ?_) _).nodup
    ((List.mergeSort_perm _ _).nodup_iff.mpr ?_)
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
    rfl
  · rw [brings]
    exact (once.filter _).filter _

/-- A root's generation is stored, under the name of a digest. -/
theorem generation_stored (exact : LiveExact hash root.data.observe root.live root.reference) :
    ∃ record, root.data.observe (objectKey (.record root.reference)) = .bytes record ∧
      Named (objectKey (.record root.reference)) := by
  have member : objectKey (.record root.reference) ∈ frozenReads hash root :=
    ((walk_reaches exact).1 _).mpr ⟨_, .root (List.mem_singleton_self _), by
      rw [← FvapiProof.Store.Formats.key_of_object, FvapiProof.Store.Formats.key_roundtrip_prod]⟩
  obtain ⟨record, selected⟩ := (closure_reads exact).mp member
  exact ⟨record, selected.2, closure_named exact _ _ selected⟩

end Brought

end FvapiProof.Store.CrashClosure
