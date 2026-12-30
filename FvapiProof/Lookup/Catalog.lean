import FvapiProof.Lookup.Follow

/-! The catalog + one entry (contract `docs/contracts/U5-lookup.md` L10): of each entry its newest
revision, by the ids; an entry by its id, by its number too. -/
open private Fvapi.Lookup.told from Fvapi.Lookup

namespace FvapiProof.Lookup.Catalog

open Fvapi.Json (Value)
open Fvapi.Store (SealedRoot)
open FvapiSpec.Lookup FvapiSpec.Store FvapiSpec.StoreReads
open FvapiSpec.StoreModel (toEntry toEntryId toState)
open FvapiProof.Lookup.Forms (at_json)
open FvapiProof.Lookup.Lists (entry_at)
open FvapiProof.Store.Formats (field_equal member_equal array_equal)
open FvapiProof.Store

/-! ## The newest revision of an entry -/

theorem entry_at_iff {state : State} (valid : state.Valid) {identity : EntryId} {entry : Entry} :
    entryAt state identity = some entry ↔ entry ∈ state.entries ∧ entry.identity = identity := by
  constructor
  · intro found
    exact ⟨List.mem_of_find?_eq_some found, eq_of_beq (List.find?_some
      (p := fun other : Entry => other.identity == identity) found)⟩
  · rintro ⟨inside, rfl⟩
    exact entry_at valid inside

theorem newest {state : State} {entry : Entry} (inside : entry ∈ state.entries) :
    entry.identity.revision = latestEntryRevision state entry.identity.id ↔
      ∀ other ∈ state.entries, other.identity.id = entry.identity.id →
        other.identity.revision ≤ entry.identity.revision := by
  have among : ∀ other ∈ state.entries, other.identity.id = entry.identity.id →
      other.identity.revision ∈ (state.entries.filter fun other =>
        other.identity.id == entry.identity.id).map fun other => other.identity.revision :=
    fun other there same => List.mem_map.mpr
      ⟨other, List.mem_filter.mpr ⟨there, beq_iff_eq.mpr same⟩, rfl⟩
  have most := (K2Index.foldl_max_le ((state.entries.filter fun other =>
    other.identity.id == entry.identity.id).map fun other => other.identity.revision) 0).2
  unfold latestEntryRevision
  constructor
  · intro is other there same
    rw [is]
    exact most _ (among other there same)
  · intro all
    refine Nat.le_antisymm (most _ (among entry inside rfl)) ?_
    rcases K2Index.foldl_max_cases ((state.entries.filter fun other =>
      other.identity.id == entry.identity.id).map fun other => other.identity.revision) 0 with
        zero | one
    · rw [zero]
      exact Nat.zero_le _
    · obtain ⟨other, there, is⟩ := List.mem_map.mp one
      obtain ⟨there, same⟩ := List.mem_filter.mp there
      rw [← is]
      exact all other there (beq_iff_eq.mp same)

theorem meant_newest {state : State} {id : String} {entry : Entry} : Meant state id none entry ↔
    entry ∈ state.entries ∧ entry.identity = ⟨id, latestEntryRevision state id⟩ := by
  constructor
  · rintro ⟨inside, rfl, all⟩
    refine ⟨inside, ?_⟩
    rw [← (newest inside).mpr all]
  · rintro ⟨inside, is⟩
    have same : entry.identity.id = id := by rw [is]
    subst same
    exact ⟨inside, rfl, (newest inside).mp (by rw [is])⟩

section Root

variable {hash : Fvapi.Store.Hash} {root : SealedRoot}

/-- The root's own index of the newest revisions. -/
theorem head_is (inv : G4Step.RootInv hash root) (id : String) (item : Fvapi.Store.IndexItem) :
    root.chunks.entryHeads.find? [.text id] = some item ↔
      item = .entryHead ⟨id, latestEntryRevision (toState root.state) id⟩ ∧
        ∃ entry ∈ (toState root.state).entries, entry.identity.id = id := by
  obtain ⟨shape, exact⟩ := inv.chunks .entryHeads
  have latest : ∀ id, K2Index.latestIn root.state.entries.toList id =
      latestEntryRevision (toState root.state) id := by
    intro id
    unfold K2Index.latestIn latestEntryRevision
    simp only [toState, List.filter_map, List.map_map]
    rfl
  have there : ∀ id, (∃ entry ∈ root.state.entries.toList, entry.identity.id = id) ↔
      ∃ entry ∈ (toState root.state).entries, entry.identity.id = id := by
    intro id
    constructor
    · rintro ⟨entry, inside, is⟩
      exact ⟨toEntry entry, List.mem_map_of_mem inside, is⟩
    · rintro ⟨entry, inside, is⟩
      obtain ⟨held, among, rfl⟩ := List.mem_map.mp inside
      exact ⟨held, among, is⟩
  rw [show root.chunks.entryHeads = root.chunks.get .entryHeads from rfl,
    K2Index.find?_eq (K2Parts.layout_of_shape shape), K2Index.findItem_some shape.ascending, exact,
    K2Index.mem_index, K2Index.mem_candidates_heads]
  constructor
  · rintro ⟨⟨other, rfl, some'⟩, key⟩
    obtain rfl : other = id := by
      simpa only [Fvapi.Store.indexKey, List.cons.injEq, Fvapi.Store.KeyAtom.text.injEq, and_true]
        using key
    rw [latest]
    exact ⟨rfl, (there other).mp some'⟩
  · rintro ⟨rfl, some'⟩
    exact ⟨⟨id, by rw [latest], (there id).mpr some'⟩, rfl⟩

theorem revision_found (inv : G4Step.RootInv hash root) (valid : (toState root.state).Valid)
    (id : String) (number : Option Nat) (entry : Entry) :
    (Fvapi.Lookup.SealedRoot.revision? root id number).map toEntry = some entry ↔
      Meant (toState root.state) id number entry := by
  have at_ : ∀ identity : Fvapi.Store.EntryId, (root.shelf.entry? identity).map toEntry =
      some entry ↔ entry ∈ (toState root.state).entries ∧ entry.identity = toEntryId identity := by
    intro identity
    rw [(root_shelves inv).entry, Formats.entry_at_exact]
    exact entry_at_iff valid
  unfold Fvapi.Lookup.SealedRoot.revision?
  cases number with
  | some number =>
    dsimp only
    rw [at_]
    refine and_congr_right fun _ => ⟨fun is => by rw [is]; exact ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    rfl
  | none =>
    rw [meant_newest]
    cases found : root.chunks.entryHeads.find? [.text id] with
    | some item =>
      obtain ⟨rfl, -⟩ := (head_is inv id item).mp found
      dsimp only
      rw [at_]
      rfl
    | none =>
      dsimp only [Option.map_none]
      refine ⟨nofun, fun ⟨inside, is⟩ => ?_⟩
      have hit := (head_is inv id _).mpr ⟨rfl, entry, inside, by rw [is]⟩
      rw [found] at hit
      cases hit

end Root

/-! ## What is told of an entry -/

theorem told_is (payload : Value) : Fvapi.Lookup.told payload = entryFields payload := by
  unfold Fvapi.Lookup.told entryFields
  simp only [List.map_cons, List.map_nil, ← field_equal, ← member_equal]
  rfl

theorem described_is (payload : Value) : Fvapi.Lookup.described payload = entryText payload := by
  unfold Fvapi.Lookup.described entryText
  rw [told_is, Reply.bundle_is, Reply.optional_is, ← field_equal, ← member_equal]
  rfl

theorem catalog_text (state : State) (query : Query) (engine number : String) (position : Nat)
    (page : Page) (handle : Option String) : Fvapi.Lookup.catalogReply
      (cursorText state query engine number position page handle) =
        catalogText state.counters.catalog (page.items.map fun item => field item "payload")
          handle := by
  have revision : field (summary state) "catalog_revision" = .int state.counters.catalog := by
    rw [field, summary, at_json]
    rfl
  unfold Fvapi.Lookup.catalogReply catalogText
  rw [← field_equal, ← field_equal, ← array_equal, ← member_equal, Follow.text_snapshot,
    ReadCell.text_items, Follow.text_cursor, revision, List.map_map]
  simp only [told_is, ← field_equal]
  cases handle <;> rfl

theorem catalog_entries (revision : Nat) (payloads : List Value) (cursor : Option String) :
    arrayAt (catalogText revision payloads cursor) "entries" =
      payloads.map fun payload => jsonObject (entryFields payload) := by
  unfold arrayAt catalogText
  rw [at_json]
  rfl

/-! ## The pages in a row -/

section Shown

variable {hash : Hash} {limits : Limits} {S : State} {A : AddressMap} {W : World}
  {r : RecordRef .generation}

/-- An entry is on record with its own payload. -/
theorem entry_record (rep : Representation hash limits S A W r) {entry : Entry}
    (inside : entry ∈ S.entries) : W.records (A (.entry entry.identity)) = some entry.payload := by
  obtain ⟨payload, means, -⟩ := Record.kept rep (SnapshotCollections.entry_logical inside)
  obtain ⟨-, held, -, other, among, named, rfl, -⟩ := means
  rw [held, Record.once_same rep.2.1.1.2.2.2.2.2.2.2.2.1 among inside named]

theorem entries_shown (rep : Representation hash limits S A W r) :
    ∀ {members : List EntryId} {items : List Value},
      (∀ identity ∈ members, ∃ entry, entryAt S identity = some entry) →
      snapshots A W (members.map LogicalRef.entry) items → ∃ entries : List Entry,
        entries.map Entry.identity = members ∧ (∀ entry ∈ entries, entry ∈ S.entries) ∧
        items.map (fun item => field item "payload") = entries.map Entry.payload
  | [], [], _, _ => ⟨[], rfl, nofun, rfl⟩
  | [], _ :: _, _, shown => shown.elim
  | _ :: _, [], _, shown => shown.elim
  | identity :: rest, item :: items, known, shown => by
    obtain ⟨⟨payload, held, rfl⟩, shown⟩ := shown
    obtain ⟨entry, found⟩ := known identity (List.mem_cons_self ..)
    obtain ⟨inside, rfl⟩ := (entry_at_iff rep.2.1.1).mp found
    obtain ⟨entries, named, all, same⟩ := entries_shown rep
      (fun other there => known other (List.mem_cons_of_mem _ there)) shown
    obtain rfl := Option.some.inj ((entry_record rep inside).symm.trans held)
    refine ⟨entry :: entries, by rw [List.map_cons, named], fun other there => ?_, ?_⟩
    · rcases List.mem_cons.mp there with rfl | there
      · exact inside
      · exact all other there
    · rw [List.map_cons, List.map_cons, same, field, at_json]
      rfl

end Shown

theorem catalogs : FvapiSelf.Lookup.Catalogs := by
  intro hash dir limits engine ground
  refine ⟨fun cell one cells there catalog => ?_, fun root id number shown entry => ?_,
    described_is⟩
  · obtain ⟨snapshot, collection, chosen, items, -, seen, name, -, read, all⟩ :=
      ReadClaims.pages hash dir limits engine cell ground cells one there
    obtain rfl : collection = .catalog := ReadTexts.name_injective (name.trans catalog)
    dsimp only
    rw [← seen.2.1]
    cases read with
    | ok rep _ denotes =>
      obtain ⟨-, members, ⟨sorted, complete⟩, -, known, shown⟩ := denotes
      obtain ⟨entries, rfl, inside, same⟩ := entries_shown rep known shown
      have long : items.length = entries.length := by
        have := congrArg List.length same
        rwa [List.length_map, List.length_map] at this
      have each : ∀ page ∈ cell.told, page.opening = one.opening →
          Fvapi.Lookup.catalogReply page.value = catalogText snapshot.state.counters.catalog
              ((run page entries).map Entry.payload) page.next ∧
            (page.next = none ↔ entries.length ≤ page.ends) := by
        intro page told is
        obtain ⟨-, -, -, text, exact, value, -, next, -⟩ := all page told is
        have says := Follow.page_says exact (by rw [value, ReadCell.text_items]) next
        rw [long] at says
        refine ⟨?_, says.2⟩
        rw [← Follow.run_map, ← same, Follow.run_map, ← says.1]
        conv => lhs; rw [value]
        exact catalog_text ..
      refine ⟨entries, (List.pairwise_map (f := Entry.identity)
        (R := fun a b : EntryId => a.id < b.id)).mp sorted, fun entry => ?_, each,
        fun trail row told => ?_⟩
      · rw [meant_newest]
        constructor
        · intro there
          obtain ⟨other, -, is, latest⟩ := (complete _).mp (List.mem_map_of_mem there)
          exact ⟨inside entry there, by rw [← latest]⟩
        · rintro ⟨there, is⟩
          have latest : entry.identity.revision =
              latestEntryRevision snapshot.state entry.identity.id := by
            conv => lhs; rw [is]
          obtain ⟨other, among, is⟩ := List.mem_map.mp
            ((complete entry.identity).mpr ⟨entry, there, rfl, latest⟩)
          rwa [← Record.once_same rep.2.1.1.2.2.2.2.2.2.2.2.1 (inside other among) there is]
      · have whole := Follow.trail_whole row fun page inside none' =>
          (each page (told page inside).1 (told page inside).2).2.mp none'
        rwa [List.drop_zero] at whole
  · have stood := ReadRoot.stood ground shown
    exact revision_found stood.installed.toRootInv
      (ReadRoot.represented stood ground.limits).2.1.1 id number entry

end FvapiProof.Lookup.Catalog
