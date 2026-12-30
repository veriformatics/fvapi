import FvapiProof.Lookup.Order
import FvapiProof.Lookup.Postings
import FvapiProof.Store.WriterInstalled
import FvapiSpec.Lookup

/-! What a lookup finds over a root (contract `docs/contracts/U5-lookup.md` L1, L2): the shipped
candidates = the reviewed ones, the shipped order = the reviewed order. -/
namespace FvapiProof.Lookup

open Fvapi.Store FvapiProof.Store.K2Parts FvapiProof.Store.K2Index
open FvapiSpec.StoreModel (toState toEntry toEntryId toKeys fromEntry)

/-- The shelf tells what the state holds. -/
structure Shelves (shelf : Shelf) (state : State) : Prop where
  spec : Shape shelf.spec ∧ shelf.spec.flatten = index state .spec
  digest : Shape shelf.digest ∧ shelf.digest.flatten = index state .digest
  subject : Shape shelf.subject ∧ shelf.subject.flatten = index state .subject
  entry : ∀ identity, shelf.entry? identity = entryAt state identity

theorem root_shelves {hash : Hash} {root : SealedRoot}
    (inv : FvapiProof.Store.G4Step.RootInv hash root) : Shelves root.shelf root.state :=
  ⟨inv.chunks .spec, inv.chunks .digest, inv.chunks .subject, fun identity =>
    inv.points.entries (identity.id, identity.revision)⟩

section Postings

variable {state : State} {chunks : IndexChunks} {kind : IndexKind}

/-- A posting names an entry once. -/
theorem named_nodup (shape : Shape chunks) (key : String) : (chunks.named key).toList.Nodup := by
  rw [named_exact (layout_of_shape shape)]
  refine List.Pairwise.filterMap (posting key) (fun a b less x first y second same => ?_)
    shape.ascending
  rw [posting_key first, posting_key second, same, Std.ReflCmp.compare_self (cmp := keyCompare)]
    at less
  cases less

theorem mem_named (exact : Shape chunks ∧ chunks.flatten = index state kind) (key : String)
    (identity : EntryId) : identity ∈ (chunks.named key).toList ↔
      ∃ item ∈ indexCandidates state kind, posting key item = some identity := by
  rw [named_exact (layout_of_shape exact.1), exact.2, List.mem_filterMap]
  exact exists_congr fun item => and_congr_left fun _ => mem_index state kind item

theorem mem_spec (exact : Shape chunks ∧ chunks.flatten = index state .spec) (key : String)
    (identity : EntryId) : identity ∈ (chunks.named key).toList ↔ ∃ e ∈ state.entries.toList,
      e.identity = identity ∧ ∃ t ∈ arrayAt e.payload "targets", textAt t "spec_id" = key := by
  rw [mem_named exact]
  simp only [indexCandidates, FvapiProof.Store.Hist.flatMap_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨item, ⟨e, member, t, inside, rfl⟩, found⟩
    simp only [posting, beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq] at found
    exact ⟨e, member, found.2, t, inside, found.1⟩
  · rintro ⟨e, member, rfl, t, inside, rfl⟩
    exact ⟨_, ⟨e, member, t, inside, rfl⟩, by simp [posting]⟩

theorem mem_digest (exact : Shape chunks ∧ chunks.flatten = index state .digest) (key : String)
    (identity : EntryId) : identity ∈ (chunks.named key).toList ↔ ∃ e ∈ state.entries.toList,
      e.identity = identity ∧
        ∃ t ∈ arrayAt e.payload "targets", textAt t "statement_digest" = key := by
  rw [mem_named exact]
  simp only [indexCandidates, FvapiProof.Store.Hist.flatMap_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨item, ⟨e, member, t, inside, rfl⟩, found⟩
    simp only [posting, beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq] at found
    exact ⟨e, member, found.2, t, inside, found.1⟩
  · rintro ⟨e, member, rfl, t, inside, rfl⟩
    exact ⟨_, ⟨e, member, t, inside, rfl⟩, by simp [posting]⟩

theorem mem_subject (exact : Shape chunks ∧ chunks.flatten = index state .subject) (key : String)
    (identity : EntryId) : identity ∈ (chunks.named key).toList ↔ ∃ e ∈ state.entries.toList,
      e.identity = identity ∧
        member (field e.payload "subject") "artifact_sha256" = some (.str key) := by
  rw [mem_named exact]
  simp only [indexCandidates, FvapiProof.Store.Hist.filterMap_eq, List.mem_filterMap]
  constructor
  · rintro ⟨item, ⟨e, inside, made⟩, found⟩
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at made
    obtain ⟨text, ⟨value, at_, is⟩, rfl⟩ := made
    simp only [posting, beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq] at found
    refine ⟨e, inside, found.2, ?_⟩
    rw [at_]
    cases value <;> simp_all [Fvapi.Json.Value.asStr?]
  · rintro ⟨e, inside, rfl, at_⟩
    exact ⟨.subject key e.identity, ⟨e, inside, by simp [at_, Fvapi.Json.Value.asStr?]⟩,
      by simp [posting]⟩

end Postings

section Candidates

variable {shelf : Shelf} {state : State} {keys : Keys}

/-- Names that miss no entry with these keys, none twice ⇒ exactly those entries. -/
theorem filtered_exact (shelves : Shelves shelf state)
    (unique : (state.entries.toList.map Entry.identity).Nodup) {names : List EntryId}
    (once : names.Nodup)
    (all : ∀ e ∈ state.entries.toList, keyMatches keys e → e.identity ∈ names) :
    let found := names.filterMap fun identity =>
      (shelf.entry? identity).filter fun entry => Decidable.decide (keyMatches keys entry)
    (∀ e, e ∈ found ↔ e ∈ state.entries.toList ∧ keyMatches keys e) ∧
      (found.map Entry.identity).Nodup := by
  have told : ∀ {identity : EntryId} {e : Entry}, ((shelf.entry? identity).filter fun entry =>
      Decidable.decide (keyMatches keys entry)) = some e →
      e ∈ state.entries.toList ∧ e.identity = identity ∧ keyMatches keys e := by
    intro identity e found
    rw [shelves.entry, Option.filter_eq_some_iff, decide_eq_true_eq] at found
    simp only [entryAt, FvapiProof.Store.Hist.find?_eq] at found
    exact ⟨List.mem_of_find?_eq_some found.1, by simpa using List.find?_some found.1, found.2⟩
  refine ⟨fun e => ?_, ?_⟩
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨identity, -, found⟩
      exact ⟨(told found).1, (told found).2.2⟩
    · rintro ⟨member, holds⟩
      refine ⟨e.identity, all e member holds, ?_⟩
      rw [shelves.entry, FvapiProof.Store.K7Step.entryAt_unique unique member]
      simp [Option.filter, holds]
  · rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.filterMap _ (fun a b apart x first y second same => apart ?_) once
    rw [← (told first).2.1, ← (told second).2.1, same]

theorem candidates_exact (shelves : Shelves shelf state)
    (unique : (state.entries.toList.map Entry.identity).Nodup) (some' : keys.Nonempty) :
    (∀ e, e ∈ shelf.candidates keys ↔ e ∈ state.entries.toList ∧ keyMatches keys e) ∧
      ((shelf.candidates keys).map Entry.identity).Nodup := by
  obtain ⟨spec, artifact, statement⟩ := keys
  unfold Shelf.candidates
  dsimp only
  cases artifact with
  | some hash =>
    exact filtered_exact shelves unique (named_nodup shelves.subject.1 hash) fun e member holds =>
      (mem_subject shelves.subject hash _).mpr ⟨e, member, rfl, holds.2.1 hash rfl⟩
  | none =>
    cases statement with
    | some digest =>
      exact filtered_exact shelves unique (named_nodup shelves.digest.1 digest)
        fun e member holds =>
        (mem_digest shelves.digest digest _).mpr ⟨e, member, rfl, holds.2.2 digest rfl⟩
    | none =>
      cases spec with
      | some spec =>
        exact filtered_exact shelves unique (named_nodup shelves.spec.1 spec) fun e member holds =>
          (mem_spec shelves.spec spec _).mpr ⟨e, member, rfl, holds.1 spec rfl⟩
      | none => exact absurd rfl some'

end Candidates

section Ranked

theorem left_iff {all : Entry → Prop} {all' : FvapiSpec.Store.Entry → Prop}
    (same : ∀ e, all' (toEntry e) ↔ all e) : ∀ (n : Nat) (e : Entry),
    FvapiSpec.Lookup.Left all' n (toEntry e) ↔ Stays Over all n e := by
  intro n
  induction n with
  | zero => exact same
  | succ n ih =>
    intro e
    refine and_congr (ih e) ⟨?_, ?_⟩
    · rintro ⟨other, stays, over⟩
      exact ⟨fromEntry other, (ih _).mp stays, over⟩
    · rintro ⟨other, stays, over⟩
      exact ⟨toEntry other, (ih other).mpr stays, over⟩

theorem lex_irrefl : ∀ texts, ¬ FvapiSpec.Store.LexStrings texts texts
  | [], less => less
  | text :: rest, less => less.elim (String.lt_irrefl text) fun more => lex_irrefl rest more.2

/-- L1 + L2 over any shelf that tells what a valid state holds. -/
theorem shelf_ranked {shelf : Shelf} {state : State} (shelves : Shelves shelf state)
    (valid : (toState state).Valid) {keys : Keys} (some' : keys.Nonempty) :
    FvapiSpec.Lookup.Ranked (toState state) (toKeys keys) ((shelf.lookup keys).map toEntryId) := by
  have unique : (state.entries.toList.map Entry.identity).Nodup := by
    have := valid.2.2.2.2.2.2.2.2.1
    simp only [toState, FvapiSpec.StoreModel.chron_eq, List.map_map] at this
    rw [List.Nodup, List.pairwise_map] at this ⊢
    exact this.imp fun apart same => apart (congrArg toEntryId same)
  obtain ⟨members, apart⟩ := candidates_exact shelves unique some'
  have targets : ∀ e ∈ shelf.candidates keys, (arrayAt e.payload "targets").Nodup := by
    intro e member
    have admissible := (valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (toEntry e) (by
      simp only [toState, FvapiSpec.StoreModel.chron_eq, List.mem_map]
      exact ⟨e, ((members e).mp member).1, rfl⟩)).2.1
    have ascending : FvapiSpec.Store.TargetsLocal e.payload := admissible.2.1
    unfold FvapiSpec.Store.TargetsLocal at ascending
    rw [FvapiProof.Store.Formats.array_equal] at ascending
    refine List.Pairwise.imp (fun {a b} less => ?_) ascending
    rintro rfl
    exact lex_irrefl _ less
  obtain ⟨entries, is, perm, sorted⟩ := ranked_order _ apart targets
  have candidate : ∀ e, FvapiSpec.Lookup.Candidate (toState state) (toKeys keys) (toEntry e) ↔
      e ∈ shelf.candidates keys := by
    intro e
    rw [members]
    refine and_congr ?_ Iff.rfl
    simp only [toState, FvapiSpec.StoreModel.chron_eq, List.mem_map]
    exact ⟨fun ⟨x, member, same⟩ => by
      have := congrArg fromEntry same
      simp only [FvapiSpec.StoreModel.entryRoundTrip] at this
      exact this ▸ member, fun member => ⟨e, member, rfl⟩⟩
  refine ⟨entries.map toEntry, ?_, fun entry => ?_, ?_⟩
  · unfold Shelf.lookup
    rw [is, List.map_map, List.map_map]
    rfl
  · rw [List.mem_map]
    constructor
    · rintro ⟨e, member, rfl⟩
      exact (candidate e).mpr (perm.mem_iff.mp member)
    · intro holds
      exact ⟨fromEntry entry, perm.mem_iff.mpr ((candidate (fromEntry entry)).mp holds), rfl⟩
  · rw [List.pairwise_map]
    refine sorted.imp fun {a b} comes => ?_
    obtain ⟨i, j, first, second, order⟩ := comes
    have left := left_iff candidate
    exact ⟨i, j, ⟨(left i a).mpr first.1, fun no => first.2 ((left (i + 1) a).mp no)⟩,
      ⟨(left j b).mpr second.1, fun no => second.2 ((left (j + 1) b).mp no)⟩, order⟩

end Ranked

end FvapiProof.Lookup
