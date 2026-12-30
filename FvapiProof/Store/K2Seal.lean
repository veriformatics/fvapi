import FvapiProof.Store.K2Index
import FvapiProof.Store.N6Seal
import FvapiProof.Store.N4Spine

/-! Store walks SW-K2 (seal level): the shipped seal keeps every kind's sidecar exact
(`ChunksExact`: `Shape` + projection = the frozen `index` of the root's state). A crossing
(`checkpointChunks`) only records chunk refs on dirty parts, so bounds + items, the `short` record
and the projection pass it unchanged; the batch's edits are `sidecar_extend`. Genesis
(`sealGenesisLive_chunks`) + the seal step (`sealBatchChunks_exact`); parts maps equal up to refs
(`SameItems`) carry the shape and projection. -/
open private Fvapi.Store.checkpointChunks Fvapi.Store.refreshKindChunks
  Fvapi.Store.refreshViewsChunks Fvapi.Store.refreshKind Fvapi.Store.refreshViews
  from FvapiRef.Store.Seal

namespace FvapiProof.Store.K2Seal

open Fvapi.Store Std FvapiProof.Store.K2Tree FvapiProof.Store.K2Parts FvapiProof.Store.K2Index

variable {hash : Fvapi.Store.Hash}

section Same

/-- Bounds + items of a parts list (refs dropped). -/
def proj (l : Entries IndexPart) : List (List KeyAtom × List IndexItem) :=
  l.map fun e => (e.1, e.2.items)

/-- Two parts maps with the same bounds and items (refs may differ). -/
def SameItems (a b : IndexParts) : Prop := proj a.toList = proj b.toList

theorem sameItems_refl (a : IndexParts) : SameItems a a := rfl

theorem sameItems_trans {a b c : IndexParts} (first : SameItems a b) (second : SameItems b c) :
    SameItems a c := Eq.trans first second

theorem flatten_proj (c : IndexChunks) :
    c.flatten = (proj c.parts.toList).flatMap fun e => e.2 := by
  simp only [IndexChunks.flatten, proj, List.flatMap_map]

theorem flatten_same {c d : IndexChunks} (same : SameItems c.parts d.parts) :
    c.flatten = d.flatten := by
  rw [flatten_proj, flatten_proj, show proj c.parts.toList = proj d.parts.toList from same]

/-- Canonical bounds read only bounds + items. -/
def BoundsP : List (List KeyAtom × List IndexItem) → Prop
  | [] => True
  | (bound, _) :: rest => bound = [] ∧ ∀ e ∈ rest, ∃ x xs, e.2 = x :: xs ∧ e.1 = indexKey x

theorem bounds_proj (l : Entries IndexPart) : CanonicalBounds l ↔ BoundsP (proj l) := by
  cases l with
  | nil => simp [CanonicalBounds, BoundsP, proj]
  | cons first rest =>
    obtain ⟨bound, part⟩ := first
    show (bound = [] ∧ ∀ e ∈ rest, ∃ x xs, e.2.items = x :: xs ∧ e.1 = indexKey x) ↔
      (bound = [] ∧ ∀ e ∈ rest.map (fun e => (e.1, e.2.items)),
        ∃ x xs, e.2 = x :: xs ∧ e.1 = indexKey x)
    simp only [List.forall_mem_map]

theorem sizes_proj (l : Entries IndexPart) :
    (∀ e ∈ l, e.2.items ≠ [] ∧ e.2.items.length ≤ 1024) ↔
      ∀ e ∈ proj l, e.2 ≠ [] ∧ e.2.length ≤ 1024 := by
  simp only [proj, List.forall_mem_map]

theorem occupancy_proj (l : Entries IndexPart) :
    (l.filter fun e => decide (e.2.items.length < 512)).length =
      ((proj l).filter fun e => decide (e.2.length < 512)).length := by
  simp only [proj, List.filter_map, List.length_map]
  rfl

theorem short_proj (l : Entries IndexPart) :
    (l.find? fun e => decide (e.2.items.length < 512)).map Prod.fst =
      ((proj l).find? fun e => decide (e.2.length < 512)).map Prod.fst := by
  simp only [proj, List.find?_map, Option.map_map]
  rfl

/-- Shape transfers across parts maps equal up to refs (same `short`). -/
theorem shape_same {c d : IndexChunks} (shape : Shape c) (same : SameItems c.parts d.parts)
    (short : d.short = c.short) : Shape d := by
  have projSame : proj c.parts.toList = proj d.parts.toList := same
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x _ => indexKey_ne_nil x⟩
  · rw [sizes_proj, ← projSame, ← sizes_proj]
    exact shape.sizes
  · rw [occupancy_proj, ← projSame, ← occupancy_proj]
    exact shape.occupancy
  · rw [short, short_proj, ← projSame, ← short_proj]
    exact shape.short
  · rw [bounds_proj, ← projSame, ← bounds_proj]
    exact shape.bounds
  · rw [← flatten_same same]
    exact shape.ascending

/-- Replacing a present part by one with the same items keeps bounds + items. -/
theorem sameItems_insert {t : IndexParts} {k : List KeyAtom} {v w : IndexPart}
    (present : (k, v) ∈ t.toList) (same : w.items = v.items) : SameItems t (t.insert k w) := by
  obtain ⟨pre, suf, split⟩ := List.append_of_mem present
  have sorted : Ascending (pre ++ (k, v) :: suf) := split ▸ toList_sorted t
  have halves := List.pairwise_append.mp sorted
  have below : ∀ x ∈ pre, keyCompare x.1 k = .lt := fun x member =>
    halves.2.2 x member (k, v) (List.mem_cons_self ..)
  have above : ∀ x ∈ suf, keyCompare k x.1 = .lt := fun x member =>
    (List.pairwise_cons.mp halves.2.1).1 x member
  have inserted : (t.insert k w).toList = pre ++ (k, w) :: suf := by
    rw [toList_insert, split, filter_window sorted, insertEntry_between pre suf below above]
  unfold SameItems proj
  rw [inserted, split]
  simp [same]

/-- A key whose bound + items sit in one map sits, with the same items, in any map equal to it up
to refs. -/
theorem same_member {a b : IndexParts} (same : SameItems a b) {k : List KeyAtom} {v : IndexPart}
    (member : (k, v) ∈ a.toList) : ∃ w, (k, w) ∈ b.toList ∧ w.items = v.items := by
  have inA : (k, v.items) ∈ proj a.toList := List.mem_map.mpr ⟨(k, v), member, rfl⟩
  rw [show proj a.toList = proj b.toList from same] at inA
  obtain ⟨⟨k', w⟩, inB, eq⟩ := List.mem_map.mp inA
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, itemsIs⟩ := eq
  exact ⟨w, inB, itemsIs⟩

end Same

section Loop

/-- A loop over `xs` whose every step (on a member of `xs`) keeps `inv` and yields. -/
theorem forIn_mem_preserves {α σ ε : Type} (inv : σ → Prop) (xs : List α)
    (f : α → σ → Except ε (ForInStep σ))
    (keep : ∀ a ∈ xs, ∀ s step, inv s → f a s = .ok step → ∃ s', step = .yield s' ∧ inv s') :
    ∀ (ys : List α), (∀ a ∈ ys, a ∈ xs) → ∀ (s s' : σ), inv s → forIn ys s f = .ok s' → inv s'
  | [], _, s, s', holds, ran => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact holds
  | a :: rest, within, s, s', holds, ran => by
    rw [List.forIn_cons] at ran
    obtain ⟨step, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨mid, rfl, holdsMid⟩ := keep a (within a (List.mem_cons_self ..)) s step holds first
    exact forIn_mem_preserves inv xs f keep rest
      (fun b member => within b (List.mem_cons_of_mem _ member)) mid s' holdsMid ran

end Loop

section Sidecar

theorem get_set_self (side : IndexSidecar) (kind : IndexKind) (c : IndexChunks) :
    (side.set kind c).get kind = c := by
  cases kind <;> rfl

theorem get_set_ne (side : IndexSidecar) {kind other : IndexKind} (c : IndexChunks)
    (ne : other ≠ kind) : (side.set kind c).get other = side.get other := by
  cases kind <;> cases other <;> first | rfl | exact absurd rfl ne

/-- Every kind's parts equal up to refs, `short` unchanged. -/
def SideSame (a b : IndexSidecar) : Prop :=
  ∀ kind, SameItems (a.get kind).parts (b.get kind).parts ∧ (b.get kind).short = (a.get kind).short

theorem sideSame_refl (a : IndexSidecar) : SideSame a a := fun _ => ⟨rfl, rfl⟩

theorem sideSame_trans {a b c : IndexSidecar} (first : SideSame a b) (second : SideSame b c) :
    SideSame a c := fun kind =>
  ⟨sameItems_trans (first kind).1 (second kind).1, (second kind).2.trans (first kind).2⟩

/-- Setting one kind to a ref-only update keeps every kind equal up to refs. -/
theorem sideSame_set {side : IndexSidecar} {kind : IndexKind} {c : IndexChunks}
    (same : SameItems (side.get kind).parts c.parts) (short : c.short = (side.get kind).short) :
    SideSame side (side.set kind c) := by
  intro other
  by_cases equal : other = kind
  · subst equal
    rw [get_set_self]
    exact ⟨same, short⟩
  · rw [get_set_ne side c equal]
    exact ⟨rfl, rfl⟩

end Sidecar

section Crossing

theorem checkpointChunks_items {founder : String} {hash : Hash} {state : State}
    {authority : Head} {initial : CandidateData} {kind : IndexKind} {chunks : IndexChunks}
    {sealed : CandidateData} {reference : AnyRecordRef} {out : IndexChunks}
    (ran : Fvapi.Store.checkpointChunks founder hash state authority initial kind chunks =
      .ok (sealed, reference, out)) :
    SameItems chunks.parts out.parts ∧ out.short = chunks.short := by
  unfold Fvapi.Store.checkpointChunks at ran
  dsimp only at ran
  obtain ⟨⟨d, p, b, n⟩, loopRan, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  have kept := forIn_mem_preserves
    (fun (s : CandidateData × IndexParts × Array Block × Nat) => SameItems chunks.parts s.2.1)
    chunks.parts.toList _ ?keep chunks.parts.toList (fun _ member => member) _ _
    (sameItems_refl _) loopRan
  case keep =>
    rintro ⟨bound, part⟩ member ⟨d₀, p₀, b₀, n₀⟩ step same ran₀
    dsimp only at ran₀
    split at ran₀
    · simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      exact ⟨_, rfl, same⟩
    · obtain ⟨⟨w, r⟩, -, ran₀⟩ := FvapiProof.Store.TierB.bind_eq_ok ran₀
      simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      refine ⟨_, rfl, ?_⟩
      obtain ⟨v, inP, itemsIs⟩ := same_member same member
      exact sameItems_trans same (sameItems_insert inP itemsIs.symm)
  split at ran
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · simp only [pure_bind] at ran
    split at ran <;>
    · repeat' (obtain ⟨_, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran)
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨-, -, rfl⟩ := ran
      exact ⟨kept, rfl⟩

theorem refreshKindChunks_items {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {freshCount freshBytes : Nat}
    {out : CandidateData × IndexView × IndexChunks}
    (ran : Fvapi.Store.refreshKindChunks founder hash limits state authority data kind view chunks
      freshCount freshBytes = .ok out) :
    SameItems chunks.parts out.2.2.parts ∧ out.2.2.short = chunks.short := by
  unfold Fvapi.Store.refreshKindChunks at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · obtain ⟨built, builtRan, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok ran
      obtain ⟨sealed, reference, chunks'⟩ := built
      exact checkpointChunks_items builtRan
    · simp only [Except.ok.injEq] at ran
      subst ran
      exact ⟨rfl, rfl⟩

/-- The eight-kind refresh changes every kind's parts by refs alone. -/
theorem refreshViewsChunks_same {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {initial : CandidateData} {old : IndexViews}
    {side : IndexSidecar} {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    {out : CandidateData × IndexViews × IndexSidecar}
    (ran : Fvapi.Store.refreshViewsChunks founder hash limits state authority initial old side enc
      fresh = .ok out) :
    SideSame side out.2.2 := by
  have step : ∀ (acc : CandidateData × IndexViews × IndexSidecar) (kind : IndexKind)
      (next : CandidateData × IndexViews × IndexSidecar),
      ((Fvapi.Store.refreshKindChunks founder hash limits state authority acc.1 kind
        (old.get kind) (acc.2.2.get kind) fresh.length (tailBytes enc fresh)).map fun next =>
          (next.1, acc.2.1.set kind next.2.1, acc.2.2.set kind next.2.2)) = .ok next →
      SideSame acc.2.2 next.2.2 := by
    intro acc kind next ran
    obtain ⟨r, rRan, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok ran
    obtain ⟨same, short⟩ := refreshKindChunks_items rRan
    exact sideSame_set same short
  unfold Fvapi.Store.refreshViewsChunks at ran
  dsimp only at ran
  obtain ⟨a1, r1, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨a2, r2, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨a3, r3, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨a4, r4, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨a5, r5, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨a6, r6, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨a7, r7, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  exact sideSame_trans (step (initial, old, side) .entries a1 r1)
    (sideSame_trans (step a1 .entryHeads a2 r2) (sideSame_trans (step a2 .spec a3 r3)
      (sideSame_trans (step a3 .digest a4 r4) (sideSame_trans (step a4 .subject a5 r5)
        (sideSame_trans (step a5 .rows a6 r6) (sideSame_trans (step a6 .openMiss a7 r7)
          (step a7 .idempotency out ran)))))))

end Crossing

section Seal

/-- SW-K2 sidecars exact for a state: every kind well shaped, projecting to its frozen `index`. -/
def ChunksExact (side : IndexSidecar) (state : State) : Prop :=
  ∀ kind, Shape (side.get kind) ∧ (side.get kind).flatten = index state kind

theorem chunksExact_same {a b : IndexSidecar} {state : State} (exact : ChunksExact a state)
    (same : SideSame a b) : ChunksExact b state := fun kind =>
  ⟨shape_same (exact kind).1 (same kind).1 (same kind).2,
    (flatten_same (same kind).1).symm.trans (exact kind).2⟩

/-- Seal step: the shipped seal of a valid state extending its base keeps the sidecars exact
(the batch's edits, then crossings that record refs alone). -/
theorem sealBatchChunks_exact {founder : String} {limits : Limits} {before : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat} {after : SealedRoot}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok after)
    (exact : ChunksExact before.chunks before.state) (grown : Grows before.state state)
    (valid : (FvapiSpec.StoreModel.toState state).Valid) :
    ChunksExact after.chunks after.state := by
  unfold sealBatchChunks at sealed
  obtain ⟨⟨d1, h1, w1⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨d2, h2, w2⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨d3, h3, w3⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨d4, h4, w4⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨d5, views, side⟩, refreshed, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨root, finished, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  have stateEq := FvapiProof.Store.N6Seal.finishLive_state finished
  show ChunksExact side root.state
  rw [stateEq]
  exact chunksExact_same (sidecar_extend grown valid exact) (refreshViewsChunks_same refreshed)

#print axioms sealBatchChunks_exact

theorem empty_toList : (({} : IndexParts)).toList = [] := by
  have empty := TreeMap.isEmpty_emptyc (α := List KeyAtom) (β := IndexPart) (cmp := keyCompare)
  rw [← TreeMap.isEmpty_toList] at empty
  exact List.isEmpty_iff.mp empty

theorem shape_empty : Shape ({} : IndexChunks) := by
  have listIs : (({} : IndexChunks)).parts.toList = [] := empty_toList
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [listIs, IndexChunks.flatten, CanonicalBounds, ItemsAscending]

theorem index_nil {s : State} (entries : s.entries.toList = [])
    (revisions : s.revisions.toList = []) (origins : s.origins.toList = []) (kind : IndexKind) :
    index s kind = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x member
  rw [mem_index] at member
  cases kind with
  | entries =>
    obtain ⟨e, inside, -⟩ := (mem_candidates_insertKind (Or.inl rfl) s x).mp member
    simp [entries] at inside
  | spec =>
    obtain ⟨e, inside, -⟩ := (mem_candidates_insertKind (Or.inr (Or.inl rfl)) s x).mp member
    simp [entries] at inside
  | digest =>
    obtain ⟨e, inside, -⟩ :=
      (mem_candidates_insertKind (Or.inr (Or.inr (Or.inl rfl))) s x).mp member
    simp [entries] at inside
  | subject =>
    obtain ⟨e, inside, -⟩ :=
      (mem_candidates_insertKind (Or.inr (Or.inr (Or.inr rfl))) s x).mp member
    simp [entries] at inside
  | entryHeads =>
    obtain ⟨id, -, e, inside, -⟩ := (mem_candidates_heads s x).mp member
    simp [entries] at inside
  | rows =>
    obtain ⟨r, latest, -⟩ := (mem_candidates_rows s x).mp member
    have inside := isLatest_mem latest
    simp [revisions] at inside
  | openMiss =>
    obtain ⟨r, latest, -⟩ := (mem_candidates_miss s (by simp [revisions]) x).mp member
    have inside := isLatest_mem latest
    simp [revisions] at inside
  | idempotency =>
    obtain ⟨o, inside, -⟩ := (mem_candidates_idem s x).mp member
    simp [origins] at inside

/-- Genesis: a fresh root's sidecars are exact (empty parts, empty indexes). -/
theorem sealGenesisLive_chunks {founder : String} {hash : Hash} {store : String} {now : Nat}
    {root : SealedRoot} (sealed : sealGenesisLive founder hash store now = .ok root) :
    ChunksExact root.chunks root.state := by
  have stateEq := FvapiProof.Store.N6Seal.finishLive_state sealed
  have chunksEq : root.chunks = {} := by
    unfold sealGenesisLive at sealed
    unfold Fvapi.Store.finishLive at sealed
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at sealed
    obtain ⟨⟨written, reference⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
    try dsimp only at sealed
    obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
    simp only [pure, Except.pure, Except.ok.injEq] at sealed
    subst sealed
    rfl
  rw [chunksEq, stateEq]
  intro kind
  have nilIndex := index_nil (s := { store, founder, generation := 0, counters := {} }) rfl rfl rfl
    kind
  refine ⟨?_, ?_⟩
  · cases kind <;> exact shape_empty
  · rw [nilIndex]
    cases kind <;> simp [IndexSidecar.get, IndexChunks.flatten, empty_toList]

#print axioms sealGenesisLive_chunks

end Seal

section Quiet

/-- `kind` checkpoints at this seal: its running tail passes a limit (the test `refreshKind` and
`refreshKindChunks` both branch on). -/
def Crosses (limits : Limits) (view : IndexView) (freshCount freshBytes : Nat) : Prop :=
  limits.tailOperations < (runningTail view freshCount freshBytes).1 ∨
    limits.tailBytes < (runningTail view freshCount freshBytes).2

theorem refreshKindChunks_quiet {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {freshCount freshBytes : Nat}
    (quiet : ¬ Crosses limits view freshCount freshBytes) :
    Fvapi.Store.refreshKindChunks founder hash limits state authority data kind view chunks
        freshCount freshBytes =
      (Fvapi.Store.refreshKind founder hash limits state authority data kind view freshCount
        freshBytes).map fun next => (next.1, next.2, chunks) := by
  unfold Fvapi.Store.refreshKindChunks Fvapi.Store.refreshKind
  by_cases early : state.counters.operation < view.covered
  · simp only [early, ↓reduceIte]
    all_goals rfl
  · have still : ¬ (limits.tailOperations < (runningTail view freshCount freshBytes).1 ∨
        limits.tailBytes < (runningTail view freshCount freshBytes).2) := quiet
    simp only [early, still, ↓reduceIte]
    all_goals rfl

theorem set_get (side : IndexSidecar) (kind : IndexKind) :
    side.set kind (side.get kind) = side := by
  cases kind <;> rfl

theorem refreshViewsChunks_fold (founder : String) (hash : Hash) (limits : Limits) (state : State)
    (authority : Head) (initial : CandidateData) (old : IndexViews) (side : IndexSidecar)
    (enc : Event → Fvapi.Json.Value) (fresh : List Event) :
    Fvapi.Store.refreshViewsChunks founder hash limits state authority initial old side enc fresh =
      indexKinds.foldlM (init := (initial, old, side)) fun acc kind =>
        (Fvapi.Store.refreshKindChunks founder hash limits state authority acc.1 kind
          (old.get kind) (acc.2.2.get kind) fresh.length (tailBytes enc fresh)).map fun next =>
            (next.1, acc.2.1.set kind next.2.1, acc.2.2.set kind next.2.2) := by
  unfold Fvapi.Store.refreshViewsChunks
  simp only [indexKinds, List.foldlM_cons, List.foldlM_nil, bind_pure]

theorem foldlM_quiet {founder : String} {hash : Hash} {limits : Limits} {state : State}
    {authority : Head} {old : IndexViews} {side : IndexSidecar} {freshCount freshBytes : Nat} :
    ∀ (ks : List IndexKind), (∀ kind ∈ ks, ¬ Crosses limits (old.get kind) freshCount freshBytes) →
    ∀ (d : CandidateData) (v : IndexViews),
      ks.foldlM (init := (d, v, side)) (fun acc kind =>
        (Fvapi.Store.refreshKindChunks founder hash limits state authority acc.1 kind
          (old.get kind) (acc.2.2.get kind) freshCount freshBytes).map fun next =>
            (next.1, acc.2.1.set kind next.2.1, acc.2.2.set kind next.2.2)) =
      (ks.foldlM (init := (d, v)) (fun acc kind =>
        (Fvapi.Store.refreshKind founder hash limits state authority acc.1 kind (old.get kind)
          freshCount freshBytes).map fun next => (next.1, acc.2.set kind next.2))).map
        fun r => (r.1, r.2, side)
  | [], _, _, _ => rfl
  | k :: rest, quiet, d, v => by
    simp only [List.foldlM_cons]
    rw [refreshKindChunks_quiet (quiet k (List.mem_cons_self ..))]
    cases h : Fvapi.Store.refreshKind founder hash limits state authority d k (old.get k)
        freshCount freshBytes with
    | error e => rfl
    | ok n =>
      simp only [Except.map, bind, Except.bind]
      rw [set_get]
      exact foldlM_quiet rest (fun kind member => quiet kind (List.mem_cons_of_mem _ member)) n.1
        (v.set k n.2)

/-- No kind crosses ⇒ the eight-kind refresh = the frozen one with the sidecars untouched. -/
theorem refreshViewsChunks_quiet {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {initial : CandidateData} {old : IndexViews}
    {side : IndexSidecar} {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    (quiet : ∀ kind, ¬ Crosses limits (old.get kind) fresh.length (tailBytes enc fresh)) :
    Fvapi.Store.refreshViewsChunks founder hash limits state authority initial old side enc fresh =
      (Fvapi.Store.refreshViews founder hash limits state authority initial old enc fresh).map
        fun r => (r.1, r.2, side) := by
  rw [refreshViewsChunks_fold, FvapiProof.Store.TierB.refreshViews_fold]
  exact foldlM_quiet indexKinds (fun kind _ => quiet kind) initial old

/-- SW-K2 no-crossing refinement: when no kind's running tail passes a limit, the shipped seal =
the SW-N4 spine seal (same first error, else the same root) with its `chunks` set to the batch's
extended sidecars. -/
theorem sealBatchChunks_quiet {founder : String} {limits : Limits} {before : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (quiet : ∀ kind, ¬ Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    sealBatchChunks founder hash limits before state candidate now =
      (sealBatchSpine founder hash limits before state candidate now).map
        fun root => { root with chunks := before.chunks.extend before.state state } := by
  unfold sealBatchChunks sealBatchSpine
  dsimp only
  rw [FvapiProof.Store.N4Spine.map_bind']
  refine FvapiProof.Store.N4Spine.bind_congr_ok fun first _ => ?_
  obtain ⟨d1, h1, w1⟩ := first
  dsimp only
  rw [FvapiProof.Store.N4Spine.map_bind']
  refine FvapiProof.Store.N4Spine.bind_congr_ok fun second _ => ?_
  obtain ⟨d2, h2, w2⟩ := second
  dsimp only
  rw [FvapiProof.Store.N4Spine.map_bind']
  refine FvapiProof.Store.N4Spine.bind_congr_ok fun third _ => ?_
  obtain ⟨d3, h3, w3⟩ := third
  dsimp only
  rw [FvapiProof.Store.N4Spine.map_bind']
  refine FvapiProof.Store.N4Spine.bind_congr_ok fun fourth _ => ?_
  obtain ⟨d4, h4, w4⟩ := fourth
  dsimp only
  rw [refreshViewsChunks_quiet quiet, FvapiProof.Store.N4Spine.bind_map',
    FvapiProof.Store.N4Spine.map_bind']
  refine FvapiProof.Store.N4Spine.bind_congr_ok fun fifth _ => ?_
  obtain ⟨d5, views⟩ := fifth
  dsimp only
  rw [FvapiProof.Store.N4Spine.map_bind']
  refine FvapiProof.Store.N4Spine.bind_congr_ok fun root _ => ?_
  rfl

#print axioms sealBatchChunks_quiet

end Quiet

section Consumers

open FvapiProof.Store.LiveSeal in
/-- A crossing only adds held objects (dirty chunks, the directory, the checkpoint record). -/
theorem checkpointChunks_keeps {founder : String} {hash : Hash} {state : State}
    {authority : Head} {initial : CandidateData} {kind : IndexKind} {chunks : IndexChunks}
    {sealed : CandidateData} {reference : AnyRecordRef} {out : IndexChunks}
    (ran : Fvapi.Store.checkpointChunks founder hash state authority initial kind chunks =
      .ok (sealed, reference, out)) : Keeps initial sealed := by
  unfold Fvapi.Store.checkpointChunks at ran
  dsimp only at ran
  obtain ⟨⟨d, p, b, n⟩, loopRan, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  have keepLoop := forIn_mem_preserves
    (fun (s : CandidateData × IndexParts × Array Block × Nat) => Keeps initial s.1)
    chunks.parts.toList _ ?keep chunks.parts.toList (fun _ member => member) _ _
    (keeps_refl _) loopRan
  case keep =>
    rintro ⟨bound, part⟩ - ⟨d₀, p₀, b₀, n₀⟩ step kept ran₀
    dsimp only at ran₀
    split at ran₀
    · simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      exact ⟨_, rfl, kept⟩
    · obtain ⟨⟨w, r⟩, put, ran₀⟩ := FvapiProof.Store.TierB.bind_eq_ok ran₀
      simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      exact ⟨_, rfl, keeps_trans kept (putRecord_keeps put)⟩
  split at ran
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · simp only [pure_bind] at ran
    split at ran
    · obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -, -⟩ := ran
      exact keeps_trans keepLoop (putRecord_keeps put)
    · obtain ⟨d', prepared, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -, -⟩ := ran
      exact keeps_trans keepLoop (keeps_trans (prepareDirectory_keeps prepared)
        (putRecord_keeps put))

open FvapiProof.Store.LiveSeal in
theorem refreshKindChunks_keeps {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {freshCount freshBytes : Nat}
    {out : CandidateData × IndexView × IndexChunks}
    (ran : Fvapi.Store.refreshKindChunks founder hash limits state authority data kind view chunks
      freshCount freshBytes = .ok out) : Keeps data out.1 := by
  unfold Fvapi.Store.refreshKindChunks at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · obtain ⟨built, builtRan, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok ran
      obtain ⟨sealed, reference, chunks'⟩ := built
      exact checkpointChunks_keeps builtRan
    · simp only [Except.ok.injEq] at ran
      subst ran
      exact keeps_refl data

open FvapiProof.Store.LiveSeal in
theorem refreshViewsChunks_keeps {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {initial : CandidateData} {old : IndexViews}
    {side : IndexSidecar} {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    {out : CandidateData × IndexViews × IndexSidecar}
    (ran : Fvapi.Store.refreshViewsChunks founder hash limits state authority initial old side enc
      fresh = .ok out) : Keeps initial out.1 := by
  rw [refreshViewsChunks_fold] at ran
  refine foldlM_keeps_by Prod.fst _ ?_ _ _ _ ran
  intro acc kind after stepped
  obtain ⟨next, nextAt, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok stepped
  exact refreshKindChunks_keeps nextAt

open FvapiProof.Store.LiveSeal FvapiProof.Store.N4Spine in
/-- SW-N4's writer invariant survives the shipped seal (as `sealBatchSpine_inv`). -/
theorem sealBatchChunks_inv (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {root : SealedRoot}
    (inv : SpineInv hash before) (keeps : Keeps before.data candidate)
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    SpineInv hash root := by
  obtain ⟨⟨validA, validR, validAn, validC⟩, storedA, storedR, storedAn, storedC⟩ := inv
  unfold sealBatchChunks at sealed
  dsimp only at sealed
  obtain ⟨⟨d1, h1, w1⟩, r1, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c1 := certified_stored (founder := founder) storedA keeps
  have s1 := (appendItemsSpine_spec shape callerValid validA c1).2 _ r1
  have k1 := keeps_trans keeps (appendItemsSpine_keeps shape callerValid validA c1 r1)
  dsimp only at sealed
  obtain ⟨⟨d2, h2, w2⟩, r2, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c2 := certified_stored (founder := founder) storedR k1
  have s2 := (appendItemsSpine_spec shape callerValid validR c2).2 _ r2
  have k12 := appendItemsSpine_keeps shape callerValid validR c2 r2
  dsimp only at sealed
  obtain ⟨⟨d3, h3, w3⟩, r3, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c3 := certified_stored (founder := founder) storedAn (keeps_trans k1 k12)
  have s3 := (appendItemsSpine_spec shape callerValid validAn c3).2 _ r3
  have k23 := appendItemsSpine_keeps shape callerValid validAn c3 r3
  dsimp only at sealed
  obtain ⟨⟨d4, h4, w4⟩, r4, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c4 := certified_stored (founder := founder) storedC (keeps_trans (keeps_trans k1 k12) k23)
  have s4 := (appendItemsSpine_spec shape callerValid validC c4).2 _ r4
  have k34 := appendItemsSpine_keeps shape callerValid validC c4 r4
  dsimp only at sealed
  obtain ⟨⟨d5, views, side⟩, r5, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨sealedRoot, r6, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  obtain ⟨stateEq, layoutEq, founderEq, keepFinish, -⟩ := finishLive_spec r6
  have k4end := keeps_trans (refreshViewsChunks_keeps r5) keepFinish
  have k3end := keeps_trans k34 k4end
  have k2end := keeps_trans k23 k3end
  have k1end := keeps_trans k12 k2end
  refine ⟨?_, ?_⟩
  · show LayoutValid sealedRoot.layout
    rw [layoutEq]
    exact ⟨s1.1, s2.1, s3.1, s4.1⟩
  · show (w1 = true → HeadStored hash sealedRoot.state.founder sealedRoot.data
          sealedRoot.layout.authority) ∧
      (w2 = true → HeadStored hash sealedRoot.state.founder sealedRoot.data
        sealedRoot.layout.requests) ∧
      (w3 = true → HeadStored hash sealedRoot.state.founder sealedRoot.data
        sealedRoot.layout.answers) ∧
      (w4 = true → HeadStored hash sealedRoot.state.founder sealedRoot.data
        sealedRoot.layout.changes)
    rw [layoutEq, stateEq, ← founderEq]
    exact ⟨fun flagged => headStored_keeps (s1.2 flagged) k1end,
      fun flagged => headStored_keeps (s2.2 flagged) k2end,
      fun flagged => headStored_keeps (s3.2 flagged) k3end,
      fun flagged => headStored_keeps (s4.2 flagged) k4end⟩

#print axioms sealBatchChunks_inv

end Consumers

section Tails

open FvapiProof.Store.TierB in
/-- `refreshKind_exact` for the sidecar refresh: an exact OLD tail stays exact for `state` =
`before` + `fresh`, within the limits (a crossing resets it to the empty tail). -/
theorem refreshKindChunks_exact {founder : String} {hash : Hash} {limits : Limits}
    {before state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {enc : Event → Fvapi.Json.Value}
    {fresh : List Event} {out : CandidateData × IndexView × IndexChunks}
    (exact : TailExact enc before view)
    (length : before.authority.toList.length = before.counters.operation)
    (extend : state.authority.toList = before.authority.toList ++ fresh)
    (counted : state.counters.operation = before.counters.operation + fresh.length)
    (ran : Fvapi.Store.refreshKindChunks founder hash limits state authority data kind view chunks
      fresh.length (tailBytes enc fresh) = .ok out) :
    TailExact enc state out.2.1 ∧ out.2.1.tailCount ≤ limits.tailOperations ∧
      out.2.1.tailBytes ≤ limits.tailBytes := by
  obtain ⟨le, count, bytes⟩ := exact
  have covered : view.covered ≤ before.authority.toList.length := by omega
  have total := runningTail_exact enc before.authority.toList fresh view covered
    (by rw [List.length_drop, length, count]) bytes
  have size : state.authority.toList.length = state.counters.operation := by
    rw [extend, List.length_append, length, counted]
  unfold Fvapi.Store.refreshKindChunks at ran
  split at ran
  next => cases ran
  next =>
    dsimp only at ran
    split at ran
    next =>
      obtain ⟨built, -, same⟩ := map_eq_ok ran
      subst same
      refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
      unfold TailExact
      dsimp only
      refine ⟨Nat.le_refl _, (Nat.sub_self _).symm, ?_⟩
      rw [List.drop_of_length_le (Nat.le_of_eq size)]
      rfl
    next within =>
      simp only [Except.ok.injEq] at ran
      subst ran
      rw [total] at within ⊢
      rw [← extend] at within ⊢
      unfold TailExact
      dsimp only at within ⊢
      refine ⟨⟨by omega, by rw [List.length_drop, size], rfl⟩, by omega, by omega⟩

open FvapiProof.Store.TierB in
theorem foldlM_set3 {step : CandidateData → IndexKind → IndexChunks →
      Except ReadError (CandidateData × IndexView × IndexChunks)}
    {P : IndexKind → IndexView → Prop}
    (sound : ∀ data kind c out, step data kind c = .ok out → P kind out.2.1) :
    ∀ (kinds : List IndexKind) (acc result : CandidateData × IndexViews × IndexSidecar),
      kinds.foldlM (fun acc kind => (step acc.1 kind (acc.2.2.get kind)).map fun next =>
        (next.1, acc.2.1.set kind next.2.1, acc.2.2.set kind next.2.2)) acc = .ok result →
      ∀ kind, P kind (result.2.1.get kind) ∨
        (kind ∉ kinds ∧ result.2.1.get kind = acc.2.1.get kind)
  | [], acc, result, ran, kind => by
    simp only [List.foldlM_nil] at ran
    cases ran
    exact .inr ⟨List.not_mem_nil, rfl⟩
  | k :: rest, acc, result, ran, kind => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨acc', first, ran⟩ := bind_eq_ok ran
    obtain ⟨next, stepped, same⟩ := map_eq_ok first
    cases same
    have here := sound _ _ _ _ stepped
    rcases foldlM_set3 sound rest _ result ran kind with done | ⟨absent, kept⟩
    · exact .inl done
    · by_cases eq : kind = k
      · subst eq
        refine .inl ?_
        rw [kept]
        dsimp only
        rw [IndexViews.get_set_self]
        exact here
      · refine .inr ⟨fun inside => (List.mem_cons.mp inside).elim eq absent, ?_⟩
        rw [kept]
        dsimp only
        exact IndexViews.get_set_ne _ _ eq

open FvapiProof.Store.TierB in
theorem refreshViewsChunks_preserves {founder : String} {hash : Hash} {limits : Limits}
    {before state : State} {authority : Head} {initial : CandidateData} {old : IndexViews}
    {side : IndexSidecar} {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    {out : CandidateData × IndexViews × IndexSidecar}
    (exact : ∀ kind, TailExact enc before (old.get kind))
    (length : before.authority.toList.length = before.counters.operation)
    (extend : state.authority.toList = before.authority.toList ++ fresh)
    (counted : state.counters.operation = before.counters.operation + fresh.length)
    (ran : Fvapi.Store.refreshViewsChunks founder hash limits state authority initial old side enc
      fresh = .ok out) (kind : IndexKind) :
    TailExact enc state (out.2.1.get kind) ∧ (out.2.1.get kind).tailCount ≤ limits.tailOperations ∧
      (out.2.1.get kind).tailBytes ≤ limits.tailBytes := by
  rw [refreshViewsChunks_fold] at ran
  rcases foldlM_set3 (P := fun _ view => TailExact enc state view ∧
      view.tailCount ≤ limits.tailOperations ∧ view.tailBytes ≤ limits.tailBytes)
    (step := fun d k c => Fvapi.Store.refreshKindChunks founder hash limits state authority d k
      (old.get k) c fresh.length (tailBytes enc fresh))
    (fun _ k _ _ stepped => refreshKindChunks_exact (exact k) length extend counted stepped)
    indexKinds _ _ ran kind with done | ⟨absent, -⟩
  · exact done
  · exact absurd (mem_indexKinds kind) absent

open FvapiProof.Store.TierB in
/-- `viewsTailExact` (M4 T1) for the shipped seal: every view of the sealed root is exact for the
sealed state and within the limits, under the same premises. -/
theorem viewsTailExact_chunks {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (exact : ∀ kind, TailExact (eventValue candidate.address) before.state
      (before.layout.views.get kind))
    (length : before.state.authority.toList.length = before.state.counters.operation)
    (grown : before.state.authority.toList <+: state.authority.toList)
    (counted : state.counters.operation = state.authority.toList.length)
    (ran : sealBatchChunks founder hash limits before state candidate now = .ok root)
    (kind : IndexKind) :
    TailExact (eventValue candidate.address) root.state (root.layout.views.get kind) ∧
      (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
      (root.layout.views.get kind).tailBytes ≤ limits.tailBytes := by
  have extend : state.authority.toList = before.state.authority.toList ++
      state.authority.drop before.state.authority.length := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq]
    exact (List.prefix_iff_eq_append.mp grown).symm
  have grew : state.counters.operation = before.state.counters.operation +
      (state.authority.drop before.state.authority.length).length := by
    have shorter := grown.length_le
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, List.length_drop]
    omega
  unfold sealBatchChunks at ran
  dsimp only at ran
  obtain ⟨⟨d1, h1, w1⟩, -, ran⟩ := bind_eq_ok ran
  obtain ⟨⟨d2, h2, w2⟩, -, ran⟩ := bind_eq_ok ran
  obtain ⟨⟨d3, h3, w3⟩, -, ran⟩ := bind_eq_ok ran
  obtain ⟨⟨d4, h4, w4⟩, -, ran⟩ := bind_eq_ok ran
  obtain ⟨⟨d5, views, side⟩, refreshed, ran⟩ := bind_eq_ok ran
  dsimp only at ran
  obtain ⟨sealedRoot, finished, ran⟩ := bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  obtain ⟨stateEq, layoutEq, -, -, -⟩ := FvapiProof.Store.N4Spine.finishLive_spec finished
  show TailExact (eventValue candidate.address) sealedRoot.state
      (sealedRoot.layout.views.get kind) ∧
    (sealedRoot.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
    (sealedRoot.layout.views.get kind).tailBytes ≤ limits.tailBytes
  rw [stateEq, layoutEq]
  exact refreshViewsChunks_preserves exact length extend grew refreshed kind

/-- M4 T1-err for the sidecar refresh: a view covering past the counter fails `.corrupt .graph`
before its running total or any checkpoint. -/
theorem refreshKindChunks_guard {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {freshCount freshBytes : Nat}
    (past : state.counters.operation < view.covered) :
    Fvapi.Store.refreshKindChunks founder hash limits state authority data kind view chunks
      freshCount freshBytes = .error (.corrupt .graph) := by
  unfold Fvapi.Store.refreshKindChunks
  simp only [past, ↓reduceIte]

theorem refreshViewsChunks_guard {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {initial : CandidateData} {old : IndexViews}
    {side : IndexSidecar} {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    (past : state.counters.operation < (old.get .entries).covered) :
    Fvapi.Store.refreshViewsChunks founder hash limits state authority initial old side enc fresh =
      .error (.corrupt .graph) := by
  rw [refreshViewsChunks_fold]
  simp only [indexKinds, List.foldlM_cons, refreshKindChunks_guard past]
  rfl

#print axioms viewsTailExact_chunks
#print axioms refreshViewsChunks_guard

end Tails

section Live

open FvapiProof.Store.LiveSeal FvapiProof.Store.N4Spine in
/-- `sealBatchLive_spec` for the shipped seal: the root keeps the candidate's bytes and its live
set = the previous one advanced by the root walk (under the SW-N4 writer premises). -/
theorem sealBatchChunks_spec (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (inv : SpineInv hash before) (keeps : Keeps before.data candidate)
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    Keeps candidate root.data ∧ ∃ fast found,
      traverseLive hash root.data.observe before.live addressKeyBudget {}
        [.enter (.record root.reference)] [] = (.ok fast, found) ∧
      root.live = before.live.advance found (some (objectKey (.record root.reference)))
        (some (objectKey (.record before.reference))) ∧
      root.fresh = found.map LiveNew.key := by
  obtain ⟨⟨validA, validR, validAn, validC⟩, storedA, storedR, storedAn, storedC⟩ := inv
  unfold sealBatchChunks at sealed
  dsimp only at sealed
  obtain ⟨⟨d1, h1, w1⟩, r1, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c1 := certified_stored (founder := founder) storedA keeps
  have k1 := appendItemsSpine_keeps shape callerValid validA c1 r1
  dsimp only at sealed
  obtain ⟨⟨d2, h2, w2⟩, r2, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c2 := certified_stored (founder := founder) storedR (keeps_trans keeps k1)
  have k12 := appendItemsSpine_keeps shape callerValid validR c2 r2
  dsimp only at sealed
  obtain ⟨⟨d3, h3, w3⟩, r3, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c3 := certified_stored (founder := founder) storedAn
    (keeps_trans keeps (keeps_trans k1 k12))
  have k23 := appendItemsSpine_keeps shape callerValid validAn c3 r3
  dsimp only at sealed
  obtain ⟨⟨d4, h4, w4⟩, r4, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c4 := certified_stored (founder := founder) storedC
    (keeps_trans keeps (keeps_trans k1 (keeps_trans k12 k23)))
  have k34 := appendItemsSpine_keeps shape callerValid validC c4 r4
  dsimp only at sealed
  obtain ⟨⟨d5, views, side⟩, r5, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have keepsFive : Keeps candidate d5 := keeps_trans k1 (keeps_trans k12 (keeps_trans k23
    (keeps_trans k34 (refreshViewsChunks_keeps r5))))
  dsimp only at sealed
  obtain ⟨sealedRoot, r6, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  unfold Fvapi.Store.finishLive at r6
  dsimp only at r6
  by_cases same : founder = state.founder
  case neg =>
    simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at r6
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at r6
  obtain ⟨⟨written, reference⟩, put, r6⟩ := FvapiProof.Store.TierB.bind_eq_ok r6
  obtain ⟨fast, walked, r6⟩ := FvapiProof.Store.TierB.bind_eq_ok r6
  simp only [pure, Except.pure, Except.ok.injEq] at r6
  subst r6
  refine ⟨keeps_trans keepsFive (putRecord_keeps put), fast, _, Prod.ext walked rfl, ?_, rfl⟩
  simp

open FvapiProof.Store.LiveSeal FvapiProof.Store.LiveExact in
/-- SW-K1 `liveExact_seal` for the shipped seal. -/
theorem exact_seal_chunks (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (exact : LiveExact hash before.data.observe before.live before.reference)
    (inv : FvapiProof.Store.N4Spine.SpineInv hash before) (keeps : Keeps before.data candidate)
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    LiveExact hash root.data.observe root.live root.reference := by
  obtain ⟨keepsRoot, fast, found, walked, liveEq, -⟩ :=
    sealBatchChunks_spec shape callerValid inv keeps sealed
  exact exact_of_walk exact keeps keepsRoot walked liveEq

open FvapiProof.Store.N6Index in
/-- SW-N6a `sealBatchIdx_exact` for the shipped seal: its gens/rows sidecars stay exact. -/
theorem sealBatchChunks_n6 {founder : String} {limits : Limits} {before : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat} {after : SealedRoot}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok after)
    (genExact : GenExact before.gens before.state) (rowExact : RowExact before.rows before.state)
    (grown : Extends before.state state) :
    GenExact after.gens after.state ∧ RowExact after.rows after.state := by
  unfold sealBatchChunks at sealed
  dsimp only at sealed
  obtain ⟨⟨d1, h1, w1⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨d2, h2, w2⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨d3, h3, w3⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨d4, h4, w4⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨d5, views, side⟩, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨sealedRoot, finished, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  have stateEq := FvapiProof.Store.N6Seal.finishLive_state finished
  dsimp only
  rw [stateEq]
  exact ⟨genExact_extend genExact grown.1, rowExact_extend rowExact grown.2⟩

#print axioms exact_seal_chunks
#print axioms sealBatchChunks_n6

end Live

end FvapiProof.Store.K2Seal
