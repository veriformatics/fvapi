import FvapiProof.Store.F2Chunks

open private Fvapi.Store.checkpointChunks Fvapi.Store.refreshKindChunks
  Fvapi.Store.refreshViewsChunks from FvapiRef.Store.Seal
open private Fvapi.Store.checkpointChunksCore Fvapi.Store.refreshKindChunksCore
  from Fvapi.Store.Seal
open private Fvapi.Store.Startup.reconstruct from FvapiRef.Store.Startup
open private Fvapi.Store.CandidateData.objects Fvapi.Store.objectAddress
  from Fvapi.Store.Candidates

/-! Store walks SW-K2, part-size cache (scientist-22 F1): the shipped seal reads a clean part's
block count from `SealedRoot.sizes` on a hit instead of walking its items (the map is empty after
genesis + every open: a kind's first crossing then walks its clean parts). This part: the sized
crossing loop is the frozen one whenever each part's cached count is its length
(`checkpointChunksCore_eq`); a map entry is witnessed by a stored chunk record (`SizesStored`, no
hash-injectivity premise), which makes a clean part's cached count exact. -/
namespace FvapiProof.Store.K2Sizes

open Fvapi.Store FvapiProof.Store.K2Clean FvapiProof.Store.LiveSeal FvapiProof.Store.F2Consumers

variable {hash : Fvapi.Store.Hash}

section Loop

theorem forIn_eq_mem {α σ ε : Type} (f g : α → σ → Except ε (ForInStep σ)) :
    ∀ (xs : List α), (∀ a ∈ xs, ∀ s, f a s = g a s) → ∀ (s : σ), forIn xs s f = forIn xs s g
  | [], _, _ => rfl
  | a :: rest, same, s => by
    rw [List.forIn_cons, List.forIn_cons, same a List.mem_cons_self s]
    apply FvapiProof.Store.N4Spine.bind_congr_ok
    intro step _
    cases step with
    | done b => rfl
    | yield b => exact forIn_eq_mem f g rest (fun x hx => same x (List.mem_cons_of_mem _ hx)) b

/-- Two loops over one list with equal bodies on its members, feeding equal continuations. -/
theorem loop_bridge_eq {α σ ε γ : Type} {f g : α → σ → Except ε (ForInStep σ)}
    {xs : List α} {s : σ} {kS kF : σ → Except ε γ}
    (same : ∀ a ∈ xs, ∀ s, f a s = g a s) (fin : ∀ r, forIn xs s g = .ok r → kS r = kF r) :
    (forIn xs s f >>= kS) = (forIn xs s g >>= kF) := by
  rw [forIn_eq_mem f g xs same s]
  exact FvapiProof.Store.N4Spine.bind_congr_ok fin

/-- Two loops over one list with equal bodies on its members, feeding continuations: the first
equals the second mapped. -/
theorem loop_bridge_mem {α σ ε γ δ : Type} {f g : α → σ → Except ε (ForInStep σ)}
    {xs : List α} {s : σ} {kS : σ → Except ε γ} {kF : σ → Except ε δ} {m : δ → γ}
    (same : ∀ a ∈ xs, ∀ s, f a s = g a s)
    (fin : ∀ r, forIn xs s g = .ok r → kS r = (kF r).map m) :
    (forIn xs s f >>= kS) = (forIn xs s g >>= kF).map m := by
  rw [forIn_eq_mem f g xs same s, FvapiProof.Store.N4Spine.map_bind']
  exact FvapiProof.Store.N4Spine.bind_congr_ok fin

/-- The sized crossing's loop + tail = the frozen crossing when every part's cached count is its
length. -/
theorem checkpointChunksCore_eq {founder : String} {hash : Hash} {state : State}
    {authority : Head} {initial : CandidateData} {kind : IndexKind} {chunks : IndexChunks}
    {sizes : ChunkSizes}
    (exact : ∀ e ∈ chunks.parts.toList, partSize sizes e.2 = e.2.items.length) :
    Fvapi.Store.checkpointChunksCore founder hash state authority initial kind chunks sizes =
      Fvapi.Store.checkpointChunks founder hash state authority initial kind chunks := by
  unfold Fvapi.Store.checkpointChunksCore Fvapi.Store.checkpointChunks
  refine loop_bridge_eq ?_ (fun _ _ => rfl)
  intro a member s
  obtain ⟨bound, part⟩ := a
  have same := exact (bound, part) member
  dsimp only at same ⊢
  simp only [same]
  rfl

theorem refreshKindChunksCore_eq {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {sizes : ChunkSizes} {freshCount freshBytes : Nat}
    (exact : ∀ e ∈ chunks.parts.toList, partSize sizes e.2 = e.2.items.length) :
    Fvapi.Store.refreshKindChunksCore founder hash limits state authority data kind view chunks
        sizes freshCount freshBytes =
      Fvapi.Store.refreshKindChunks founder hash limits state authority data kind view chunks
        freshCount freshBytes := by
  unfold Fvapi.Store.refreshKindChunksCore Fvapi.Store.refreshKindChunks
  rw [checkpointChunksCore_eq exact]

theorem refreshViewsChunksCore_fold (founder : String) (hash : Hash) (limits : Limits)
    (state : State) (authority : Head) (initial : CandidateData) (old : IndexViews)
    (side : IndexSidecar) (sizes : IndexSizes) (enc : Event → Fvapi.Json.Value)
    (fresh : List Event) :
    Fvapi.Store.refreshViewsChunksCore founder hash limits state authority initial old side sizes
        enc fresh =
      indexKinds.foldlM (init := (initial, old, side)) fun acc kind =>
        (Fvapi.Store.refreshKindChunksCore founder hash limits state authority acc.1 kind
          (old.get kind) (acc.2.2.get kind) (sizes.get kind) fresh.length
          (tailBytes enc fresh)).map fun next =>
            (next.1, acc.2.1.set kind next.2.1, acc.2.2.set kind next.2.2) := by
  unfold Fvapi.Store.refreshViewsChunksCore
  simp only [indexKinds, List.foldlM_cons, List.foldlM_nil, bind_pure]

/-- Two folds over one list with equal steps wherever the invariant on the remaining list holds,
the invariant kept by the second fold's steps. -/
theorem foldlM_eq_inv {α σ ε : Type} (f g : σ → α → Except ε σ) (inv : List α → σ → Prop)
    (step : ∀ a rest s, inv (a :: rest) s → f s a = g s a)
    (keep : ∀ a rest s s', inv (a :: rest) s → g s a = .ok s' → inv rest s') :
    ∀ (xs : List α) (s : σ), inv xs s → xs.foldlM f s = xs.foldlM g s
  | [], _, _ => rfl
  | a :: rest, s, holds => by
    rw [List.foldlM_cons, List.foldlM_cons, step a rest s holds]
    apply FvapiProof.Store.N4Spine.bind_congr_ok
    intro s' ran
    exact foldlM_eq_inv f g inv step keep rest s' (keep a rest s s' holds ran)

/-- The sized views refresh = the frozen one when every kind's parts have exact cached counts. -/
theorem refreshViewsChunksCore_eq {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {initial : CandidateData} {old : IndexViews}
    {side : IndexSidecar} {sizes : IndexSizes} {enc : Event → Fvapi.Json.Value}
    {fresh : List Event}
    (exact : ∀ kind, ∀ e ∈ (side.get kind).parts.toList,
      partSize (sizes.get kind) e.2 = e.2.items.length) :
    Fvapi.Store.refreshViewsChunksCore founder hash limits state authority initial old side sizes
        enc fresh =
      Fvapi.Store.refreshViewsChunks founder hash limits state authority initial old side enc
        fresh := by
  rw [refreshViewsChunksCore_fold, FvapiProof.Store.K2Seal.refreshViewsChunks_fold]
  apply foldlM_eq_inv (inv := fun ks acc => ks.Nodup ∧ ∀ k ∈ ks, acc.2.2.get k = side.get k)
  · intro a rest s holds
    have here : s.2.2.get a = side.get a := holds.2 a List.mem_cons_self
    rw [refreshKindChunksCore_eq (by rw [here]; exact exact a)]
  · intro a rest s s' holds ran
    obtain ⟨next, -, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok ran
    refine ⟨(List.nodup_cons.mp holds.1).2, fun k member => ?_⟩
    have ne : k ≠ a := fun same => (List.nodup_cons.mp holds.1).1 (same ▸ member)
    rw [FvapiProof.Store.K2Seal.get_set_ne _ _ ne]
    exact holds.2 k (List.mem_cons_of_mem _ member)
  · exact ⟨indexKinds_nodup, fun _ _ => rfl⟩

open FvapiProof.Store.LiveSeal in
/-- A crossing with cached counts only adds held objects. -/
theorem checkpointCore_keeps {founder : String} {hash : Hash} {state : State}
    {authority : Head} {initial : CandidateData} {kind : IndexKind} {chunks : IndexChunks}
    {sizes : ChunkSizes} {sealed : CandidateData} {reference : AnyRecordRef} {out : IndexChunks}
    (ran : Fvapi.Store.checkpointChunksCore founder hash state authority initial kind chunks
      sizes = .ok (sealed, reference, out)) : Keeps initial sealed := by
  unfold Fvapi.Store.checkpointChunksCore at ran
  dsimp only at ran
  obtain ⟨⟨d, p, b, n⟩, loopRan, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  have keepLoop := FvapiProof.Store.K2Seal.forIn_mem_preserves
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
theorem refreshKindCore_keeps {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {sizes : ChunkSizes} {freshCount freshBytes : Nat}
    {out : CandidateData × IndexView × IndexChunks}
    (ran : Fvapi.Store.refreshKindChunksCore founder hash limits state authority data kind view
      chunks sizes freshCount freshBytes = .ok out) : Keeps data out.1 := by
  unfold Fvapi.Store.refreshKindChunksCore at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · obtain ⟨built, builtRan, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok ran
      obtain ⟨sealed, reference, chunks'⟩ := built
      exact checkpointCore_keeps builtRan
    · simp only [Except.ok.injEq] at ran
      subst ran
      exact keeps_refl data

open FvapiProof.Store.LiveSeal in
theorem refreshViewsCore_keeps {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {initial : CandidateData} {old : IndexViews}
    {side : IndexSidecar} {sizes : IndexSizes} {enc : Event → Fvapi.Json.Value}
    {fresh : List Event} {out : CandidateData × IndexViews × IndexSidecar}
    (ran : Fvapi.Store.refreshViewsChunksCore founder hash limits state authority initial old side
      sizes enc fresh = .ok out) : Keeps initial out.1 := by
  rw [refreshViewsChunksCore_fold] at ran
  refine foldlM_keeps_by Prod.fst _ ?_ _ _ _ ran
  intro acc kind after stepped
  obtain ⟨next, nextAt, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok stepped
  exact refreshKindCore_keeps nextAt

/-- The core seal = the frozen seal when the extended sidecar's parts have exact cached counts. -/
theorem sealBatchChunksCore_eq {founder : String} {limits : Limits} {before : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (exact : ∀ kind, ∀ e ∈ ((before.chunks.extend before.state state).get kind).parts.toList,
      partSize (before.sizes.get kind) e.2 = e.2.items.length) :
    sealBatchChunksCore founder hash limits before state candidate now =
      sealBatchChunks founder hash limits before state candidate now := by
  unfold sealBatchChunksCore sealBatchChunks
  simp only [refreshViewsChunksCore_eq exact]

/-- The shipped (sized) seal = the frozen seal + the new size cache. -/
theorem sealBatchChunksSized_eq {founder : String} {limits : Limits} {before : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (exact : ∀ kind, ∀ e ∈ ((before.chunks.extend before.state state).get kind).parts.toList,
      partSize (before.sizes.get kind) e.2 = e.2.items.length) :
    sealBatchChunksSized founder hash limits before state candidate now =
      (sealBatchChunks founder hash limits before state candidate now).map fun root =>
        { root with sizes := sizesAfter before root } := by
  unfold sealBatchChunksSized
  rw [sealBatchChunksCore_eq exact]

end Loop

section Stored

/-- A record read depends on the reference's kind + digest alone. -/
theorem records_digest {data : CandidateData} {r r' : AnyRecordRef} {p p' : Fvapi.Json.Value}
    (kindIs : r.kind = r'.kind) (digestIs : r.digest = r'.digest)
    (found : data.world.records r = some p) (found' : data.world.records r' = some p') :
    p = p' := by
  have key : objectKey (.record r) = objectKey (.record r') := by
    simp only [objectKey, digestIs]
  have same : data.world.records r = data.world.records r' := by
    simp only [CandidateData.world, key, kindIs]
  rw [same, found'] at found
  exact (Option.some.inj found).symm

/-- Every size-cache entry is witnessed by a stored index-chunk record of that digest holding that
many items (no hash-injectivity premise: a record read depends on kind + digest alone). -/
def SizesStored (sizes : IndexSizes) (data : CandidateData) : Prop :=
  ∀ kind d n, (sizes.get kind).get? d = some n →
    ∃ r p, r.kind = .indexChunk ∧ r.digest.hex = d ∧ data.world.records r = some p ∧
      (arrayAt p "items").length = n

theorem sizesStored_empty (data : CandidateData) : SizesStored {} data := by
  intro kind d n found
  cases kind <;> simp [IndexSizes.get] at found

theorem sizesStored_keeps {sizes : IndexSizes} {data data' : CandidateData}
    (stored : SizesStored sizes data) (keeps : Keeps data data') : SizesStored sizes data' := by
  intro kind d n found
  obtain ⟨r, p, kindIs, digestIs, record, len⟩ := stored kind d n found
  exact ⟨r, p, kindIs, digestIs, FvapiProof.Store.F2Seal.keeps_records keeps record, len⟩

/-- A part whose ref holds its canonical chunk has its cached count exact. -/
theorem partSize_held {founder : String} {data : CandidateData} {kind : IndexKind}
    {sizes : IndexSizes} {part : IndexPart} (stored : SizesStored sizes data)
    (held : Held founder hash data kind part) :
    partSize (sizes.get kind) part = part.items.length := by
  unfold partSize
  cases refIs : part.ref with
  | none => rfl
  | some r =>
    simp only
    cases hit : (sizes.get kind).get? r.digest.hex with
    | none => rfl
    | some n =>
      simp only [Option.getD_some]
      obtain ⟨rIs, -, ⟨v, decodes⟩, -, observed⟩ := held r refIs
      have rKind : r.kind = .indexChunk := by
        rw [rIs]
        rfl
      have record := records_of_held rKind observed decodes
      obtain ⟨r0, p0, kind0, digest0, record0, len0⟩ := stored kind r.digest.hex n hit
      have digestEq : r.digest = r0.digest := by
        show Digest.mk r.digest.hex = Digest.mk r0.digest.hex
        rw [digest0]
      have same := records_digest (rKind.trans kind0.symm) digestEq record record0
      rw [← len0, ← same, chunkValue_items, List.length_map]

/-- The extended sidecar's parts have exact cached counts (each clean part is an old clean part:
`kept_sidecar`). -/
theorem partSize_extend {founder : String} {before : SealedRoot} {state : State}
    (clean : CleanRefs founder hash before.chunks before.data)
    (stored : SizesStored before.sizes before.data) (kind : IndexKind) :
    ∀ e ∈ ((before.chunks.extend before.state state).get kind).parts.toList,
      partSize (before.sizes.get kind) e.2 = e.2.items.length := by
  intro e member
  obtain ⟨k, p⟩ := e
  have found := (FvapiProof.Store.K2Tree.mem_toList _ k p).mp member
  rcases kept_sidecar before.chunks before.state state kind k p found with none | ⟨k', old⟩
  · simp only [partSize, none]
  · exact partSize_held stored (clean kind k' p old)

/-- Every entry of a crossed kind's new map names a part's ref digest and that part's count. -/
theorem freshSizes_found {sizes : ChunkSizes} {parts : IndexParts} {d : String} {n : Nat}
    (found : (freshSizes sizes parts).get? d = some n) :
    ∃ (k : List KeyAtom) (p : IndexPart) (r : AnyRecordRef), parts[k]? = some p ∧
      p.ref = some r ∧ r.digest.hex = d ∧ partSize sizes p = n := by
  unfold freshSizes at found
  rw [Std.TreeMap.foldl_eq_foldl_toList] at found
  have general : ∀ (xs : List (List KeyAtom × IndexPart)) (init : ChunkSizes),
      (xs.foldl (fun map e => match e.2.ref with
        | some reference => map.insert reference.digest.hex (partSize sizes e.2)
        | none => map) init).get? d = some n →
      init.get? d = some n ∨
        ∃ e ∈ xs, ∃ r, e.2.ref = some r ∧ r.digest.hex = d ∧ partSize sizes e.2 = n := by
    intro xs
    induction xs with
    | nil => exact fun init h => .inl h
    | cons e rest ih =>
      intro init h
      rcases ih _ h with here | later
      · cases refIs : e.2.ref with
        | none =>
          simp only [refIs] at here
          exact .inl here
        | some r =>
          simp only [refIs, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
            Std.LawfulEqCmp.compare_eq_iff_eq] at here
          split at here
          · rename_i same
            cases here
            exact .inr ⟨e, List.mem_cons_self, r, refIs, same, rfl⟩
          · rw [← Std.TreeMap.get?_eq_getElem?] at here
            exact .inl here
      · obtain ⟨e', member, r, refIs, digestIs, sizeIs⟩ := later
        exact .inr ⟨e', List.mem_cons_of_mem _ member, r, refIs, digestIs, sizeIs⟩
  rcases general _ _ found with empty | ⟨e, member, r, refIs, digestIs, sizeIs⟩
  · simp at empty
  · exact ⟨e.1, e.2, r, (FvapiProof.Store.K2Tree.mem_toList _ e.1 e.2).mp member, refIs,
      digestIs, sizeIs⟩

theorem sizesAfter_get (before root : SealedRoot) (kind : IndexKind) :
    (sizesAfter before root).get kind =
      if (root.layout.views.get kind).checkpoint != (before.layout.views.get kind).checkpoint
      then freshSizes (before.sizes.get kind) (root.chunks.get kind).parts
      else before.sizes.get kind := by
  cases kind <;> rfl

/-- The sized seal's new cache is witnessed in the new root's data: a quiet kind's old entries
persist, a crossed kind's entries name its final parts' stored chunks (`CleanRefs` of the root). -/
theorem sizesStored_after {founder : String} {before root : SealedRoot}
    (stored : SizesStored before.sizes before.data) (keeps : Keeps before.data root.data)
    (cleanRoot : CleanRefs founder hash root.chunks root.data) :
    SizesStored (sizesAfter before root) root.data := by
  have storedRoot := sizesStored_keeps stored keeps
  intro kind d n found
  rw [sizesAfter_get] at found
  split at found
  · obtain ⟨k, p, r, partAt, refIs, digestIs, sizeIs⟩ := freshSizes_found found
    have held := cleanRoot kind k p partAt
    obtain ⟨rIs, -, ⟨v, decodes⟩, -, observed⟩ := held r refIs
    have rKind : r.kind = .indexChunk := by
      rw [rIs]
      rfl
    refine ⟨r, _, rKind, digestIs, records_of_held rKind observed decodes, ?_⟩
    rw [chunkValue_items, List.length_map, ← sizeIs]
    exact (partSize_held storedRoot held).symm
  · exact storedRoot kind d n found

/-- `finishLive`'s root carries no size cache. -/
theorem finishLive_sizes {founder : String} {hash : Hash} {state : State} {data : CandidateData}
    {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)} {now : Nat}
    {root : SealedRoot}
    (ran : Fvapi.Store.finishLive founder hash state data layout before now = .ok root) :
    root.sizes = {} := by
  unfold Fvapi.Store.finishLive at ran
  dsimp only at ran
  by_cases same : founder = state.founder
  case neg =>
    simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at ran
  obtain ⟨⟨written, reference⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨_, _, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  rfl

/-- The frozen seal's root carries no size cache. -/
theorem sealBatchChunks_sizes {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    root.sizes = {} := by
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
  show sealedRoot.sizes = {}
  exact finishLive_sizes finished

/-- Genesis carries no size cache. -/
theorem sealGenesisLive_sizes {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder hash store now = .ok root) : root.sizes = {} := by
  unfold sealGenesisLive at sealed
  exact finishLive_sizes sealed

/-- A reconstructed (opened) root carries no size cache. -/
theorem reconstruct_sizes {hash : Hash} {limits : Limits} {current generation : Fvapi.Json.Value}
    {root : AnyRecordRef} {cache : ReadCache} {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache selected =
      .ok sealed) : sealed.sizes = {} := by
  open FvapiProof.Store.StartupSound in
  unfold Fvapi.Store.Startup.reconstruct at accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨values, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨initial, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨⟨working, data⟩, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨authority, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨requests, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨answers, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨changes, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨views, -, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  rfl

/-- Both startup routes open a root without a size cache. -/
theorem startup_sizes {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) : sealed.sizes = {} := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  exact reconstruct_sizes recon

end Stored

#print axioms checkpointChunksCore_eq
#print axioms sealBatchChunksSized_eq

end FvapiProof.Store.K2Sizes
