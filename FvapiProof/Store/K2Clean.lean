import FvapiProof.Store.BuiltRecord
import FvapiProof.Store.K2Seal

open private Fvapi.Store.checkpointChunks Fvapi.Store.refreshKindChunks
  Fvapi.Store.refreshViewsChunks Fvapi.Store.appendItemsSpine from FvapiRef.Store.Seal
open private Fvapi.Store.writeSpine from FvapiRef.Store.Prepare
open private Fvapi.Store.insertObject Fvapi.Store.CandidateData.logical Fvapi.Store.logicalAddress
  from Fvapi.Store.Candidates

/-! Store walks SW-K2 (clean refs): a sidecar part's recorded chunk ref (`Held`) names an
index-chunk record whose key holds, in the root's data, the canonical bytes of the founder's chunk
of that kind with the part's items serialized through the root's own logical bindings, each item's
logical refs bound there (no hash-injectivity premise: the bytes are stated at the ref's key).
The seal's writers change objects alone (`SameLogical`), so the candidate's bindings are the
root's; an edit keeps a ref only on an old part value (`Kept`); bindings that only grow
(`LogicalKeeps`) + kept bytes carry `Held`; a crossing records `Held` refs on its dirty parts. -/
namespace FvapiProof.Store.K2Clean

open Fvapi.Store Std FvapiProof.Store.K2Tree FvapiProof.Store.K2Parts FvapiProof.Store.K2Index
  FvapiProof.Store.K2Seal FvapiProof.Store.LiveSeal

variable {hash : Fvapi.Store.Hash}

section Logical

/-- Equal private logical maps (objects may differ). -/
def SameLogical (a b : CandidateData) : Prop :=
  Fvapi.Store.CandidateData.logical a = Fvapi.Store.CandidateData.logical b

theorem sameLogical_refl (a : CandidateData) : SameLogical a a := rfl

theorem sameLogical_trans {a b c : CandidateData} (first : SameLogical a b)
    (second : SameLogical b c) : SameLogical a c := Eq.trans first second

theorem sameLogical_address {a b : CandidateData} (same : SameLogical a b) :
    a.address = b.address := by
  funext l
  simp only [CandidateData.address]
  rw [same]

theorem insertObject_logical {data after : CandidateData} {reference : ObjectRef} {bytes : Bytes}
    (inserted : Fvapi.Store.insertObject data reference bytes = .ok after) :
    SameLogical data after := by
  unfold Fvapi.Store.insertObject at inserted
  dsimp only at inserted
  split at inserted
  · split at inserted
    · cases inserted
      rfl
    · cases inserted
  · cases inserted
    rfl

theorem putRecord_logical {data after : CandidateData} {hash : Hash} {kind : Kind}
    {payload : Fvapi.Json.Value} {reference : AnyRecordRef}
    (stored : data.putRecord hash kind payload = .ok (after, reference)) :
    SameLogical data after := by
  unfold CandidateData.putRecord at stored
  dsimp only at stored
  rw [BuiltRecord.decodeBuilt_eq] at stored
  split at stored
  next =>
    change (Except.error (.corrupt .reference) : Except ReadError (CandidateData × AnyRecordRef)) =
      .ok (after, reference) at stored
    cases stored
  next =>
    change Except.bind (decodeRecord kind (encodeRecord kind payload)) (fun _ =>
      (Fvapi.Store.insertObject data
        (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).size⟩)
        (encodeRecord kind payload)).map (fun result =>
          (result, (⟨kind, hash (encodeRecord kind payload),
            (encodeRecord kind payload).size⟩ : AnyRecordRef)))) =
      .ok (after, reference) at stored
    cases decoded : decodeRecord kind (encodeRecord kind payload) with
    | error error => rw [decoded] at stored; cases stored
    | ok value =>
      simp only [decoded, Except.bind] at stored
      cases inserted : Fvapi.Store.insertObject data
          (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).size⟩)
          (encodeRecord kind payload) with
      | error error => rw [inserted] at stored; cases stored
      | ok result =>
        rw [inserted] at stored
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at stored
        obtain ⟨rfl, -⟩ := stored
        exact insertObject_logical inserted

/-- A fold whose every step keeps a reflexive, transitive relation keeps it end to end. -/
theorem foldlM_rel {α σ : Type} (R : σ → σ → Prop) (refl : ∀ s, R s s)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (f : σ → α → Except ReadError σ)
    (step : ∀ s item s', f s item = .ok s' → R s s') :
    ∀ (items : List α) (initial result : σ), items.foldlM f initial = .ok result →
      R initial result
  | [], initial, result, ran => by
    simp only [List.foldlM_nil] at ran
    cases ran
    exact refl _
  | item :: rest, initial, result, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨middle, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    exact trans (step initial item middle first)
      (foldlM_rel R refl trans f step rest middle result ran)

/-- A relation every object write keeps: reflexive, transitive, kept by `putRecord`. -/
structure WriteRel (R : CandidateData → CandidateData → Prop) : Prop where
  refl : ∀ d, R d d
  trans : ∀ {a b c}, R a b → R b c → R a c
  put : ∀ {d d' : CandidateData} {hash : Hash} {kind : Kind} {payload : Fvapi.Json.Value}
    {r : AnyRecordRef}, d.putRecord hash kind payload = .ok (d', r) → R d d'

theorem keepsRel : WriteRel Keeps := ⟨keeps_refl, keeps_trans, putRecord_keeps⟩

theorem logicalRel : WriteRel SameLogical :=
  ⟨sameLogical_refl, sameLogical_trans, putRecord_logical⟩

/-- Bytes kept and bindings unchanged, together. -/
abbrev Grown (a b : CandidateData) : Prop := Keeps a b ∧ SameLogical a b

theorem grownRel : WriteRel Grown :=
  ⟨fun d => ⟨keeps_refl d, sameLogical_refl d⟩,
    fun first second => ⟨keeps_trans first.1 second.1, sameLogical_trans first.2 second.2⟩,
    fun put => ⟨putRecord_keeps put, putRecord_logical put⟩⟩

variable {R : CandidateData → CandidateData → Prop}

theorem nodeStep_rel (w : WriteRel R) {founder : String} {hash : Hash} {directory : Directory}
    {data after : CandidateData}
    (ran : FvapiProof.Store.N4Spine.nodeStep founder hash directory data = .ok after) :
    R data after := by
  unfold FvapiProof.Store.N4Spine.nodeStep at ran
  obtain ⟨⟨stored, reference⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  dsimp only at ran
  split at ran
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact w.put put

theorem writeDirectory_rel (w : WriteRel R) (founder : String) (hash : Hash) :
    ∀ (fuel : Nat) (data : CandidateData) (directory : Directory) (after : CandidateData),
      Fvapi.Store.writeDirectory founder hash fuel data directory = .ok after → R data after
  | 0, data, directory, after, written => by
    rw [FvapiProof.Store.N4Spine.writeDirectory_zero] at written
    cases written
  | fuel + 1, data, directory, after, written => by
    rw [FvapiProof.Store.N4Spine.writeDirectory_succ] at written
    obtain ⟨middle, children, step⟩ := FvapiProof.Store.TierB.bind_eq_ok written
    refine w.trans ?_ (nodeStep_rel w step)
    cases directory with
    | leaf =>
      simp only [pure, Except.pure, Except.ok.injEq] at children
      subst children
      exact w.refl _
    | branch _ _ _ _ _ kids =>
      exact foldlM_rel R w.refl w.trans _
        (fun d child d' ran => writeDirectory_rel w founder hash fuel d child d' ran) kids _ _
        children

theorem writeSpine_rel (w : WriteRel R) (founder : String) (hash : Hash) :
    ∀ (fuel : Nat) (data : CandidateData) (directory : Directory) (after : CandidateData),
      Fvapi.Store.writeSpine founder hash fuel data directory = .ok after → R data after
  | 0, data, directory, after, written => by
    rw [FvapiProof.Store.N4Spine.writeSpine_zero] at written
    cases written
  | fuel + 1, data, directory, after, written => by
    rw [FvapiProof.Store.N4Spine.writeSpine_succ] at written
    obtain ⟨middle, children, step⟩ := FvapiProof.Store.TierB.bind_eq_ok written
    refine w.trans ?_ (nodeStep_rel w step)
    cases directory with
    | leaf =>
      simp only [pure, Except.pure, Except.ok.injEq] at children
      subst children
      exact w.refl _
    | branch _ _ _ _ _ kids =>
      dsimp only at children
      split at children
      · simp only [pure, Except.pure, Except.ok.injEq] at children
        subst children
        exact w.refl _
      · exact writeSpine_rel w founder hash fuel _ _ _ children

theorem prepareDirectory_rel (w : WriteRel R) {founder : String} {hash : Hash}
    {data after : CandidateData} {directory : Directory}
    (prepared : prepareDirectory founder hash data directory = .ok after) : R data after :=
  writeDirectory_rel w founder hash 8 data directory after prepared

theorem prepareSpine_rel (w : WriteRel R) {founder : String} {hash : Hash}
    {data after : CandidateData} {directory : Directory}
    (prepared : prepareSpine founder hash data directory = .ok after) : R data after :=
  writeSpine_rel w founder hash 8 data directory after prepared

theorem appendItemsSpine_rel (w : WriteRel R) {founder : String} {generation : Nat}
    {initial : CandidateData} {old : Head} {stored : Bool} {values : List Fvapi.Json.Value}
    {data : CandidateData} {head : Head} {flag : Bool}
    (ran : Fvapi.Store.appendItemsSpine founder hash generation initial old stored values =
      .ok (data, head, flag)) : R initial data := by
  unfold Fvapi.Store.appendItemsSpine at ran
  dsimp only at ran
  obtain ⟨⟨final, h, s⟩, loop, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, -, -⟩ := ran
  refine FvapiProof.Store.N4Spine.forIn_preserves
    (fun (s : CandidateData × Head × Bool) => R initial s.1) _ ?_ _ _ _ (w.refl _) loop
  rintro items ⟨d₀, h₀, s₀⟩ step same stepped
  obtain ⟨⟨written, reference⟩, put, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
  split at stepped
  · obtain ⟨next, bad, -⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp [throw, throwThe, MonadExceptOf.throw] at bad
  · obtain ⟨next, pureAt, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at pureAt
    subst pureAt
    split at stepped
    · obtain ⟨failed, bad, -⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
      simp [throw, throwThe, MonadExceptOf.throw] at bad
    · split at stepped
      · obtain ⟨prepared, prepare, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
        simp only [pure, Except.pure, Except.ok.injEq] at stepped
        subst stepped
        exact ⟨_, rfl, w.trans same (w.trans (w.put put) (prepareSpine_rel w prepare))⟩
      · obtain ⟨prepared, prepare, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
        simp only [pure, Except.pure, Except.ok.injEq] at stepped
        subst stepped
        exact ⟨_, rfl, w.trans same (w.trans (w.put put) (prepareDirectory_rel w prepare))⟩

theorem checkpointChunks_rel (w : WriteRel R) {founder : String} {hash : Hash} {state : State}
    {authority : Head} {initial : CandidateData} {kind : IndexKind} {chunks : IndexChunks}
    {sealed : CandidateData} {reference : AnyRecordRef} {out : IndexChunks}
    (ran : Fvapi.Store.checkpointChunks founder hash state authority initial kind chunks =
      .ok (sealed, reference, out)) : R initial sealed := by
  unfold Fvapi.Store.checkpointChunks at ran
  dsimp only at ran
  obtain ⟨⟨d, p, b, n⟩, loopRan, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  have relLoop := forIn_mem_preserves
    (fun (s : CandidateData × IndexParts × Array Block × Nat) => R initial s.1)
    chunks.parts.toList _ ?keep chunks.parts.toList (fun _ member => member) _ _
    (w.refl _) loopRan
  case keep =>
    rintro ⟨bound, part⟩ - ⟨d₀, p₀, b₀, n₀⟩ step same ran₀
    dsimp only at ran₀
    split at ran₀
    · simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      exact ⟨_, rfl, same⟩
    · obtain ⟨⟨w', r⟩, put, ran₀⟩ := FvapiProof.Store.TierB.bind_eq_ok ran₀
      simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      exact ⟨_, rfl, w.trans same (w.put put)⟩
  split at ran
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · simp only [pure_bind] at ran
    split at ran
    · obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -, -⟩ := ran
      exact w.trans relLoop (w.put put)
    · obtain ⟨d', prepared, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -, -⟩ := ran
      exact w.trans relLoop (w.trans (prepareDirectory_rel w prepared) (w.put put))

theorem refreshKindChunks_rel (w : WriteRel R) {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {freshCount freshBytes : Nat}
    {out : CandidateData × IndexView × IndexChunks}
    (ran : Fvapi.Store.refreshKindChunks founder hash limits state authority data kind view chunks
      freshCount freshBytes = .ok out) : R data out.1 := by
  unfold Fvapi.Store.refreshKindChunks at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · obtain ⟨built, builtRan, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok ran
      obtain ⟨sealed, reference, chunks'⟩ := built
      exact checkpointChunks_rel w builtRan
    · simp only [Except.ok.injEq] at ran
      subst ran
      exact w.refl data

theorem refreshViewsChunks_rel (w : WriteRel R) {founder : String} {hash : Hash}
    {limits : Limits} {state : State} {authority : Head} {initial : CandidateData}
    {old : IndexViews} {side : IndexSidecar} {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    {out : CandidateData × IndexViews × IndexSidecar}
    (ran : Fvapi.Store.refreshViewsChunks founder hash limits state authority initial old side enc
      fresh = .ok out) : R initial out.1 := by
  rw [refreshViewsChunks_fold] at ran
  refine foldlM_rel (fun (a b : CandidateData × IndexViews × IndexSidecar) => R a.1 b.1)
    (fun _ => w.refl _) (fun first second => w.trans first second) _ ?_ _ _ _ ran
  intro acc kind after stepped
  obtain ⟨next, nextAt, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok stepped
  exact refreshKindChunks_rel w nextAt

theorem finishLive_rel (w : WriteRel R) {founder : String} {hash : Hash} {state : State}
    {data : CandidateData} {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)}
    {now : Nat} {root : SealedRoot}
    (ran : Fvapi.Store.finishLive founder hash state data layout before now = .ok root) :
    R data root.data := by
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
  exact w.put put

/-- The shipped seal's four appends (premise-free form): the data they hand to the refresh. -/
theorem sealBatchChunks_steps {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    ∃ (d4 : CandidateData) (authority : Head) (views : IndexViews) (side : IndexSidecar)
      (d5 : CandidateData),
      (∀ {R : CandidateData → CandidateData → Prop}, WriteRel R → R candidate d4) ∧
      Fvapi.Store.refreshViewsChunks founder hash limits state authority d4 before.layout.views
        (before.chunks.extend before.state state) (eventValue candidate.address)
        (state.authority.drop before.state.authority.length) = .ok (d5, views, side) ∧
      root.chunks = side ∧
      (∀ {R : CandidateData → CandidateData → Prop}, WriteRel R → R d5 root.data) ∧
      root.layout.views = views ∧ root.layout.authority = authority ∧ root.state = state := by
  unfold sealBatchChunks at sealed
  dsimp only at sealed
  obtain ⟨⟨d1, h1, w1⟩, r1, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨d2, h2, w2⟩, r2, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨d3, h3, w3⟩, r3, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨d4, h4, w4⟩, r4, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨d5, views, side⟩, r5, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨sealedRoot, r6, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  obtain ⟨stateIs, layoutIs, -, -, -⟩ := FvapiProof.Store.N4Spine.finishLive_spec r6
  refine ⟨d4, h1, views, side, d5, fun w => ?_, r5, rfl, fun w => ?_, ?_, ?_, stateIs⟩
  · exact w.trans (appendItemsSpine_rel w r1) (w.trans (appendItemsSpine_rel w r2)
      (w.trans (appendItemsSpine_rel w r3) (appendItemsSpine_rel w r4)))
  · exact (finishLive_rel w r6 : _)
  · show sealedRoot.layout.views = views
    rw [layoutIs]
  · show sealedRoot.layout.authority = h1
    rw [layoutIs]

/-- The shipped seal writes objects alone (any `WriteRel`, e.g. `Keeps`, `SameLogical`). -/
theorem sealBatchChunks_rel (w : WriteRel R) {founder : String} {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    R candidate root.data := by
  obtain ⟨d4, authority, views, side, d5, first, refreshed, -, last, -⟩ :=
    sealBatchChunks_steps sealed
  exact w.trans (first w) (w.trans (refreshViewsChunks_rel w refreshed) (last w))

theorem sealBatchChunks_logical {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    SameLogical candidate root.data :=
  sealBatchChunks_rel logicalRel sealed

theorem sealBatchChunks_address {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    root.data.address = candidate.address :=
  (sameLogical_address (sealBatchChunks_logical sealed)).symm

end Logical

section Kept

/-- Every part of `new` has no recorded chunk or is a part value of `old`. -/
def Kept (old new : IndexParts) : Prop :=
  ∀ (k : List KeyAtom) (p : IndexPart), new[k]? = some p →
    p.ref = none ∨ ∃ k' : List KeyAtom, old[k']? = some p

theorem kept_refl (t : IndexParts) : Kept t t := fun k _ found => Or.inr ⟨k, found⟩

theorem kept_trans {a b c : IndexParts} (first : Kept a b) (second : Kept b c) : Kept a c := by
  intro k p found
  rcases second k p found with none | ⟨k', inB⟩
  · exact Or.inl none
  · exact first k' p inB

theorem kept_erase {a b : IndexParts} (kept : Kept a b) (k : List KeyAtom) :
    Kept a (b.erase k) := by
  intro k' p found
  rw [TreeMap.getElem?_erase] at found
  split at found
  · cases found
  · exact kept k' p found

theorem kept_insert {a b : IndexParts} (kept : Kept a b) (k : List KeyAtom) {p : IndexPart}
    (fresh : p.ref = none ∨ ∃ k' : List KeyAtom, a[k']? = some p) : Kept a (b.insert k p) := by
  intro k' q found
  rw [TreeMap.getElem?_insert] at found
  split at found
  · obtain rfl := Option.some.inj found
    exact fresh
  · exact kept k' q found

theorem getEntryGT?_get {t : IndexParts} {k next : List KeyAtom} {part : IndexPart}
    (found : t.getEntryGT? k = some (next, part)) : t[next]? = some part := by
  rw [getEntryGT?_eq_find] at found
  exact (mem_toList t next part).mp (List.mem_of_find?_eq_some found)

theorem kept_settle {chunks : IndexChunks} {parts : IndexParts} (base : Kept chunks.parts parts)
    (bound : List KeyAtom) (items : List IndexItem) :
    Kept chunks.parts (chunks.settle parts bound items).parts := by
  unfold IndexChunks.settle
  dsimp only
  split
  · split
    · rename_i found
      exact kept_insert (kept_erase base _) [] (base _ _ (getEntryGT?_get found))
    · exact base
  · split
    · exact kept_insert (kept_insert base _ (Or.inl rfl)) _ (Or.inl rfl)
    · split
      · exact kept_insert base _ (Or.inl rfl)
      · split
        · exact kept_insert base _ (Or.inl rfl)
        · split
          · split
            · exact kept_insert (kept_erase base _) _ (Or.inl rfl)
            · exact kept_insert (kept_insert (kept_erase base _) _ (Or.inl rfl)) _ (Or.inl rfl)
          · split
            · exact kept_insert (kept_erase base _) _ (Or.inl rfl)
            · exact kept_insert (kept_insert (kept_erase base _) _ (Or.inl rfl)) _ (Or.inl rfl)
          · exact kept_insert base _ (Or.inl rfl)

theorem kept_apply (c : IndexChunks) (edit : IndexEdit) : Kept c.parts (c.apply edit).parts := by
  unfold IndexChunks.apply
  split
  · cases edit
    · exact kept_insert (kept_refl _) [] (Or.inl rfl)
    · exact kept_insert (kept_refl _) [] (Or.inl rfl)
    · exact kept_refl _
  · split
    · exact kept_refl _
    · exact kept_settle (kept_erase (kept_refl _) _) _ _

theorem kept_foldl {α : Type} (step : IndexChunks → α → IndexChunks)
    (each : ∀ c x, Kept c.parts (step c x).parts) :
    ∀ (xs : List α) (c : IndexChunks), Kept c.parts (xs.foldl step c).parts
  | [], _ => kept_refl _
  | x :: xs, c => kept_trans (each c x) (kept_foldl step each xs (step c x))

theorem kept_applyEntry (kind : IndexKind) (c : IndexChunks) (entry : Entry) :
    Kept c.parts (c.applyEntry kind entry).parts := by
  unfold IndexChunks.applyEntry
  repeat' split
  all_goals first
    | exact kept_apply _ _
    | exact kept_refl _
    | exact kept_foldl _ (fun c _ => kept_apply c _) _ _

theorem kept_applyRow (kind : IndexKind) (c : IndexChunks) (row : Row) :
    Kept c.parts (c.applyRow kind row).parts := by
  unfold IndexChunks.applyRow
  dsimp only
  repeat' split
  all_goals first
    | exact kept_apply _ _
    | exact kept_refl _

theorem kept_applyOrigin (kind : IndexKind) (c : IndexChunks) (origin : Origin) :
    Kept c.parts (c.applyOrigin kind origin).parts := by
  unfold IndexChunks.applyOrigin
  repeat' split
  all_goals first
    | exact kept_apply _ _
    | exact kept_refl _

theorem kept_extend (kind : IndexKind) (c : IndexChunks) (entries : List Entry) (rows : List Row)
    (origins : List Origin) : Kept c.parts (c.extend kind entries rows origins).parts := by
  unfold IndexChunks.extend
  exact kept_trans (kept_trans
    (kept_foldl _ (fun c e => kept_applyEntry kind c e) entries c)
    (kept_foldl _ (fun c r => kept_applyRow kind c r) rows _))
    (kept_foldl _ (fun c o => kept_applyOrigin kind c o) origins _)

theorem kept_sidecar (side : IndexSidecar) (before state : State) (kind : IndexKind) :
    Kept (side.get kind).parts ((side.extend before state).get kind).parts := by
  rw [sidecar_get_extend]
  exact kept_extend kind _ _ _ _

end Kept

section Held

/-- The logical refs an item's chunk value reads through the address map. -/
def itemRefs : IndexItem → List LogicalRef
  | .entry e | .entryHead e => [.entry e]
  | .spec _ _ | .digest _ _ | .subject _ _ => []
  | .row caller id rev => [.row caller id rev]
  | .openMiss caller _ id rev => [.row caller id rev]
  | .idempotency caller _ row => [.origin caller row]

theorem itemValue_congr {a b : AddressMap} (item : IndexItem)
    (agree : ∀ l ∈ itemRefs item, a l = b l) : indexItemValue a item = indexItemValue b item := by
  cases item <;> simp_all [indexItemValue, itemRefs]

/-- `l` is bound in `data` (to whatever reference its address reads). -/
def BoundIn (data : CandidateData) (l : LogicalRef) : Prop :=
  ∃ r, (Fvapi.Store.CandidateData.logical data).get? (Fvapi.Store.logicalAddress l) = some (l, r)

/-- Bindings only grow: every bound name keeps its reference. -/
def LogicalKeeps (before after : CandidateData) : Prop :=
  ∀ l r, (Fvapi.Store.CandidateData.logical before).get? (Fvapi.Store.logicalAddress l) =
      some (l, r) →
    (Fvapi.Store.CandidateData.logical after).get? (Fvapi.Store.logicalAddress l) = some (l, r)

theorem logicalKeeps_of_same {a b : CandidateData} (same : SameLogical a b) : LogicalKeeps a b := by
  intro l r found
  unfold SameLogical at same
  rw [← same]
  exact found

theorem logicalKeeps_trans {a b c : CandidateData} (first : LogicalKeeps a b)
    (second : LogicalKeeps b c) : LogicalKeeps a c :=
  fun l r found => second l r (first l r found)

theorem address_of_found {data : CandidateData} {l : LogicalRef} {r : AnyRecordRef}
    (found : (Fvapi.Store.CandidateData.logical data).get? (Fvapi.Store.logicalAddress l) =
      some (l, r)) : data.address l = r := by
  simp only [CandidateData.address]
  rw [found]
  simp

theorem boundIn_keeps {a b : CandidateData} (keeps : LogicalKeeps a b) {l : LogicalRef}
    (bound : BoundIn a l) : BoundIn b l := by
  obtain ⟨r, found⟩ := bound
  exact ⟨r, keeps l r found⟩

/-- The E-A56 v2 index-chunk payload of `items` under `address`. -/
def chunkValue (founder : String) (kind : IndexKind) (address : AddressMap)
    (items : List IndexItem) : Fvapi.Json.Value :=
  Fvapi.Json.Value.object [("caller_id", .str founder), ("index", .str (indexName kind)),
    ("items", .arr (items.map (indexItemValue address)))]

/-- A part's recorded chunk: the exact typed content reference (`recordRef` under `hash`: kind
index-chunk, digest = the hash of, and length = the size of, the canonical record of the
founder's chunk of this kind with the part's items through `data`'s bindings), valid, its bytes
decoding, those bytes held at its key in `data`, and every item's logical refs bound there.
Forward hashing of the named bytes; no hash-injectivity premise. -/
def Held (founder : String) (hash : Hash) (data : CandidateData) (kind : IndexKind)
    (part : IndexPart) : Prop :=
  ∀ r, part.ref = some r →
    r = FvapiProof.Store.N4Spine.recordRef hash .indexChunk
      (chunkValue founder kind data.address part.items) ∧ r.Valid ∧
    (∃ value, decodeRecord .indexChunk
      (encodeRecord .indexChunk (chunkValue founder kind data.address part.items)) = .ok value) ∧
    (∀ item ∈ part.items, ∀ l ∈ itemRefs item, BoundIn data l) ∧
    data.observe (objectKey (.record r)) =
      .bytes (encodeRecord .indexChunk (chunkValue founder kind data.address part.items))

/-- Every recorded ref of every kind's sidecar is `Held` in `data`. -/
def CleanRefs (founder : String) (hash : Hash) (side : IndexSidecar) (data : CandidateData) :
    Prop :=
  ∀ (kind : IndexKind) (k : List KeyAtom) (p : IndexPart), (side.get kind).parts[k]? = some p →
    Held founder hash data kind p

/-- Every item of every part has its logical refs bound in `data`. -/
def AllBound (side : IndexSidecar) (data : CandidateData) : Prop :=
  ∀ (kind : IndexKind) (k : List KeyAtom) (p : IndexPart), (side.get kind).parts[k]? = some p →
    ∀ item ∈ p.items, ∀ l ∈ itemRefs item, BoundIn data l

/-- Bytes kept + bindings grown carry a recorded chunk. -/
theorem held_keeps {founder : String} {hash : Hash} {data data' : CandidateData}
    {kind : IndexKind} {part : IndexPart} (held : Held founder hash data kind part)
    (keeps : Keeps data data') (logical : LogicalKeeps data data') :
    Held founder hash data' kind part := by
  intro r refIs
  obtain ⟨refEq, valid, decodes, bound, bytes⟩ := held r refIs
  have items : part.items.map (indexItemValue data.address) =
      part.items.map (indexItemValue data'.address) := by
    apply List.map_congr_left
    intro item member
    apply itemValue_congr
    intro l inRefs
    obtain ⟨r', found⟩ := bound item member l inRefs
    rw [address_of_found found, address_of_found (logical l r' found)]
  have same : chunkValue founder kind data.address part.items =
      chunkValue founder kind data'.address part.items := by
    unfold chunkValue
    rw [items]
  rw [same] at refEq decodes bytes
  exact ⟨refEq, valid, decodes,
    fun item member l inRefs => boundIn_keeps logical (bound item member l inRefs),
    keeps _ _ bytes⟩

theorem cleanRefs_keeps {founder : String} {hash : Hash} {side : IndexSidecar}
    {data data' : CandidateData} (clean : CleanRefs founder hash side data)
    (keeps : Keeps data data') (logical : LogicalKeeps data data') :
    CleanRefs founder hash side data' :=
  fun kind k p found => held_keeps (clean kind k p found) keeps logical

theorem allBound_keeps {side : IndexSidecar} {data data' : CandidateData}
    (bound : AllBound side data) (logical : LogicalKeeps data data') : AllBound side data' :=
  fun kind k p found item member l inRefs =>
    boundIn_keeps logical (bound kind k p found item member l inRefs)

end Held

section Crossing

/-- One kind's recorded parts are `Held` in `data`. -/
abbrev KindHeld (founder : String) (hash : Hash) (data : CandidateData) (kind : IndexKind)
    (parts : IndexParts) : Prop :=
  ∀ (k : List KeyAtom) (p : IndexPart), parts[k]? = some p → Held founder hash data kind p

/-- One kind's items have their logical refs bound in `data`. -/
abbrev KindBound (data : CandidateData) (parts : IndexParts) : Prop :=
  ∀ (k : List KeyAtom) (p : IndexPart), parts[k]? = some p → ∀ item ∈ p.items,
    ∀ l ∈ itemRefs item, BoundIn data l

/-- A crossing keeps every recorded part `Held` and records `Held` refs on its dirty parts (the
chunk bytes it puts, through the bindings it reads them with). -/
theorem checkpointChunks_clean {founder : String} {hash : Hash} {state : State}
    {authority : Head} {initial : CandidateData} {kind : IndexKind} {chunks : IndexChunks}
    {sealed : CandidateData} {reference : AnyRecordRef} {out : IndexChunks}
    (ran : Fvapi.Store.checkpointChunks founder hash state authority initial kind chunks =
      .ok (sealed, reference, out))
    (held : KindHeld founder hash initial kind chunks.parts)
    (bound : KindBound initial chunks.parts) : KindHeld founder hash sealed kind out.parts := by
  unfold Fvapi.Store.checkpointChunks at ran
  dsimp only at ran
  obtain ⟨⟨d, ps, b, n⟩, loopRan, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  have loop := forIn_mem_preserves
    (fun (s : CandidateData × IndexParts × Array Block × Nat) =>
      Grown initial s.1 ∧ KindHeld founder hash s.1 kind s.2.1)
    chunks.parts.toList _ ?keep chunks.parts.toList (fun _ member => member) _ _
    ⟨grownRel.refl _, held⟩ loopRan
  case keep =>
    rintro ⟨at_, part⟩ member ⟨d₀, p₀, b₀, n₀⟩ step ⟨grown₀, held₀⟩ ran₀
    dsimp only at ran₀
    split at ran₀
    · simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      exact ⟨_, rfl, grown₀, held₀⟩
    · obtain ⟨⟨w, r⟩, put, ran₀⟩ := FvapiProof.Store.TierB.bind_eq_ok ran₀
      simp only [pure, Except.pure, Except.ok.injEq] at ran₀
      subst ran₀
      have grownW := grownRel.put put
      obtain ⟨refIs, valid, decodes, bytes⟩ := FvapiProof.Store.N4Spine.putRecord_held put
      refine ⟨_, rfl, grownRel.trans grown₀ grownW, ?_⟩
      intro k p found
      rw [TreeMap.getElem?_insert] at found
      split at found
      · obtain rfl := Option.some.inj found
        intro r' refIs'
        have same : r = r' := by simpa using refIs'
        subst same
        rw [← sameLogical_address grownW.2]
        refine ⟨refIs, valid, decodes, ?_, bytes⟩
        intro item itemIn l inRefs
        have inChunks : chunks.parts[at_]? = some part := (mem_toList _ _ _).mp member
        exact boundIn_keeps (logicalKeeps_of_same (grownRel.trans grown₀ grownW).2)
          (bound at_ part inChunks item itemIn l inRefs)
      · exact held_keeps (held₀ k p found) grownW.1 (logicalKeeps_of_same grownW.2)
  obtain ⟨-, heldLoop⟩ := loop
  split at ran
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · simp only [pure_bind] at ran
    split at ran
    · obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -, rfl⟩ := ran
      have grownS := grownRel.put put
      exact fun k p found => held_keeps (heldLoop k p found) grownS.1
        (logicalKeeps_of_same grownS.2)
    · obtain ⟨d', prepared, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -, rfl⟩ := ran
      have grownS := grownRel.trans (prepareDirectory_rel grownRel prepared) (grownRel.put put)
      exact fun k p found => held_keeps (heldLoop k p found) grownS.1
        (logicalKeeps_of_same grownS.2)

theorem refreshKindChunks_clean {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {freshCount freshBytes : Nat}
    {out : CandidateData × IndexView × IndexChunks}
    (ran : Fvapi.Store.refreshKindChunks founder hash limits state authority data kind view chunks
      freshCount freshBytes = .ok out)
    (held : KindHeld founder hash data kind chunks.parts) (bound : KindBound data chunks.parts) :
    KindHeld founder hash out.1 kind out.2.2.parts := by
  unfold Fvapi.Store.refreshKindChunks at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · obtain ⟨built, builtRan, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok ran
      obtain ⟨sealed, reference, chunks'⟩ := built
      exact checkpointChunks_clean builtRan held bound
    · simp only [Except.ok.injEq] at ran
      subst ran
      exact held

/-- Parts equal up to refs carry item bindings. -/
theorem kindBound_same {data : CandidateData} {a b : IndexParts} (bound : KindBound data a)
    (same : SameItems a b) : KindBound data b := by
  intro k p found item member l inRefs
  obtain ⟨q, inA, itemsIs⟩ := same_member (Eq.symm same) ((mem_toList b k p).mpr found)
  exact bound k q ((mem_toList a k q).mp inA) item (itemsIs ▸ member) l inRefs

/-- The eight-kind refresh keeps every kind's recorded parts `Held` (crossings record theirs). -/
theorem refreshViewsChunks_clean {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {initial : CandidateData} {old : IndexViews}
    {side : IndexSidecar} {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    {out : CandidateData × IndexViews × IndexSidecar}
    (ran : Fvapi.Store.refreshViewsChunks founder hash limits state authority initial old side enc
      fresh = .ok out)
    (clean : CleanRefs founder hash side initial) (bound : AllBound side initial) :
    CleanRefs founder hash out.2.2 out.1 := by
  rw [refreshViewsChunks_fold] at ran
  have inv : ∀ (ks : List IndexKind) (acc res : CandidateData × IndexViews × IndexSidecar),
      Grown initial acc.1 → CleanRefs founder hash acc.2.2 acc.1 → AllBound acc.2.2 initial →
      ks.foldlM (init := acc) (fun acc kind =>
        (Fvapi.Store.refreshKindChunks founder hash limits state authority acc.1 kind
          (old.get kind) (acc.2.2.get kind) fresh.length (tailBytes enc fresh)).map fun next =>
            (next.1, acc.2.1.set kind next.2.1, acc.2.2.set kind next.2.2)) = .ok res →
      CleanRefs founder hash res.2.2 res.1 := by
    intro ks
    induction ks with
    | nil =>
      intro acc res _ cleanAcc _ ran
      simp only [List.foldlM_nil] at ran
      cases ran
      exact cleanAcc
    | cons kind rest ih =>
      intro acc res grownAcc cleanAcc boundAcc ran
      rw [List.foldlM_cons] at ran
      obtain ⟨next, stepped, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      obtain ⟨r, rAt, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok stepped
      have grownR : Grown acc.1 r.1 := refreshKindChunks_rel grownRel rAt
      have boundHere : KindBound acc.1 (acc.2.2.get kind).parts := fun k p found item member l
          inRefs => boundIn_keeps (logicalKeeps_of_same grownAcc.2)
            (boundAcc kind k p found item member l inRefs)
      have heldKind := refreshKindChunks_clean rAt (cleanAcc kind) boundHere
      obtain ⟨sameKind, -⟩ := refreshKindChunks_items rAt
      refine ih _ res (grownRel.trans grownAcc grownR) ?_ ?_ ran
      · intro other k p found
        by_cases equal : other = kind
        · subst equal
          rw [get_set_self] at found
          exact heldKind k p found
        · rw [get_set_ne _ _ equal] at found
          exact held_keeps (cleanAcc other k p found) grownR.1 (logicalKeeps_of_same grownR.2)
      · intro other k p found
        by_cases equal : other = kind
        · subst equal
          rw [get_set_self] at found
          exact kindBound_same (boundAcc other) sameKind k p found
        · rw [get_set_ne _ _ equal] at found
          exact boundAcc other k p found
  exact inv indexKinds _ out (grownRel.refl _) clean bound ran

end Crossing

section Seal

/-- Every item of the state's indexes has its logical refs bound in `data` (the batch binds every
object it creates; G4 discharges it at the driver). -/
def IndexBound (state : State) (data : CandidateData) : Prop :=
  ∀ kind, ∀ item ∈ index state kind, ∀ l ∈ itemRefs item, BoundIn data l

/-- SW-K2 clean refs, seal step: the shipped seal of a valid state extending its base keeps every
recorded chunk ref `Held` in the root's data (reused refs: kept bytes + grown bindings; dirty
refs: the crossing's own chunk records), given the base's exact, clean sidecars, a candidate
keeping the base's bytes and bindings, and the sealed state's index items bound in the
candidate. -/
theorem sealBatchChunks_clean {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root)
    (exact : ChunksExact before.chunks before.state) (grown : Grows before.state state)
    (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (clean : CleanRefs founder hash before.chunks before.data)
    (keeps : Keeps before.data candidate)
    (logical : LogicalKeeps before.data candidate) (bound : IndexBound state candidate) :
    CleanRefs founder hash root.chunks root.data := by
  obtain ⟨d4, authority, views, side, d5, first, refreshed, chunksIs, last, -⟩ :=
    sealBatchChunks_steps sealed
  have grown4 : Grown candidate d4 := first grownRel
  have keeps4 : Keeps before.data d4 := keeps_trans keeps grown4.1
  have logical4 : LogicalKeeps before.data d4 :=
    logicalKeeps_trans logical (logicalKeeps_of_same grown4.2)
  have extExact := sidecar_extend grown valid (fun kind => exact kind)
  have clean4 : CleanRefs founder hash (before.chunks.extend before.state state) d4 := by
    intro kind k p found
    rcases kept_sidecar before.chunks before.state state kind k p found with none | ⟨k', old⟩
    · intro r refIs
      rw [none] at refIs
      cases refIs
    · exact held_keeps (clean kind k' p old) keeps4 logical4
  have bound4 : AllBound (before.chunks.extend before.state state) d4 := by
    intro kind k p found item member l inRefs
    have inFlat : item ∈ ((before.chunks.extend before.state state).get kind).flatten := by
      unfold IndexChunks.flatten
      exact List.mem_flatMap.mpr ⟨(k, p), (mem_toList _ k p).mpr found, member⟩
    rw [(extExact kind).2] at inFlat
    exact boundIn_keeps (logicalKeeps_of_same grown4.2) (bound kind item inFlat l inRefs)
  have clean5 := refreshViewsChunks_clean refreshed clean4 bound4
  have grown6 : Grown d5 root.data := last grownRel
  rw [chunksIs]
  exact cleanRefs_keeps clean5 grown6.1 (logicalKeeps_of_same grown6.2)

/-- Genesis: no part records a chunk. -/
theorem sealGenesisLive_clean {founder : String} {hash : Hash} {store : String} {now : Nat}
    {root : SealedRoot} (sealed : sealGenesisLive founder hash store now = .ok root)
    (h : Hash) : CleanRefs founder h root.chunks root.data := by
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
  intro kind k p found
  rw [empty] at found
  cases kind <;> simp [IndexSidecar.get] at found

end Seal

section Checkpoint

/-- The blocks a crossing pushes for parts `xs` recorded at refs `rs`, from item count `n`. -/
def blocksFrom (kind : IndexKind) : Nat → List (List KeyAtom × IndexPart) → List AnyRecordRef →
    List Block
  | n, (_, p) :: xs, r :: rs =>
    ⟨.checkpoint kind, ⟨n + 1, n + p.items.length, p.items.length⟩, r⟩ ::
      blocksFrom kind (n + p.items.length) xs rs
  | _, _, _ => []

/-- A sidecar's blocks, in order: cumulative ranges + each part's recorded ref. -/
def blocksOf (kind : IndexKind) : Nat → Entries IndexPart → List Block
  | n, (_, p) :: xs =>
    ⟨.checkpoint kind, ⟨n + 1, n + p.items.length, p.items.length⟩,
      p.ref.getD ⟨.indexChunk, ⟨""⟩, 0⟩⟩ :: blocksOf kind (n + p.items.length) xs
  | _, [] => []

/-- The index-checkpoint payload a crossing writes. -/
def checkpointValue (founder : String) (kind : IndexKind) (state : State) (authority : Head)
    (head : Head) : Fvapi.Json.Value :=
  Fvapi.Json.Value.object [("caller_id", .str founder), ("index", .str (indexName kind)),
    ("source", Fvapi.Json.Value.object [("operation", .int state.counters.operation),
      ("authority", headValue authority)]),
    ("chunks", headValue head)]

theorem with_ref_self {p : IndexPart} {r : AnyRecordRef} (refIs : p.ref = some r) :
    { p with ref := some r } = p := by
  cases p
  simp only at refIs
  rw [refIs]

/-- The crossing loop over parts with distinct keys, each still unchanged in the map: one block
per part at its cumulative range + recorded ref (its own, else the one put), the part recorded at
its key, every other key untouched. -/
theorem crossing_loop {kind : IndexKind}
    {f : (List KeyAtom × IndexPart) → CandidateData × IndexParts × Array Block × Nat →
      Except ReadError (ForInStep (CandidateData × IndexParts × Array Block × Nat))}
    (step : ∀ x s out, f x s = .ok out → ∃ r d', (x.2.ref = none ∨ x.2.ref = some r) ∧
      out = .yield (d', (if x.2.ref.isNone then s.2.1.insert x.1 { x.2 with ref := some r }
          else s.2.1),
        s.2.2.1.push ⟨.checkpoint kind, ⟨s.2.2.2 + 1, s.2.2.2 + x.2.items.length,
          x.2.items.length⟩, r⟩, s.2.2.2 + x.2.items.length)) :
    ∀ (xs : List (List KeyAtom × IndexPart))
      (s res : CandidateData × IndexParts × Array Block × Nat),
      (xs.map Prod.fst).Nodup → (∀ x ∈ xs, s.2.1[x.1]? = some x.2) →
      forIn xs s f = .ok res →
      ∃ rs : List AnyRecordRef, rs.length = xs.length ∧
        (∀ x r, (x, r) ∈ xs.zip rs → x.2.ref = none ∨ x.2.ref = some r) ∧
        res.2.2.1.toList = s.2.2.1.toList ++ blocksFrom kind s.2.2.2 xs rs ∧
        (∀ x r, (x, r) ∈ xs.zip rs → res.2.1[x.1]? = some { x.2 with ref := some r }) ∧
        (∀ k, (∀ x ∈ xs, x.1 ≠ k) → res.2.1[k]? = s.2.1[k]?)
  | [], s, res, _, _, ran => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨[], rfl, by simp, by simp [blocksFrom], by simp, fun _ _ => rfl⟩
  | x :: xs, s, res, nodup, present, ran => by
    rw [List.forIn_cons] at ran
    obtain ⟨stepped, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨r, d', refCase, rfl⟩ := step x s stepped first
    obtain ⟨d, ps, bs, n⟩ := s
    dsimp only at ran present
    have fresh : ∀ y ∈ xs, y.1 ≠ x.1 := by
      intro y member same
      have := (List.nodup_cons.mp nodup).1
      exact this (same ▸ List.mem_map.mpr ⟨y, member, rfl⟩)
    have psX : ps[x.1]? = some x.2 := present x List.mem_cons_self
    obtain ⟨ps1, ps1Is⟩ : ∃ ps1 : IndexParts,
        ps1 = (if x.2.ref.isNone then ps.insert x.1 { x.2 with ref := some r } else ps) :=
      ⟨_, rfl⟩
    rw [← ps1Is] at ran
    have atX : ps1[x.1]? = some { x.2 with ref := some r } := by
      rcases refCase with none | some
      · simp only [ps1Is, none, Option.isNone_none, ↓reduceIte]
        rw [TreeMap.getElem?_insert_self]
      · simp only [ps1Is, some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        rw [with_ref_self some]
        exact psX
    have away : ∀ k, k ≠ x.1 → ps1[k]? = ps[k]? := by
      intro k ne
      by_cases isNone : x.2.ref.isNone
      · simp only [ps1Is, isNone, ↓reduceIte]
        rw [TreeMap.getElem?_insert]
        have : ¬ keyCompare x.1 k = .eq := fun eq =>
          ne (LawfulEqCmp.eq_of_compare (cmp := keyCompare) eq).symm
        simp [this]
      · simp only [ps1Is, isNone, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨rs, lengths, refs, blocks, recorded, untouched⟩ :=
      crossing_loop step xs (d', ps1, bs.push _, n + x.2.items.length) res
        (List.nodup_cons.mp nodup).2
        (fun y member => by
          dsimp only
          rw [away y.1 (fresh y member)]
          exact present y (List.mem_cons_of_mem _ member)) ran
    refine ⟨r :: rs, by simp [lengths], ?_, ?_, ?_, ?_⟩
    · intro y r' member
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl⟩ | tail
      · exact refCase
      · exact refs y r' tail
    · rw [blocks]
      simp [blocksFrom]
    · intro y r' member
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl⟩ | tail
      · rw [untouched y.1 (fun z member => fresh z member)]
        exact atX
      · exact recorded y r' tail
    · intro k outside
      rw [untouched k (fun z member => outside z (List.mem_cons_of_mem _ member))]
      exact away k (fun same => outside x List.mem_cons_self same.symm)

theorem blocksOf_recorded (kind : IndexKind) :
    ∀ (n : Nat) (xs : List (List KeyAtom × IndexPart)) (rs : List AnyRecordRef),
      rs.length = xs.length →
      blocksOf kind n ((xs.zip rs).map fun e => (e.1.1, { e.1.2 with ref := some e.2 })) =
        blocksFrom kind n xs rs
  | _, [], [], _ => rfl
  | n, (k, p) :: xs, r :: rs, lengths => by
    simp only [List.zip_cons_cons, List.map_cons, blocksOf, blocksFrom, Option.getD_some]
    rw [blocksOf_recorded kind (n + p.items.length) xs rs (by simpa using lengths)]
  | _, [], _ :: _, lengths => by simp at lengths
  | _, _ :: _, [], lengths => by simp at lengths

theorem zip_member {xs : List (List KeyAtom × IndexPart)} {rs : List AnyRecordRef}
    (lengths : rs.length = xs.length) {x : List KeyAtom × IndexPart} (member : x ∈ xs) :
    ∃ r, (x, r) ∈ xs.zip rs := by
  obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem member
  refine ⟨rs[i]'(lengths ▸ bound), ?_⟩
  have inZip : i < (xs.zip rs).length := by simp [lengths, bound]
  have entry := List.getElem_mem inZip
  rw [List.getElem_zip] at entry
  exact entry

/-- The recorded map, in order: every part of `t` at its key with its recorded ref. -/
theorem recorded_toList {t ps : IndexParts} {rs : List AnyRecordRef}
    (lengths : rs.length = t.toList.length)
    (recorded : ∀ x r, (x, r) ∈ t.toList.zip rs → ps[x.1]? = some { x.2 with ref := some r })
    (untouched : ∀ k, (∀ x ∈ t.toList, x.1 ≠ k) → ps[k]? = t[k]?) :
    ps.toList = (t.toList.zip rs).map fun e => (e.1.1, { e.1.2 with ref := some e.2 }) := by
  have keys : ((t.toList.zip rs).map fun e => (e.1.1, { e.1.2 with ref := some e.2 })).map
      Prod.fst = t.toList.map Prod.fst := by
    rw [List.map_map]
    have first : (Prod.fst ∘ fun e : (List KeyAtom × IndexPart) × AnyRecordRef =>
        (e.1.1, { e.1.2 with ref := some e.2 })) = Prod.fst ∘ Prod.fst := rfl
    rw [first, ← List.map_map, List.map_fst_zip (by omega)]
  have sortedR : ((t.toList.zip rs).map fun e => (e.1.1, { e.1.2 with ref := some e.2 })).Pairwise
      (fun a b => keyCompare a.1 b.1 = .lt) := by
    have base := toList_sorted t
    rw [← List.pairwise_map (f := Prod.fst) (R := fun a b => keyCompare a b = .lt)] at base ⊢
    rw [keys]
    exact base
  apply entries_unique (toList_sorted ps) sortedR
  rintro ⟨k, v⟩
  rw [mem_toList]
  constructor
  · intro found
    by_cases present : ∃ x ∈ t.toList, x.1 = k
    · obtain ⟨x, member, rfl⟩ := present
      obtain ⟨r, inZip⟩ := zip_member lengths member
      rw [recorded x r inZip] at found
      obtain rfl := Option.some.inj found
      exact List.mem_map.mpr ⟨(x, r), inZip, rfl⟩
    · have outside : ∀ x ∈ t.toList, x.1 ≠ k := fun x member same => present ⟨x, member, same⟩
      rw [untouched k outside] at found
      exact absurd rfl (outside (k, v) ((mem_toList t k v).mpr found))
  · intro member
    obtain ⟨⟨x, r⟩, inZip, same⟩ := List.mem_map.mp member
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact recorded x r inZip

/-- A crossing records every part (each `ref` set) and lists them, in order, as its blocks; it
builds the directory over those blocks, prepares every node of it, and writes the checkpoint record
over that head (source = the operation + authority head). -/
theorem checkpointChunks_spec {founder : String} {hash : Hash} {state : State}
    {authority : Head} {initial : CandidateData} {kind : IndexKind} {chunks : IndexChunks}
    {sealed : CandidateData} {reference : AnyRecordRef} {out : IndexChunks}
    (ran : Fvapi.Store.checkpointChunks founder hash state authority initial kind chunks =
      .ok (sealed, reference, out)) :
    (∀ e ∈ out.parts.toList, e.2.ref.isSome) ∧ ∃ head,
      buildDirectory founder hash (.checkpoint kind) (blocksOf kind 0 out.parts.toList) = .ok head ∧
      (∀ d, head.root = some d → FvapiProof.Store.N4Spine.NodeStored founder hash sealed d) ∧
      reference = FvapiProof.Store.N4Spine.recordRef hash .indexCheckpoint
        (checkpointValue founder kind state authority head) ∧
      sealed.observe (objectKey (.record reference)) =
        .bytes (encodeRecord .indexCheckpoint
          (checkpointValue founder kind state authority head)) := by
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
  have allSome : ∀ e ∈ ps.toList, e.2.ref.isSome := by
    intro e member
    rw [psList] at member
    obtain ⟨⟨x, r⟩, -, rfl⟩ := List.mem_map.mp member
    rfl
  split at ran
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · rename_i head built
    simp only [pure_bind] at ran
    rw [blocksIs] at built
    split at ran
    · rename_i rootNone
      obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      obtain ⟨refIs, -, -, bytes⟩ := FvapiProof.Store.N4Spine.putRecord_held put
      refine ⟨allSome, head, built, fun dir rootSome => ?_, refIs, bytes⟩
      rw [rootNone] at rootSome
      cases rootSome
    · rename_i dir rootSome
      obtain ⟨d', prepared, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      obtain ⟨⟨s', r'⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      obtain ⟨refIs, -, -, bytes⟩ := FvapiProof.Store.N4Spine.putRecord_held put
      refine ⟨allSome, head, built, fun dir' rootSome' => ?_, refIs, bytes⟩
      rw [rootSome] at rootSome'
      obtain rfl := Option.some.inj rootSome'
      exact FvapiProof.Store.N4Spine.nodeStored_keeps (putRecord_keeps put)
        (FvapiProof.Store.N4Spine.writeDirectory_stored 8 _ _ _ prepared)

end Checkpoint

section SealCheckpoint

/-- A crossing kind's refresh is its `checkpointChunks` with the fresh view. -/
theorem refreshKindChunks_crossed {founder : String} {hash : Hash} {limits : Limits}
    {state : State} {authority : Head} {data : CandidateData} {kind : IndexKind}
    {view : IndexView} {chunks : IndexChunks} {freshCount freshBytes : Nat}
    {out : CandidateData × IndexView × IndexChunks}
    (crossed : Crosses limits view freshCount freshBytes)
    (ran : Fvapi.Store.refreshKindChunks founder hash limits state authority data kind view chunks
      freshCount freshBytes = .ok out) :
    ∃ reference, out.2.1 = ⟨some reference, state.counters.operation, 0, 0⟩ ∧
      Fvapi.Store.checkpointChunks founder hash state authority data kind chunks =
        .ok (out.1, reference, out.2.2) := by
  unfold Fvapi.Store.refreshKindChunks at ran
  split at ran
  · cases ran
  · dsimp only at ran
    have crosses : limits.tailOperations < (runningTail view freshCount freshBytes).1 ∨
        limits.tailBytes < (runningTail view freshCount freshBytes).2 := crossed
    simp only [crosses, ↓reduceIte] at ran
    obtain ⟨⟨sealed, reference, chunks'⟩, builtRan, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok ran
    exact ⟨reference, rfl, builtRan⟩

section Fold

variable {founder : String} {hash : Hash} {limits : Limits} {state : State} {authority : Head}
  {old : IndexViews} {freshCount freshBytes : Nat}

/-- The refresh fold's step (`refreshViewsChunks_fold`). -/
abbrev refreshStep (founder : String) (hash : Hash) (limits : Limits) (state : State)
    (authority : Head) (old : IndexViews) (freshCount freshBytes : Nat)
    (acc : CandidateData × IndexViews × IndexSidecar) (kind : IndexKind) :
    Except ReadError (CandidateData × IndexViews × IndexSidecar) :=
  (Fvapi.Store.refreshKindChunks founder hash limits state authority acc.1 kind (old.get kind)
    (acc.2.2.get kind) freshCount freshBytes).map fun next =>
      (next.1, acc.2.1.set kind next.2.1, acc.2.2.set kind next.2.2)

/-- Steps on other kinds keep a kind's view + sidecar; the data only grows. -/
theorem fold_slot {k : IndexKind} :
    ∀ (ks : List IndexKind) (acc res : CandidateData × IndexViews × IndexSidecar), k ∉ ks →
      ks.foldlM (refreshStep founder hash limits state authority old freshCount freshBytes)
        acc = .ok res →
      res.2.1.get k = acc.2.1.get k ∧ res.2.2.get k = acc.2.2.get k ∧ Grown acc.1 res.1
  | [], acc, res, _, ran => by
    simp only [List.foldlM_nil] at ran
    cases ran
    exact ⟨rfl, rfl, grownRel.refl _⟩
  | kind :: rest, acc, res, outside, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨next, stepped, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨r, rAt, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok stepped
    have ne : k ≠ kind := fun same => outside (same ▸ List.mem_cons_self)
    obtain ⟨views, sides, grown⟩ := fold_slot rest _ res
      (fun member => outside (List.mem_cons_of_mem _ member)) ran
    refine ⟨?_, ?_, grownRel.trans (refreshKindChunks_rel grownRel rAt) grown⟩
    · rw [views]
      exact FvapiProof.Store.TierB.IndexViews.get_set_ne _ _ ne
    · rw [sides]
      exact get_set_ne _ _ ne

/-- A kind's final view + sidecar = its own step's, run on the sidecar it started with. -/
theorem fold_at {k : IndexKind} :
    ∀ (ks : List IndexKind) (acc res : CandidateData × IndexViews × IndexSidecar), ks.Nodup →
      k ∈ ks →
      ks.foldlM (refreshStep founder hash limits state authority old freshCount freshBytes)
        acc = .ok res →
      ∃ (mid : CandidateData) (out : CandidateData × IndexView × IndexChunks),
        Grown acc.1 mid ∧
        Fvapi.Store.refreshKindChunks founder hash limits state authority mid k (old.get k)
          (acc.2.2.get k) freshCount freshBytes = .ok out ∧
        Grown out.1 res.1 ∧ res.2.1.get k = out.2.1 ∧ res.2.2.get k = out.2.2
  | [], _, _, _, member, _ => absurd member List.not_mem_nil
  | kind :: rest, acc, res, nodup, member, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨next, stepped, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨r, rAt, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok stepped
    by_cases same : k = kind
    · subst same
      obtain ⟨views, sides, grown⟩ := fold_slot rest _ res (List.nodup_cons.mp nodup).1 ran
      refine ⟨acc.1, r, grownRel.refl _, rAt, grown, ?_, ?_⟩
      · rw [views]
        exact FvapiProof.Store.TierB.IndexViews.get_set_self _ _ _
      · rw [sides]
        exact get_set_self _ _ _
    · have inRest : k ∈ rest := by
        rcases List.mem_cons.mp member with eq | tail
        · exact absurd eq same
        · exact tail
      obtain ⟨mid, out, grownMid, outAt, grownOut, views, sides⟩ :=
        fold_at rest _ res (List.nodup_cons.mp nodup).2 inRest ran
      have kept : (acc.2.2.set kind r.2.2).get k = acc.2.2.get k := get_set_ne _ _ same
      refine ⟨mid, out, grownRel.trans (refreshKindChunks_rel grownRel rAt) grownMid, ?_,
        grownOut, views, sides⟩
      dsimp only at outAt
      rw [kept] at outAt
      exact outAt

end Fold

theorem indexKinds_nodup : indexKinds.Nodup := by decide

/-- SW-K2 crossing, seal level: a kind whose running tail passes a limit gets a new view over a
checkpoint record the root holds: its blocks = the kind's sidecar parts in order (every part
recorded), its directory built over them with every node stored, its source = the sealed
operation + the root's authority head. -/
theorem sealBatchChunks_crossing {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root)
    (kind : IndexKind)
    (crossed : Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    ∃ c head, root.layout.views.get kind = ⟨some c, state.counters.operation, 0, 0⟩ ∧
      (∀ e ∈ (root.chunks.get kind).parts.toList, e.2.ref.isSome) ∧
      buildDirectory founder hash (.checkpoint kind)
        (blocksOf kind 0 (root.chunks.get kind).parts.toList) = .ok head ∧
      (∀ d, head.root = some d → FvapiProof.Store.N4Spine.NodeStored founder hash root.data d) ∧
      c = FvapiProof.Store.N4Spine.recordRef hash .indexCheckpoint
        (checkpointValue founder kind state root.layout.authority head) ∧
      root.data.observe (objectKey (.record c)) = .bytes (encodeRecord .indexCheckpoint
        (checkpointValue founder kind state root.layout.authority head)) := by
  obtain ⟨d4, authority, views, side, d5, -, refreshed, chunksIs, last, viewsIs, authorityIs,
    -⟩ := sealBatchChunks_steps sealed
  rw [refreshViewsChunks_fold] at refreshed
  obtain ⟨mid, out, -, outAt, grownOut, viewAt, sideAt⟩ :=
    fold_at (k := kind) indexKinds _ _ indexKinds_nodup
      (FvapiProof.Store.TierB.mem_indexKinds kind) refreshed
  obtain ⟨c, viewIs, built⟩ := refreshKindChunks_crossed crossed outAt
  obtain ⟨allSome, head, directory, stored, refIs, bytes⟩ := checkpointChunks_spec built
  have grownRoot : Grown out.1 root.data := grownRel.trans grownOut (last grownRel)
  refine ⟨c, head, ?_, ?_, ?_, fun d rootIs => ?_, ?_, ?_⟩
  · rw [viewsIs]
    exact viewAt.trans viewIs
  · rw [chunksIs]
    dsimp only at sideAt
    rw [sideAt]
    exact allSome
  · rw [chunksIs]
    dsimp only at sideAt
    rw [sideAt]
    exact directory
  · exact FvapiProof.Store.N4Spine.nodeStored_keeps grownRoot.1 (stored d rootIs)
  · rw [authorityIs]
    exact refIs
  · rw [authorityIs]
    exact grownRoot.1 _ _ bytes

/-- SW-K2 checkpoint content at a crossing: the kind's new view names a checkpoint record the root
holds, over a directory (every node stored) of blocks = the sidecar parts in order; each part's
ref holds, in the root's data, the canonical index-chunk record of the founder + kind with its
items through the root's own bindings (no hash-injectivity premise); the parts are well shaped
(1–1,024 items, at most one under 512) and their items concatenate to the sealed state's frozen
`index`. Premises = `sealBatchChunks_clean`'s. -/
theorem sealBatchChunks_checkpoint {founder : String} {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root)
    (exact : ChunksExact before.chunks before.state) (grown : Grows before.state state)
    (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (clean : CleanRefs founder hash before.chunks before.data)
    (keeps : Keeps before.data candidate)
    (logical : LogicalKeeps before.data candidate) (bound : IndexBound state candidate)
    (kind : IndexKind)
    (crossed : Crosses limits (before.layout.views.get kind)
      (state.authority.drop before.state.authority.length).length
      (tailBytes (eventValue candidate.address)
        (state.authority.drop before.state.authority.length))) :
    ∃ c head, root.layout.views.get kind = ⟨some c, state.counters.operation, 0, 0⟩ ∧
      buildDirectory founder hash (.checkpoint kind)
        (blocksOf kind 0 (root.chunks.get kind).parts.toList) = .ok head ∧
      (∀ d, head.root = some d → FvapiProof.Store.N4Spine.NodeStored founder hash root.data d) ∧
      c = FvapiProof.Store.N4Spine.recordRef hash .indexCheckpoint
        (checkpointValue founder kind state root.layout.authority head) ∧
      root.data.observe (objectKey (.record c)) = .bytes (encodeRecord .indexCheckpoint
        (checkpointValue founder kind state root.layout.authority head)) ∧
      (∀ e ∈ (root.chunks.get kind).parts.toList, ∃ r, e.2.ref = some r ∧
        r = FvapiProof.Store.N4Spine.recordRef hash .indexChunk
          (chunkValue founder kind root.data.address e.2.items) ∧ r.Valid ∧
        root.data.observe (objectKey (.record r)) =
          .bytes (encodeRecord .indexChunk (chunkValue founder kind root.data.address e.2.items))) ∧
      Shape (root.chunks.get kind) ∧ (root.chunks.get kind).flatten = index state kind := by
  obtain ⟨c, head, viewIs, allSome, directory, stored, checkpointRef, bytes⟩ :=
    sealBatchChunks_crossing sealed kind crossed
  have cleanRoot := sealBatchChunks_clean sealed exact grown valid clean keeps logical bound
  have exactRoot := sealBatchChunks_exact sealed exact grown valid
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, stateIs⟩ := sealBatchChunks_steps sealed
  refine ⟨c, head, viewIs, directory, stored, checkpointRef, bytes, fun e member => ?_,
    (exactRoot kind).1, ?_⟩
  · obtain ⟨r, refIs⟩ := Option.isSome_iff_exists.mp (allSome e member)
    obtain ⟨refEq, refValid, -, -, held⟩ :=
      cleanRoot kind e.1 e.2 ((mem_toList _ e.1 e.2).mp member) r refIs
    exact ⟨r, refIs, refEq, refValid, held⟩
  · rw [(exactRoot kind).2, stateIs]

/-- SW-K2 driver seal (`DevRuntime` seals with `sealBatchChunks`): when no kind's running tail
passes a limit it is the SW-N4 spine seal (same first error, else the same root) with the batch's
extended sidecars; a successful seal from an exact, clean base keeps the sidecars exact and clean
(`sealBatchChunks_exact`, `sealBatchChunks_clean`) and gives every crossing kind a view over the
v2 checkpoint of its parts (`sealBatchChunks_checkpoint`). Premises of the second half =
`sealBatchChunks_clean`'s (G4 obligations at the driver). -/
theorem sealBatchChunks_refines {founder : String} {limits : Limits} {before : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat} :
    ((∀ kind, ¬ Crosses limits (before.layout.views.get kind)
        (state.authority.drop before.state.authority.length).length
        (tailBytes (eventValue candidate.address)
          (state.authority.drop before.state.authority.length))) →
      sealBatchChunks founder hash limits before state candidate now =
        (sealBatchSpine founder hash limits before state candidate now).map
          fun root => { root with chunks := before.chunks.extend before.state state }) ∧
    ∀ root, sealBatchChunks founder hash limits before state candidate now = .ok root →
      ChunksExact before.chunks before.state → Grows before.state state →
      (FvapiSpec.StoreModel.toState state).Valid →
      CleanRefs founder hash before.chunks before.data → Keeps before.data candidate →
      LogicalKeeps before.data candidate → IndexBound state candidate →
      ChunksExact root.chunks root.state ∧ CleanRefs founder hash root.chunks root.data ∧
      ∀ kind, Crosses limits (before.layout.views.get kind)
          (state.authority.drop before.state.authority.length).length
          (tailBytes (eventValue candidate.address)
            (state.authority.drop before.state.authority.length)) →
        ∃ c head, root.layout.views.get kind = ⟨some c, state.counters.operation, 0, 0⟩ ∧
          buildDirectory founder hash (.checkpoint kind)
            (blocksOf kind 0 (root.chunks.get kind).parts.toList) = .ok head ∧
          c = FvapiProof.Store.N4Spine.recordRef hash .indexCheckpoint
            (checkpointValue founder kind state root.layout.authority head) := by
  refine ⟨sealBatchChunks_quiet, fun root sealed exact grown valid clean keeps logical bound =>
    ⟨sealBatchChunks_exact sealed exact grown valid,
      sealBatchChunks_clean sealed exact grown valid clean keeps logical bound,
      fun kind crossed => ?_⟩⟩
  obtain ⟨c, head, viewIs, directory, -, refIs, -⟩ :=
    sealBatchChunks_checkpoint sealed exact grown valid clean keeps logical bound kind crossed
  exact ⟨c, head, viewIs, directory, refIs⟩

end SealCheckpoint

#print axioms sealBatchChunks_clean
#print axioms sealGenesisLive_clean
#print axioms sealBatchChunks_rel
#print axioms checkpointChunks_clean
#print axioms checkpointChunks_spec
#print axioms sealBatchChunks_crossing
#print axioms sealBatchChunks_checkpoint
#print axioms sealBatchChunks_refines

end FvapiProof.Store.K2Clean
