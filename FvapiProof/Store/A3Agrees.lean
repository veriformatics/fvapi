import FvapiProof.Store.A0Seam
import FvapiProof.Store.K2Seal
import FvapiProof.Store.A3Positions
import FvapiProof.Store.A2Points
import FvapiProof.Store.A4Overflow
import FvapiProof.Store.A7Facts
import FvapiProof.Store.A5Basis
import FvapiProof.Store.A8Descriptors
import FvapiProof.Store.Model.GuardBridge
import Fvapi.Store.A3Overlay
import FvapiRef.Store.A3Overlay

open private Fvapi.Store.typedProposal Fvapi.Store.proposalDemand from FvapiRef.Store.Apply

/-! Store walks section A (SW-A3, SW-A2, SW-A4): the overlay oracle `a3Oracle` agrees with the
frozen chain on the exact serial prefix. `overlayOf root base s` = the root's committed `RowIndex`,
`.openMiss` + `.idempotency` chunks, attempt positions and point sidecars extended by `s`'s NEW
suffixes beyond `base` (`observe` keeps it; SW-A5's basis index observes the NEW authority events);
with the root's sidecars exact for `base` (N6a `RowExact`, K2 `ChunksExact`, `A2Points.PointsExact`,
`A7Facts.FactsExact`, `A5Basis.BasisExact`: the index = `ofState base` + groups 1…generation), `s`
appending to `base` (`Appends`), stamped over it (`A5Basis.Stamped`: NEW events at base generation
+ 1, the generation kept) and `s` valid: the overlay row head = `latestRow s`, the open-miss
binding = the current open miss's id,
⇒ `coalescingRow` and the `OpenBindingPreserved` decision (E-A39 facts from `rowFacts_of_valid`);
the idempotency binding names the request origin's row, whose head carries that origin ⇒
`idempotentOrigin`; the id sets ⇒ `allocatedHas`; the entry map + receipt set ⇒ `entryAt`, C07
and the receipt duplicate test, K2's `.entryHeads` ⇒ the CAS's `latestEntryRevision` (SW-A1); the
basis index + Stamped ⇒ `basisInvalid` (SW-A5, `A5Basis.basisInvalidA5_eq`); the root's N6a index
(`GenExact`) + the groups + Stamped ⇒ `committedChallenge`, that index + the overlay's NEW
descriptor keys ⇒ `descriptorHas` (SW-A8, `A8Descriptors`); the proposal's NEW
part under `s`'s validity ⇒
`overflowing` (`A4Overflow.overflowingNew_eq`); ⇒ `OracleAgrees`; the overlay's positions
(`A3Positions.PositionsExact`) ⇒ the build + checker twins = the N6a/K7 ones (A3b) ⇒ the A0 seam's
pure + demand batches = the `…With` ones. -/
namespace FvapiProof.Store.A3Agrees

open Fvapi.Store FvapiProof.Store.A0Seam FvapiProof.Store.N6Loop FvapiProof.Store.N6Index
  FvapiProof.Store.K2Index FvapiProof.Store.K2Parts FvapiProof.Store.K2Seal
  FvapiProof.Store.TierB FvapiProof.Store.SectionDelta FvapiProof.Store.A2Points

/-! ### The overlay of an accepted prefix -/

/-- The overlay after the accepted prefix from `base` to `state`: the sidecars extended by the
NEW suffixes, SW-A5's basis index observing the NEW authority events and SW-A8's key set holding
their descriptor roots (= one `observe` step from the root's overlay). -/
def overlayOf (root : SealedRoot) (base state : State) : A3Overlay :=
  { (A3Overlay.ofRoot root).extend (StateDelta.of base state) with
    basis := root.basisIdx.observe (state.authority.drop base.authority.length)
    descNew := ({} : KeySet).observe (state.authority.drop base.authority.length) }

theorem extend_append (ov : A3Overlay) (d1 d2 : StateDelta) :
    (ov.extend d1).extend d2 = ov.extend (d1 ++ d2) := by
  simp only [A3Overlay.extend, RowIndex.extend, PositionIndex.extend, PointSidecars.extend,
    AttemptFacts.extend, StateDelta.append_revisions, StateDelta.append_origins,
    StateDelta.append_answers, StateDelta.append_entries, StateDelta.append_deliveries,
    List.foldl_append]

/-- `extend` passes the basis index and the NEW descriptor keys through. -/
theorem extend_with (ov : A3Overlay) (b : BasisIndex) (k : KeySet) (d : StateDelta) :
    ({ ov with basis := b, descNew := k } : A3Overlay).extend d =
      { ov.extend d with basis := b, descNew := k } := rfl

theorem observe_overlayOf (root : SealedRoot) {base pre next : State} (p1 : Appends base pre)
    (p2 : Appends pre next) :
    A3Overlay.observe pre next (overlayOf root base pre) = overlayOf root base next := by
  simp only [A3Overlay.observe, overlayOf, extend_with, extend_append, delta_split p1 p2,
    FvapiProof.Store.A5Basis.observe_observe, FvapiProof.Store.A8Descriptors.observe_observe,
    drop_split p1.authority p2.authority]

theorem overlayOf_self (root : SealedRoot) (base : State) :
    overlayOf root base base = A3Overlay.ofRoot root := by
  have drop : base.authority.drop base.authority.length = [] := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, List.drop_length]
  simp only [overlayOf, drop, delta_self]
  rfl

/-! ### Row heads -/

theorem head?_filter' {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).head? = l.find? p
  | [] => rfl
  | x :: xs => by
    cases h : p x <;> simp [List.filter, List.find?, h, head?_filter' p xs]

theorem bind_head? (o : Option (List Row)) : o.bind List.head? = (o.getD []).head? := by
  cases o <;> rfl

theorem latestRowA3_overlayOf {root : SealedRoot} {base state : State}
    (exact : RowExact root.rows base) (grown : base.revisions.toList <+: state.revisions.toList)
    (caller id : String) :
    latestRowA3 (overlayOf root base state) caller id = latestRow state caller id := by
  have rows := rowExact_extend exact grown caller id
  simp only [latestRowA3, overlayOf, A3Overlay.extend, A3Overlay.ofRoot, StateDelta.of]
  rw [bind_head?, rows, head?_filter', latestRow_listMeaning, FvapiProof.Store.Hist.toList_def,
    List.reverse_reverse]

/-! ### Attempt positions + the build/checker twins (A3b) -/

theorem positionsExact_overlayOf {root : SealedRoot} {base state : State}
    (exact : FvapiProof.Store.A3Positions.PositionsExact root.positions base)
    (grown : base.revisions.toList <+: state.revisions.toList) :
    FvapiProof.Store.A3Positions.PositionsExact (overlayOf root base state).positions state :=
  FvapiProof.Store.A3Positions.positionsExact_extend exact grown

theorem prepareRecordsIdx_by (gens : GenIndex) (rows : RowIndex) (base : State)
    (founder : String) (hash : Hash) :
    prepareRecordsIdx gens rows base founder hash =
      prepareRecordsBy (latestRowIdx rows base) (expectedStreamGenerationIdx gens rows base)
        (introducedGenerationIdx gens base) founder hash :=
  rfl

theorem prepareRecordsBy_congr {latest latest' : State → String → String → Option Row}
    {oldGen oldGen' : State → GenOracle} (newGen : State → LogicalRef → Option Nat)
    (founder : String) (hash : Hash) {before : State} (sameRow : latest before = latest' before)
    (sameGen : oldGen before = oldGen' before) :
    prepareRecordsBy latest oldGen newGen founder hash before =
      prepareRecordsBy latest' oldGen' newGen founder hash before := by
  funext start next result
  simp only [prepareRecordsBy, sameRow, sameGen]

/-- The build twin at the exact overlay of a state growing from `base` = the N6a build. -/
theorem prepareRecordsA3_eq {root : SealedRoot} {base state : State} (gens : GenIndex)
    (founder : String) (hash : Hash) (rowExact : RowExact root.rows base)
    (exact : FvapiProof.Store.A3Positions.PositionsExact root.positions base)
    (grown : base.revisions.toList <+: state.revisions.toList) :
    prepareRecordsA3 gens base founder hash (overlayOf root base state) state =
      prepareRecordsIdx gens root.rows base founder hash state := by
  rw [prepareRecordsIdx_by]
  apply prepareRecordsBy_congr
  · funext caller id
    show latestRowA3 (overlayOf root base state) caller id =
      latestRowIdx root.rows base state caller id
    rw [latestRowA3_overlayOf rowExact grown, latestRowIdx_eq rowExact grown]
  · exact FvapiProof.Store.A3Positions.expectedStreamGenerationBy_eq rowExact grown
      (positionsExact_overlayOf exact grown)

/-- The checker twin at the exact overlay of a proposal growing from `base` = the K7 step
checker. -/
theorem constructionValidA3_eq {root : SealedRoot} {base proposal : State} (gens : GenIndex)
    (rowExact : RowExact root.rows base)
    (exact : FvapiProof.Store.A3Positions.PositionsExact root.positions base)
    (grown : base.revisions.toList <+: proposal.revisions.toList) (hash : Hash)
    (input : CheckedInput) (cache : ReadCache) :
    constructionValidA3 gens base (overlayOf root base proposal) hash input proposal cache =
      constructionValidStep gens root.rows base hash input proposal cache := by
  unfold constructionValidA3 constructionValidStep
  rw [FvapiProof.Store.A3Positions.expectedStreamGenerationBy_eq rowExact grown
    (positionsExact_overlayOf exact grown)]

/-! ### The open-miss binding -/

/-- The coalescing query (`coalescingRow_listMeaning`'s predicate). -/
abbrev missQuery (caller : String) (keys : Keys) (r : Row) : Bool :=
  r.caller == caller && r.origin.kind == .miss && r.origin.keys == keys &&
    (r.state == .queued || r.state == .beingProved)

theorem applyEntry_openMiss : ∀ (es : List Entry) (c : IndexChunks),
    es.foldl (IndexChunks.applyEntry .openMiss) c = c
  | [], _ => rfl
  | _ :: es, c => applyEntry_openMiss es c

theorem applyOrigin_openMiss : ∀ (os : List Origin) (c : IndexChunks),
    os.foldl (IndexChunks.applyOrigin .openMiss) c = c
  | [], _ => rfl
  | _ :: os, c => applyOrigin_openMiss os c

theorem overlay_openMiss (root : SealedRoot) (base state : State) :
    (overlayOf root base state).openMiss = (root.chunks.extend base state).get .openMiss := by
  rw [sidecar_get_extend]
  simp only [Extended, IndexChunks.extend, applyEntry_openMiss, applyOrigin_openMiss, overlayOf,
    A3Overlay.extend, A3Overlay.ofRoot, IndexSidecar.get, StateDelta.of]

theorem openMissKey_eq {r : Row} {caller : String} {keys : Keys}
    (same : indexKey (.openMiss r.caller r.origin.keys r.id r.revision) =
      openMissKey caller keys) : r.caller = caller ∧ r.origin.keys = keys := by
  simp only [indexKey, openMissKey, List.cons.injEq, KeyAtom.text.injEq] at same
  obtain ⟨c, s, t, u, -⟩ := same
  exact ⟨c, keys_eq (optionAtom_inj s) (optionAtom_inj t) (optionAtom_inj u)⟩

theorem mem_openMiss_candidates {state : State} {x : IndexItem} :
    x ∈ indexCandidates state .openMiss ↔ ∃ r ∈ currentRows state,
      (r.origin.kind = .miss ∧ (r.state = .queued ∨ r.state = .beingProved)) ∧
        x = .openMiss r.caller r.origin.keys r.id r.revision := by
  simp only [indexCandidates, List.mem_filterMap]
  constructor
  · rintro ⟨r, member, chosen⟩
    by_cases opened : r.origin.kind = .miss ∧ (r.state = .queued ∨ r.state = .beingProved)
    · simp only [opened, and_self, ↓reduceIte, Option.some.injEq] at chosen
      exact ⟨r, member, opened, chosen.symm⟩
    · simp only [opened, ↓reduceIte, reduceCtorEq] at chosen
  · rintro ⟨r, member, opened, rfl⟩
    exact ⟨r, member, by simp only [opened, and_self, ↓reduceIte]⟩

/-- The overlay binding = the id of the current open miss of (caller, keys). -/
theorem bindingA3_overlayOf {root : SealedRoot} {base state : State}
    (exact : ChunksExact root.chunks base) (grows : Grows base state)
    (valid : (FvapiSpec.StoreModel.toState state).Valid) (caller : String) (keys : Keys) :
    bindingA3 (overlayOf root base state) caller keys =
      ((currentRows state).find? (missQuery caller keys)).map Row.id := by
  have ext := sidecar_extend grows valid (fun kind => exact kind) .openMiss
  have asc : ItemsAscending (index state .openMiss) := ext.2 ▸ ext.1.ascending
  simp only [bindingA3]
  rw [overlay_openMiss, find?_eq (layout_of_shape ext.1), ext.2]
  cases hfind : (currentRows state).find? (missQuery caller keys) with
  | some r =>
    have member := List.mem_of_find?_eq_some hfind
    have query := List.find?_some hfind
    simp only [missQuery, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at query
    obtain ⟨⟨⟨hc, hmiss⟩, hkeys⟩, hopen⟩ := query
    have inItems : IndexItem.openMiss r.caller r.origin.keys r.id r.revision ∈
        index state .openMiss :=
      (mem_index state .openMiss _).mpr
        (mem_openMiss_candidates.mpr ⟨r, member, ⟨hmiss, hopen⟩, rfl⟩)
    have found := (findItem_some (k := openMissKey caller keys) asc).mpr
      ⟨inItems, by simp only [indexKey, openMissKey, hc, hkeys]⟩
    rw [found]
    rfl
  | none =>
    have absent : findItem (openMissKey caller keys) (index state .openMiss) = none := by
      apply (findItem_none asc).mpr
      intro x member same
      obtain ⟨r, current, ⟨hmiss, hopen⟩, rfl⟩ :=
        mem_openMiss_candidates.mp ((mem_index state .openMiss x).mp member)
      obtain ⟨hc, hkeys⟩ := openMissKey_eq same
      have none := List.find?_eq_none.mp hfind r current
      simp only [missQuery, hc, hmiss, hkeys, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        beq_iff_eq, Bool.and_true] at none
      exact none hopen
    rw [absent]
    rfl

/-! ### Coalescing + open binding -/

/-- A current row is its row's latest (E-A39 revision uniqueness). -/
theorem current_latest {state : State} (facts : RowFacts state) {r : Row}
    (current : r ∈ currentRows state) : latestRow state r.caller r.id = some r := by
  rw [currentRows_listMeaning, List.mem_filter] at current
  obtain ⟨member, isCurrent⟩ := current
  cases latest : latestRow state r.caller r.id with
  | none => simp only [latest, Option.map_none, Option.getD_none, Bool.false_eq_true] at isCurrent
  | some x =>
    simp only [latest, Option.map_some, Option.getD_some, beq_iff_eq] at isCurrent
    rw [latestRow_listMeaning] at latest
    have xMember := List.mem_reverse.mp (List.mem_of_find?_eq_some latest)
    have props := List.find?_some latest
    simp only [Bool.and_eq_true, beq_iff_eq] at props
    rw [facts.versions x xMember r member props.1 props.2 isCurrent]

theorem coalescingRowA3_overlayOf {root : SealedRoot} {base state : State}
    (rowExact : RowExact root.rows base) (chunksExact : ChunksExact root.chunks base)
    (grows : Grows base state) (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (caller : String) (keys : Keys) :
    coalescingRowA3 (overlayOf root base state) caller keys = coalescingRow state caller keys := by
  rw [coalescingRow_listMeaning]
  simp only [coalescingRowA3, bindingA3_overlayOf chunksExact grows valid]
  cases hfind : (currentRows state).find? (missQuery caller keys) with
  | none => rfl
  | some r =>
    have member := List.mem_of_find?_eq_some hfind
    have query := List.find?_some hfind
    simp only [missQuery, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at query
    simp only [Option.map_some, Option.bind_some,
      latestRowA3_overlayOf rowExact grows.revisions]
    rw [← query.1.1.1]
    exact current_latest (rowFacts_of_valid valid) member

/-- The current open misses of one (caller, keys) are one row (E-A39 `OpenUnique`). -/
theorem open_unique {state : State} (facts : RowFacts state) {a b : Row}
    (ca : a ∈ currentRows state) (cb : b ∈ currentRows state)
    (oa : a.origin.kind = .miss ∧ (a.state = .queued ∨ a.state = .beingProved))
    (ob : b.origin.kind = .miss ∧ (b.state = .queued ∨ b.state = .beingProved))
    (caller : a.caller = b.caller) (keys : a.origin.keys = b.origin.keys) : a.id = b.id := by
  have unique := facts.unique state.revisions.toList.length (Nat.le_refl _)
  rw [List.take_length] at unique
  have latest : ∀ r ∈ currentRows state, IsLatest state.revisions.toList r := fun r current => by
    have := current_latest facts current
    rw [latestRow_listMeaning] at this
    exact this
  exact unique a b (latest a ca) (latest b cb) oa ob caller keys

theorem openBindingA3_overlayOf {root : SealedRoot} {base state : State}
    (chunksExact : ChunksExact root.chunks base) (grows : Grows base state)
    (valid : (FvapiSpec.StoreModel.toState state).Valid) (old : Row) (u : Update) :
    openBindingA3 (overlayOf root base state) old u =
      Decidable.decide (OpenBindingPreserved state old u) := by
  have facts := rowFacts_of_valid valid
  simp only [openBindingA3, bindingA3_overlayOf chunksExact grows valid, OpenBindingPreserved,
    FvapiProof.Store.Hist.all_eq]
  apply Eq.symm
  by_cases opening : (old.origin.kind == .miss && (u.state == .queued || u.state == .beingProved))
    = true
  · simp only [opening, ↓reduceIte, Bool.true_and]
    cases hfind : (currentRows state).find? (missQuery old.caller old.origin.keys) with
    | none =>
      simp only [Option.map_none, decide_eq_true_iff, List.all_eq_true]
      intro other member
      by_cases current : rowIsCurrent state other = true
      · have inCurrent : other ∈ currentRows state := by
          simp only [currentRows, FvapiProof.Store.Hist.filter_eq, List.mem_filter]
          exact ⟨member, current⟩
        have none := List.find?_eq_none.mp hfind other inCurrent
        simp only [missQuery] at none
        simp only [current, Bool.not_true, Bool.false_eq_true, ↓reduceIte, none]
      · simp only [current, Bool.not_false, ↓reduceIte]
    | some r =>
      have rMember := List.mem_of_find?_eq_some hfind
      have query := List.find?_some hfind
      simp only [missQuery, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at query
      obtain ⟨⟨⟨hc, hmiss⟩, hkeys⟩, hopen⟩ := query
      simp only [Option.map_some]
      by_cases same : r.id = old.id
      · simp only [same, beq_self_eq_true, decide_eq_true_iff, List.all_eq_true]
        intro other member
        by_cases current : rowIsCurrent state other = true
        · have inCurrent : other ∈ currentRows state := by
            simp only [currentRows, FvapiProof.Store.Hist.filter_eq, List.mem_filter]
            exact ⟨member, current⟩
          simp only [current, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i hit
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hit
            obtain ⟨⟨⟨oc, omiss⟩, okeys⟩, oopen⟩ := hit
            have ids := open_unique facts inCurrent rMember ⟨omiss, oopen⟩ ⟨hmiss, hopen⟩
              (oc.trans hc.symm) (okeys.trans hkeys.symm)
            simp only [ids, same, beq_self_eq_true]
          · rfl
        · simp only [current, Bool.not_false, ↓reduceIte]
      · have differs : (r.id == old.id) = false := beq_false_of_ne same
        simp only [differs, decide_eq_false_iff_not, List.all_eq_true]
        intro all
        have rIn : r ∈ state.revisions.toList ∧ rowIsCurrent state r = true := by
          simpa only [currentRows, FvapiProof.Store.Hist.filter_eq, List.mem_filter] using rMember
        have atR := all r rIn.1
        simp only [rIn.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc, hmiss, hkeys,
          beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.or_eq_true, beq_iff_eq, hopen,
          differs] at atR
  · have closed : (old.origin.kind == .miss && (u.state == .queued || u.state == .beingProved))
        = false := by simpa using opening
    simp only [closed, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff,
      List.all_eq_true]
    intro other _
    split <;> rfl

/-! ### Request replay + the id namespace (SW-A2) -/

theorem applyEntry_idempotency : ∀ (es : List Entry) (c : IndexChunks),
    es.foldl (IndexChunks.applyEntry .idempotency) c = c
  | [], _ => rfl
  | _ :: es, c => applyEntry_idempotency es c

theorem applyRow_idempotency : ∀ (rs : List Row) (c : IndexChunks),
    rs.foldl (IndexChunks.applyRow .idempotency) c = c
  | [], _ => rfl
  | _ :: rs, c => applyRow_idempotency rs c

theorem overlay_idempotency (root : SealedRoot) (base state : State) :
    (overlayOf root base state).idempotency =
      (root.chunks.extend base state).get .idempotency := by
  rw [sidecar_get_extend]
  simp only [Extended, IndexChunks.extend, applyEntry_idempotency, applyRow_idempotency,
    overlayOf, A3Overlay.extend, A3Overlay.ofRoot, IndexSidecar.get, StateDelta.of]

open FvapiSpec.StoreModel in
/-- In a valid state each origin = its row's latest revision's origin (`Row.Shape`: a revision's
origin carries its row's caller + id; every revision's origin is stored; one origin per
(caller, id); every origin has a latest revision). -/
theorem origin_latest {state : State} (valid : (toState state).Valid) {o : Origin}
    (member : o ∈ state.origins.toList) :
    (latestRow state o.caller o.id).map Row.origin = some o := by
  have originMem : ∀ x ∈ state.origins.toList, toOrigin x ∈ (toState state).origins :=
    fun x m => by
      simp only [toState, chron_eq]
      exact List.mem_map_of_mem m
  have toOrigin_inj : ∀ {a b : Origin}, toOrigin a = toOrigin b → a = b := by
    intro a b same
    have back := congrArg fromOrigin same
    simpa only [originRoundTrip] using back
  have parts := valid
  obtain ⟨_, _, _, _, _, originsNodup, _, _, _, _, _, _, originFacts, rows, _⟩ := parts
  obtain ⟨-, ⟨spec, specLatest⟩, -⟩ := originFacts _ (originMem o member)
  have bridge := FvapiProof.Store.Model.latestRowExact state o.caller o.id
  have specIs : FvapiSpec.Store.latestRow (toState state) o.caller o.id = some spec := specLatest
  rw [specIs] at bridge
  cases hl : Fvapi.Store.latestRow state o.caller o.id with
  | none =>
    rw [hl] at bridge
    simp at bridge
  | some r =>
    rw [latestRow_listMeaning] at hl
    have rMem : r ∈ state.revisions.toList := List.mem_reverse.mp (List.mem_of_find?_eq_some hl)
    have props := List.find?_some hl
    simp only [Bool.and_eq_true, beq_iff_eq] at props
    have rSpec : toRow r ∈ (toState state).revisions := by
      simp only [toState, chron_eq]
      exact List.mem_map_of_mem rMem
    have shape := (rows _ rSpec).1.1
    have stored := (rows _ rSpec).2.1
    have pair : ((toRow r).origin.caller, (toRow r).origin.id) =
        ((toOrigin o).caller, (toOrigin o).id) := by
      rw [← shape.1, ← shape.2.1]
      show (r.caller, r.id) = (o.caller, o.id)
      rw [props.1, props.2]
    have same := inj_of_nodup_map originsNodup stored (originMem o member) pair
    exact congrArg some (toOrigin_inj same)

/-- The overlay's replay lookup = the frozen `idempotentOrigin` (the first request origin of
(caller, key)). -/
theorem idempotentOriginA2_overlayOf {root : SealedRoot} {base state : State}
    (rowExact : RowExact root.rows base) (chunksExact : ChunksExact root.chunks base)
    (grows : Appends base state) (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (caller key : String) :
    idempotentOriginA2 (overlayOf root base state) caller key =
      idempotentOrigin state caller key := by
  have ext := sidecar_extend grows.grows valid (fun kind => chunksExact kind) .idempotency
  have asc : ItemsAscending (index state .idempotency) := ext.2 ▸ ext.1.ascending
  simp only [idempotentOriginA2]
  rw [overlay_idempotency, find?_eq (layout_of_shape ext.1), ext.2, idempotentOrigin_listMeaning]
  cases hfind : state.origins.toList.find? (fun o =>
      o.caller == caller && o.kind == .request && o.idempotency == some key) with
  | some o =>
    have member := List.mem_of_find?_eq_some hfind
    have query := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at query
    obtain ⟨⟨hc, hk⟩, hi⟩ := query
    have inItems : IndexItem.idempotency o.caller key o.id ∈ index state .idempotency :=
      (mem_index state .idempotency _).mpr ((mem_candidates_idem state _).mpr
        ⟨o, member, mem_originNew.mpr ⟨hk, key, hi, rfl⟩⟩)
    have found := (findItem_some (k := idempotencyKey caller key) asc).mpr
      ⟨inItems, by simp only [indexKey, idempotencyKey, hc]⟩
    rw [found]
    simp only
    rw [latestRowA3_overlayOf rowExact grows.revisions, ← hc]
    exact origin_latest valid member
  | none =>
    have absent : findItem (idempotencyKey caller key) (index state .idempotency) = none := by
      apply (findItem_none asc).mpr
      intro x member same
      obtain ⟨o, om, xo⟩ :=
        (mem_candidates_idem state x).mp ((mem_index state .idempotency x).mp member)
      obtain ⟨hk, k, hi, rfl⟩ := mem_originNew.mp xo
      simp [indexKey, idempotencyKey] at same
      obtain ⟨hc, hkey⟩ := same
      have none := List.find?_eq_none.mp hfind o om
      simp [hc, hk, hi, hkey] at none
    rw [absent]

/-- The overlay's id namespace = the frozen `allocatedHas` (origins + answers, any caller). -/
theorem allocatedHasA2_overlayOf {root : SealedRoot} {base state : State}
    (pointsExact : PointsExact root.points base) (grows : Appends base state) (id : String) :
    allocatedHasA2 (overlayOf root base state) id = allocatedHas state id :=
  (pointsExact_extend pointsExact grows.origins grows.answers grows.entries
    grows.deliveries).allocated id

/-! ### Entries + receipts (SW-A1) -/

theorem entryAtA1_overlayOf {root : SealedRoot} {base state : State}
    (pointsExact : PointsExact root.points base) (grows : Appends base state) (e : EntryId) :
    entryAtA1 (overlayOf root base state) e = entryAt state e :=
  (pointsExact_extend pointsExact grows.origins grows.answers grows.entries
    grows.deliveries).entryAt e

theorem deliveryDuplicateA1_overlayOf {root : SealedRoot} {base state : State}
    (pointsExact : PointsExact root.points base) (grows : Appends base state)
    (receipt : Fvapi.Json.Value) :
    deliveryDuplicateA1 (overlayOf root base state) receipt =
      state.deliveries.any fun pair => Decidable.decide (pair.2 = receipt) :=
  (pointsExact_extend pointsExact grows.origins grows.answers grows.entries
    grows.deliveries).receipts receipt

theorem issueEntryRetainedA1_overlayOf {root : SealedRoot} {base state : State}
    (pointsExact : PointsExact root.points base) (grows : Appends base state)
    (receipt : Fvapi.Json.Value) :
    issueEntryRetainedA1 (overlayOf root base state) receipt =
      Decidable.decide (IssueEntryRetained state receipt) :=
  (pointsExact_extend pointsExact grows.origins grows.answers grows.entries
    grows.deliveries).issueEntryRetained receipt

theorem applyRow_entryHeads : ∀ (rs : List Row) (c : IndexChunks),
    rs.foldl (IndexChunks.applyRow .entryHeads) c = c
  | [], _ => rfl
  | _ :: rs, c => applyRow_entryHeads rs c

theorem applyOrigin_entryHeads : ∀ (os : List Origin) (c : IndexChunks),
    os.foldl (IndexChunks.applyOrigin .entryHeads) c = c
  | [], _ => rfl
  | _ :: os, c => applyOrigin_entryHeads os c

theorem overlay_entryHeads (root : SealedRoot) (base state : State) :
    (overlayOf root base state).entryHeads =
      (root.chunks.extend base state).get .entryHeads := by
  rw [sidecar_get_extend]
  simp only [Extended, IndexChunks.extend, applyRow_entryHeads, applyOrigin_entryHeads,
    overlayOf, A3Overlay.extend, A3Overlay.ofRoot, IndexSidecar.get, StateDelta.of]

theorem mem_entryHeads_candidates {state : State} {x : IndexItem} :
    x ∈ indexCandidates state .entryHeads ↔ ∃ e ∈ state.entries.toList,
      e.identity.revision = latestEntryRevision state e.identity.id ∧
        x = .entryHead e.identity := by
  simp only [indexCandidates, FvapiProof.Store.Hist.filter_eq, List.mem_map, List.mem_filter,
    beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨member, latest⟩, rfl⟩
    exact ⟨e, member, latest, rfl⟩
  · rintro ⟨e, member, latest, rfl⟩
    exact ⟨e, ⟨member, latest⟩, rfl⟩

/-- The overlay's entry head = the frozen CAS fold (`latestEntryRevision`; 0 without an entry of
that id). -/
theorem latestEntryRevisionA1_overlayOf {root : SealedRoot} {base state : State}
    (chunksExact : ChunksExact root.chunks base) (grows : Appends base state)
    (valid : (FvapiSpec.StoreModel.toState state).Valid) (id : String) :
    latestEntryRevisionA1 (overlayOf root base state) id = latestEntryRevision state id := by
  have ext := sidecar_extend grows.grows valid (fun kind => chunksExact kind) .entryHeads
  have asc : ItemsAscending (index state .entryHeads) := ext.2 ▸ ext.1.ascending
  simp only [latestEntryRevisionA1]
  rw [overlay_entryHeads, find?_eq (layout_of_shape ext.1), ext.2]
  by_cases held : ∃ e ∈ state.entries.toList, e.identity.id = id
  · obtain ⟨e, member, hid, hrev⟩ := FvapiProof.Store.A1Points.latest_attained held
    have inItems : IndexItem.entryHead e.identity ∈ index state .entryHeads :=
      (mem_index state .entryHeads _).mpr
        (mem_entryHeads_candidates.mpr ⟨e, member, by rw [hid]; exact hrev, rfl⟩)
    have found := (findItem_some (k := [KeyAtom.text id]) asc).mpr
      ⟨inItems, by simp only [indexKey, hid]⟩
    rw [found]
    exact hrev
  · have absent : findItem [KeyAtom.text id] (index state .entryHeads) = none := by
      apply (findItem_none asc).mpr
      intro x member same
      obtain ⟨e, em, -, rfl⟩ :=
        mem_entryHeads_candidates.mp ((mem_index state .entryHeads x).mp member)
      simp [indexKey] at same
      exact held ⟨e, em, same⟩
    rw [absent]
    exact (FvapiProof.Store.A1Points.latest_absent held).symm

/-! ### Agreement + the batches -/

theorem a3_agrees {root : SealedRoot} {base state : State} (rowExact : RowExact root.rows base)
    (chunksExact : ChunksExact root.chunks base) (pointsExact : PointsExact root.points base)
    (factsExact : FvapiProof.Store.A7Facts.FactsExact root.points.facts base)
    (basisExact : FvapiProof.Store.A5Basis.BasisExact root.basisIdx base)
    (genExact : GenExact root.gens base)
    (grows : Appends base state) (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (stamped : FvapiProof.Store.A5Basis.Stamped base state) :
    OracleAgrees (a3Oracle state (overlayOf root base state)) state where
  latestRow caller id := latestRowA3_overlayOf rowExact grows.revisions caller id
  coalescingRow caller keys :=
    coalescingRowA3_overlayOf rowExact chunksExact grows.grows valid caller keys
  idempotentOrigin caller key :=
    idempotentOriginA2_overlayOf rowExact chunksExact grows valid caller key
  allocatedHas id := allocatedHasA2_overlayOf pointsExact grows id
  entryAt e := entryAtA1_overlayOf pointsExact grows e
  latestEntryRevision id := latestEntryRevisionA1_overlayOf chunksExact grows valid id
  deliveryDuplicate receipt := deliveryDuplicateA1_overlayOf pointsExact grows receipt
  committedChallenge receipt := FvapiProof.Store.A8Descriptors.committedChallengeA8_eq genExact
    basisExact stamped valid receipt
  issueEntryRetained receipt := issueEntryRetainedA1_overlayOf pointsExact grows receipt
  basisInvalid c := FvapiProof.Store.A5Basis.basisInvalidA5_eq basisExact stamped valid c
  descriptorHas ref :=
    FvapiProof.Store.A8Descriptors.descriptorHasA8_eq genExact grows.authority valid ref
  openBinding u old _ := openBindingA3_overlayOf chunksExact grows.grows valid old u
  attemptAppend _ _ _ found a := FvapiProof.Store.A7Facts.attemptAppendA7_eq
    (FvapiProof.Store.A7Facts.factsExact_extend factsExact grows.revisions valid) found a
  updateShape u _ found now := FvapiProof.Store.A7Facts.updateShapeA7_eq valid found u now
  admitShape a _ _ _ found now := FvapiProof.Store.A7Facts.admitShapeA7_eq valid found a now
  overflowing _ _ _ _ _ ok := FvapiProof.Store.A4Overflow.overflowingNew_eq valid ok

/-- The loop invariant: the accepted prefix's overlay, a state appending to the base, valid, and
stamped over the base (SW-A5's serial relation). -/
def A3Inv (root : SealedRoot) (base state : State) (ov : A3Overlay) : Prop :=
  ov = overlayOf root base state ∧ Appends base state ∧
    (FvapiSpec.StoreModel.toState state).Valid ∧ FvapiProof.Store.A5Basis.Stamped base state

theorem a3Inv_start (root : SealedRoot) {base : State}
    (valid : (FvapiSpec.StoreModel.toState base).Valid) :
    A3Inv root base base (A3Overlay.ofRoot root) :=
  ⟨(overlayOf_self root base).symm, appends_refl base, valid,
    FvapiProof.Store.A5Basis.stamped_refl base⟩

theorem a3Inv_agrees {root : SealedRoot} {base : State} (rowExact : RowExact root.rows base)
    (chunksExact : ChunksExact root.chunks base) (pointsExact : PointsExact root.points base)
    (factsExact : FvapiProof.Store.A7Facts.FactsExact root.points.facts base)
    (basisExact : FvapiProof.Store.A5Basis.BasisExact root.basisIdx base)
    (genExact : GenExact root.gens base) :
    ∀ state ov, A3Inv root base state ov → OracleAgrees (a3Source.oracle state ov) state := by
  rintro state ov ⟨rfl, grows, valid, stamped⟩
  exact a3_agrees rowExact chunksExact pointsExact factsExact basisExact genExact grows valid
    stamped

theorem a3Inv_parsed {ρ ε : Type} {root : SealedRoot} {base : State}
    (rowExact : RowExact root.rows base)
    (parseBy : (String → String → Option Row) → State → CandidateData → ρ →
      Except ε (Except DecisionError Command))
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (hparse : ∀ state, parse state = parseBy (latestRow state) state) :
    ∀ state ov, A3Inv root base state ov →
      (fun state ov => parseBy (latestRowA3 ov) state) state ov = parse state := by
  rintro state ov ⟨rfl, grows, _⟩
  have same : latestRowA3 (overlayOf root base state) = latestRow state :=
    funext fun caller => funext fun id => latestRowA3_overlayOf rowExact grows.revisions caller id
  simp only [same, hparse]

theorem a3Inv_step {root : SealedRoot} {base pre next : State} {ov : A3Overlay}
    (inv : A3Inv root base pre ov) (grown : Appends pre next)
    (valid : (FvapiSpec.StoreModel.toState next).Valid)
    (stamp : FvapiProof.Store.A5Basis.Stamped pre next) :
    A3Inv root base next (a3Source.observe pre next ov) := by
  obtain ⟨rfl, grows, _, stamped⟩ := inv
  exact ⟨observe_overlayOf root grows grown, appends_trans grows grown, valid,
    FvapiProof.Store.A5Basis.stamped_trans stamped stamp⟩

/-- The pure batch with the overlay oracle + an overlay-read checker and build = the `…With`
batch, from an exact root (`RowExact` + `ChunksExact` + `PointsExact` + `FactsExact` + `BasisExact`
+ `GenExact` for `base`, `base` valid; `hparse`: the parser = its `latestRow` instance, as the
shipped parser is by definition). `built`: the build = its frozen one at the exact overlay
of each valid state
appending to `base`, on that state's accepted typed proposals (the call domain SW-A7's count twin
needs: `A7Build.prepareRecordsA7_eq` holds wherever the NEW rows extend); `checked`: the
checker = its frozen one at the exact overlay of each valid state's accepted typed proposal (the
decision's own input; the call domain SW-A6's delta checker needs:
`A6Meaning.constructionValidA6_eq` holds on typed steps); `step` = an accepted frozen step
appends to its valid prestate, stays valid and is stamped over it (SW-A5: its NEW events at the
prestate's generation + 1, the generation kept). -/
theorem a3_batch {ρ ε : Type} (root : SealedRoot) (checker' : A3Overlay → ConstructionChecker)
    (checker : ConstructionChecker) (policy : OwnerPolicy) (hash : Hash) (base : State)
    (now : Nat) (entropy : List Entropy) (data : CandidateData) (inputs : List ρ)
    (parseBy : (String → String → Option Row) → State → CandidateData → ρ →
      Except ε (Except DecisionError Command))
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (hparse : ∀ state, parse state = parseBy (latestRow state) state)
    (build' : State → A3Overlay → CandidateData → State → Result → Except ReadError CandidateData)
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    (rowExact : RowExact root.rows base) (chunksExact : ChunksExact root.chunks base)
    (pointsExact : PointsExact root.points base)
    (factsExact : FvapiProof.Store.A7Facts.FactsExact root.points.facts base)
    (basisExact : FvapiProof.Store.A5Basis.BasisExact root.basisIdx base)
    (genExact : GenExact root.gens base)
    (baseValid : (FvapiSpec.StoreModel.toState base).Valid)
    (built : ∀ state, Appends base state → (FvapiSpec.StoreModel.toState state).Valid →
      ∀ command facts proposal result remaining,
        Fvapi.Store.typedProposal policy state command facts = (proposal, .ok result, remaining) →
          ∀ data, build' state (overlayOf root base state) data proposal result =
            build state data proposal result)
    (checked : ∀ state, Appends base state → (FvapiSpec.StoreModel.toState state).Valid →
      ∀ command facts proposal result remaining,
        Fvapi.Store.typedProposal policy state command facts = (proposal, .ok result, remaining) →
          ∀ (data : CandidateData) cache, checker' (overlayOf root base proposal) hash
              ⟨state, command, facts, data.address, data.observe⟩ proposal cache =
            checker hash ⟨state, command, facts, data.address, data.observe⟩ proposal cache)
    (step : ∀ state command facts data effect, Appends base state →
      (FvapiSpec.StoreModel.toState state).Valid →
      (decidePreparedFastWith checker policy hash state command facts data
        (build state)).1.outcome = .ok effect →
      Appends state effect.state ∧ (FvapiSpec.StoreModel.toState effect.state).Valid ∧
        FvapiProof.Store.A5Basis.Stamped state effect.state) :
    decideBatchPreparedBy a3Source checker' policy hash base (A3Overlay.ofRoot root) now
        entropy data inputs (fun state ov => parseBy (latestRowA3 ov) state) build' =
      decideBatchPreparedWith checker policy hash base now entropy data inputs parse build :=
  decideBatchPreparedBy_eq a3Source checker' checker policy hash base
    (A3Overlay.ofRoot root) now entropy data inputs (fun state ov => parseBy (latestRowA3 ov) state)
    parse build' build
    (A3Inv root base)
    (a3Inv_agrees rowExact chunksExact pointsExact factsExact basisExact genExact)
    (a3Inv_parsed rowExact parseBy parse hparse)
    (fun state ov inv command facts proposal result remaining proposed data => by
      obtain ⟨rfl, grows, valid, -⟩ := inv
      exact built state grows valid command facts proposal result remaining proposed data)
    (fun state ov inv command facts proposal result remaining proposed data cache => by
      obtain ⟨rfl, grows, valid, -⟩ := inv
      have ext := typedProposal_appends policy state command facts
      rw [proposed] at ext
      rw [show a3Source.observe state proposal (overlayOf root base state) =
        overlayOf root base proposal from observe_overlayOf root grows ext]
      exact checked state grows valid command facts proposal result remaining proposed data cache)
    (fun state ov inv command facts data effect accepted =>
      have next := step state command facts data effect inv.2.1 inv.2.2.1 accepted
      a3Inv_step inv next.1 next.2.1 next.2.2)
    (a3Inv_start root baseValid)

/-- The demand batch with the overlay oracle + an overlay-read checker and build = the `…With`
demand batch (equal programs); premises as `a3_batch`, with `built` + `checked` over successful
proposal leaves (`proposalDemand`, at the facts they consume) and `step` over successful
prepared-decision leaves. -/
theorem a3_batchDemand {ρ ε : Type} (root : SealedRoot)
    (checker' : A3Overlay → ConstructionChecker) (checker : ConstructionChecker)
    (policy : OwnerPolicy) (hash : Hash) (base : State) (facts : Facts) (data : CandidateData)
    (inputs : List ρ)
    (parseBy : (String → String → Option Row) → State → CandidateData → ρ →
      Except ε (Except DecisionError Command))
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (hparse : ∀ state, parse state = parseBy (latestRow state) state)
    (build' : State → A3Overlay → CandidateData → State → Result → Except ReadError CandidateData)
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    (rowExact : RowExact root.rows base) (chunksExact : ChunksExact root.chunks base)
    (pointsExact : PointsExact root.points base)
    (factsExact : FvapiProof.Store.A7Facts.FactsExact root.points.facts base)
    (basisExact : FvapiProof.Store.A5Basis.BasisExact root.basisIdx base)
    (genExact : GenExact root.gens base)
    (baseValid : (FvapiSpec.StoreModel.toState base).Valid)
    (built : ∀ state, Appends base state → (FvapiSpec.StoreModel.toState state).Valid →
      ∀ command proposal result consumed,
        Leaf (Fvapi.Store.proposalDemand policy state command facts)
          (proposal, .ok result, consumed) →
          ∀ data, build' state (overlayOf root base state) data proposal result =
            build state data proposal result)
    (checked : ∀ state, Appends base state → (FvapiSpec.StoreModel.toState state).Valid →
      ∀ command proposal result consumed,
        Leaf (Fvapi.Store.proposalDemand policy state command facts)
          (proposal, .ok result, consumed) →
          ∀ (data : CandidateData) cache, checker' (overlayOf root base proposal) hash
              ⟨state, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩ proposal cache =
            checker hash ⟨state, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩
              proposal cache)
    (step : ∀ state command data decision nextData effect, Appends base state →
      (FvapiSpec.StoreModel.toState state).Valid →
      Leaf (decidePreparedDemandWith checker policy hash state command facts data (build state))
        (decision, nextData) → decision.outcome = .ok effect →
      Appends state effect.state ∧ (FvapiSpec.StoreModel.toState effect.state).Valid ∧
        FvapiProof.Store.A5Basis.Stamped state effect.state) :
    decideBatchPreparedDemandBy a3Source checker' policy hash base
        (A3Overlay.ofRoot root) facts data inputs (fun state ov => parseBy (latestRowA3 ov) state)
        build' =
      decideBatchPreparedDemandWith checker policy hash base facts data inputs parse build :=
  decideBatchPreparedDemandBy_eq a3Source checker' checker policy hash base
    (A3Overlay.ofRoot root) facts data inputs (fun state ov => parseBy (latestRowA3 ov) state)
    parse build' build
    (A3Inv root base)
    (a3Inv_agrees rowExact chunksExact pointsExact factsExact basisExact genExact)
    (a3Inv_parsed rowExact parseBy parse hparse)
    (fun state ov inv command proposal result consumed leaf data => by
      obtain ⟨rfl, grows, valid, -⟩ := inv
      exact built state grows valid command proposal result consumed leaf data)
    (fun state ov inv command proposal result consumed leaf data cache => by
      obtain ⟨rfl, grows, valid, -⟩ := inv
      have ext := proposalDemand_appends policy state command facts _ leaf
      rw [show a3Source.observe state proposal (overlayOf root base state) =
        overlayOf root base proposal from observe_overlayOf root grows ext]
      exact checked state grows valid command proposal result consumed leaf data cache)
    (fun state ov inv command data decision nextData effect leaf accepted =>
      have next := step state command data decision nextData effect inv.2.1 inv.2.2.1 leaf
        accepted
      a3Inv_step inv next.1 next.2.1 next.2.2)
    (a3Inv_start root baseValid)

/-- The single pure decision at the root (driver `apply`): the overlay oracle + build at `ofRoot`
and an overlay-read checker at the tentative overlay (`ofRoot` observed over the proposal) = the
frozen decision; `built` = the root build's equality on the root's accepted typed proposals,
`checked` = the checker's equality at that tentative overlay. -/
theorem a3_apply (root : SealedRoot) (checker' : A3Overlay → ConstructionChecker)
    (checker : ConstructionChecker) (policy : OwnerPolicy) (hash : Hash) (base : State)
    (command : Command) (facts : Facts) (data : CandidateData)
    (build' build : CandidateData → State → Result → Except ReadError CandidateData)
    (rowExact : RowExact root.rows base) (chunksExact : ChunksExact root.chunks base)
    (pointsExact : PointsExact root.points base)
    (factsExact : FvapiProof.Store.A7Facts.FactsExact root.points.facts base)
    (basisExact : FvapiProof.Store.A5Basis.BasisExact root.basisIdx base)
    (genExact : GenExact root.gens base)
    (baseValid : (FvapiSpec.StoreModel.toState base).Valid)
    (built : ∀ proposal result remaining,
      Fvapi.Store.typedProposal policy base command facts = (proposal, .ok result, remaining) →
        ∀ data, build' data proposal result = build data proposal result)
    (checked : ∀ proposal result remaining,
      Fvapi.Store.typedProposal policy base command facts = (proposal, .ok result, remaining) →
        ∀ (data : CandidateData) cache, checker' (overlayOf root base proposal) hash
            ⟨base, command, facts, data.address, data.observe⟩ proposal cache =
          checker hash ⟨base, command, facts, data.address, data.observe⟩ proposal cache) :
    decidePreparedFastBy a3Source checker' policy hash base (A3Overlay.ofRoot root) command facts
        data build' =
      decidePreparedFastWith checker policy hash base command facts data build := by
  have agrees := a3Inv_agrees rowExact chunksExact pointsExact factsExact basisExact genExact
    base _
    (a3Inv_start root baseValid)
  refine decidePreparedFastBy_eq a3Source checker' checker policy hash base
    (A3Overlay.ofRoot root) command facts data build' build agrees
    built ?_
  intro proposal result remaining proposed data cache
  have ext := typedProposal_appends policy base command facts
  rw [proposed] at ext
  rw [← overlayOf_self root base, show a3Source.observe base proposal (overlayOf root base base) =
    overlayOf root base proposal from observe_overlayOf root (appends_refl _) ext]
  exact checked proposal result remaining proposed data cache

/-- The root's row lookup at `ofRoot` = the frozen `latestRow` of the base (the enqueue + apply
parses). -/
theorem a3_root_latest {root : SealedRoot} {base : State} (rowExact : RowExact root.rows base) :
    latestRowA3 (A3Overlay.ofRoot root) = latestRow base := by
  rw [← overlayOf_self root base]
  exact funext fun caller => funext fun id =>
    latestRowA3_overlayOf rowExact (List.prefix_refl _) caller id

end FvapiProof.Store.A3Agrees
