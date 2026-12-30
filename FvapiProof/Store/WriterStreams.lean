import FvapiProof.Store.K2Covered
import FvapiProof.Store.StartupCongruence
import FvapiProof.Store.StartupGroups
import FvapiProof.Store.WriterCarry

open private Fvapi.Store.appendItems from FvapiRef.Store.Seal

/-! The writer's request, answer + change histories: a seal keeps each one readable by the
production reader, its items the state's own objects in order, every block stamped with the
generation that introduced its objects. The authority history has its own proof
(`F2Seal.seal_authority`): its stamps come from its items, these from the authority that names
them. -/
namespace FvapiProof.Store.WriterStreams

variable {hash : Fvapi.Store.Hash}

section Introduced

open FvapiSpec.Store

/-- An element past a prefix has a key no element of the prefix has. -/
theorem fresh_at {α β : Type} {xs ys : List α} (grown : xs <+: ys) {key : α → β}
    (nodup : (ys.map key).Nodup) {i : Nat} {x : α} (found : ys[i]? = some x)
    (late : xs.length ≤ i) : ∀ y ∈ xs, key y ≠ key x := by
  obtain ⟨t, rfl⟩ := grown
  rw [List.getElem?_append_right late] at found
  rw [List.map_append, List.nodup_append] at nodup
  intro y inside
  exact nodup.2.2 _ (List.mem_map_of_mem inside) _
    (List.mem_map_of_mem (List.mem_of_getElem? found))

/-- An object the new events alone name is introduced by their generation. -/
theorem introduced_new {a b : State} (validA : a.Valid) (validB : b.Valid) {added : List Event}
    {g : Nat} (authority : b.authority = a.authority ++ added)
    (stamps : ∀ e ∈ added, e.generation = g) {l : LogicalRef} (inside : l ∈ logicalRefs b)
    (outside : l ∉ logicalRefs a) : introducedGeneration b l = some g := by
  have root := StartupCongruence.logical_root validB inside
  have notOld : l ∉ a.authority.flatMap Event.roots := fun old =>
    outside (validA.2.2.1.2.2.1.symm.subset old)
  rw [authority, List.flatMap_append] at root
  obtain ⟨e, eIn, lIn⟩ := List.mem_flatMap.mp ((List.mem_append.mp root).resolve_left notOld)
  have quiet : a.authority.find? (fun event => event.roots.contains l) = none := by
    rw [List.find?_eq_none]
    intro e' member hit
    exact notOld (List.mem_flatMap.mpr ⟨e', member, by simpa using hit⟩)
  unfold introducedGeneration
  rw [authority, List.find?_append, quiet, Option.none_or]
  cases found : added.find? (fun event => event.roots.contains l) with
  | none =>
    rw [List.find?_eq_none] at found
    exact absurd (by simpa using lIn) (found e eIn)
  | some e' => simp [stamps e' (List.mem_of_find?_eq_some found)]

variable {a b : State} (validA : a.Valid) (validB : b.Valid) (grows : StartupStep.Grows a b)
  {added : List Event} {g : Nat} (authority : b.authority = a.authority ++ added)
  (stamps : ∀ e ∈ added, e.generation = g)

include validA validB grows authority stamps

theorem requests_new {i : Nat} (late : a.audits.length ≤ i) (inside : i < b.audits.length) :
    ExpectedStreamGeneration b .requests (i + 1) = some g := by
  have found := List.getElem?_eq_getElem inside
  have fresh := fresh_at grows.1 (key := Audit.ordinal)
    (StartupStep.audits_unique (StartupStep.valid_parts validB)) found late
  simp only [ExpectedStreamGeneration, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, found,
    Option.bind_some]
  refine introduced_new validA validB authority stamps ?_ ?_
  · simpa [logicalRefs] using ⟨_, List.mem_of_getElem? found, rfl⟩
  · simpa [logicalRefs] using fresh

theorem answers_new {i : Nat} (late : a.answers.length ≤ i) (inside : i < b.answers.length) :
    ExpectedStreamGeneration b .answers (i + 1) = some g := by
  have found := List.getElem?_eq_getElem inside
  have fresh := fresh_at grows.2.2.2.2.1 (key := fun x : Answer => (x.caller, x.id))
    (StartupStep.valid_parts validB).answers found late
  simp only [ExpectedStreamGeneration, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, found,
    Option.bind_some]
  refine introduced_new validA validB authority stamps ?_ ?_
  · simpa [logicalRefs] using ⟨_, List.mem_of_getElem? found, rfl, rfl⟩
  · simpa [logicalRefs] using fresh

theorem changes_new {i : Nat} (late : a.revisions.length ≤ i) (inside : i < b.revisions.length) :
    ExpectedStreamGeneration b .changes (i + 1) = some g := by
  have found := List.getElem?_eq_getElem inside
  have fresh := fresh_at grows.2.2.1 (key := fun r : Row => LogicalRef.row r.caller r.id r.revision)
    (StartupStep.rows_unique (StartupStep.valid_parts validB)) found late
  simp only [ExpectedStreamGeneration, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, found,
    Option.bind_some]
  refine introduced_new validA validB authority stamps ?_ ?_
  · simpa [logicalRefs] using ⟨_, List.mem_of_getElem? found, rfl, rfl, rfl⟩
  · simpa [logicalRefs] using fresh

end Introduced

open Fvapi.Store FvapiProof.Store.LiveSeal FvapiProof.Store.N4Spine FvapiProof.Store.K2Clean
  FvapiProof.Store.F2History FvapiProof.Store.F2Authority FvapiProof.Store.F2Seal
open FvapiProof.Store.History (Consecutive headBlocks headFacts consecutiveAppend)
open FvapiSpec.StoreModel (toState toAudit toAnswer toRow toLogicalRef)

section Positions

/-- Blocks at consecutive positions stay inside their span. -/
theorem consecutive_within : ∀ (B : List Block) (count : Nat),
    Consecutive count (B.map Block.range) → ∀ b ∈ B, count < b.range.first ∧
      b.range.first + b.range.count ≤ count + ((B.map Block.range).map Range.count).sum + 1
  | [], _, _ => fun _ member => nomatch member
  | head :: rest, count, chain => by
    obtain ⟨firstIs, later⟩ := chain
    intro b member
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | inRest
    · omega
    · have inside := consecutive_within rest _ later b inRest
      omega

/-- Stored blocks hold as many items as their ranges count. -/
theorem items_counted {W : World} {st : Stream} (segmented : Segmented st) :
    ∀ (B : List Block), (∀ b ∈ B, blockStored W st b = true) →
      (B.flatMap (blockItems W)).length = ((B.map Block.range).map Range.count).sum
  | [], _ => rfl
  | b :: rest, stored => by
    obtain ⟨p, found, -, width, -⟩ :=
      (segment_stored_iff segmented).mp (stored b (List.mem_cons_self ..))
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.map_cons, List.sum_cons,
      items_counted segmented rest fun c member => stored c (List.mem_cons_of_mem _ member)]
    simp [blockItems, found, width]

/-- An append whose new positions the appending generation introduces reads back exactly. -/
theorem append_reads_stamped (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {st : Stream}
    (segmented : Segmented st) (streamValid : st.Valid) {s s' : State}
    {W : World} {D D' R : CandidateData} {L L' : Head} {generation : Nat}
    {olds values : List Fvapi.Json.Value}
    (old : historyHead? s W (headValue L) st = some L) (oldItems : headItems W L = olds)
    (grown : ∀ r p, W.records r = some p → R.world.records r = some p)
    (gens : ∀ pos g, expectedStreamGeneration s st pos = some g →
      expectedStreamGeneration s' st pos = some g)
    (fresh : ∀ i, olds.length ≤ i → i < olds.length + values.length →
      expectedStreamGeneration s' st (i + 1) = some generation)
    (ran : Fvapi.Store.appendItems founder hash generation D L values = .ok (D', L'))
    (keeps : Keeps D' R) (nodes : values ≠ [] → HeadStored hash founder R L') :
    historyHead? s' R.world (headValue L') st = some L' ∧
      headItems R.world L' = olds ++ values := by
  refine append_reads_of shape callerValid segmented streamValid old oldItems grown ran keeps
    nodes ?_
  intro added flat valid _ facts stamped items b member
  have oldStored : ∀ b ∈ headBlocks L, blockStored W st b = true :=
    fun b member => (historyHead_blocks old b member).1
  have oldCount := items_counted segmented (headBlocks L) oldStored
  rw [show (headBlocks L).flatMap (blockItems W) = olds from
    (headItems_blocks W L).symm.trans oldItems] at oldCount
  have allCount := items_counted segmented (headBlocks L') fun b member => (facts b member).2.2
  rw [show (headBlocks L').flatMap (blockItems R.world) = olds ++ values from
    (headItems_blocks R.world L').symm.trans items, List.length_append] at allCount
  have chain := (headFacts L' valid).2.2.2.2.1
  rw [flat, List.map_append, consecutiveAppend, Nat.zero_add] at chain
  rw [flat, List.map_append, List.map_append, List.sum_append] at allCount
  have here := facts b member
  rw [flat] at member
  rcases List.mem_append.mp member with oldIn | newIn
  · exact FvapiProof.Store.K2Covered.blockGeneration_mono grown gens
      (historyHead_blocks old b oldIn).2
  · obtain ⟨streamB, kindB, storedB⟩ := here
    obtain ⟨p, found, stamp⟩ := (stamped b newIn).generation
    obtain ⟨p', found', -, -, streamField, -, -⟩ := (segment_stored_iff segmented).mp storedB
    rw [found] at found'
    cases found'
    have within := consecutive_within added _ chain.2 b newIn
    simp only [blockGeneration, streamB, ne_eq, not_true_eq_false, ↓reduceIte, found, kindB,
      streamField, decide_true, Bool.true_and, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, stamp]
    intro offset lt
    have at' := fresh (b.range.first + offset - 1) (by omega) (by omega)
    rwa [show b.range.first + offset - 1 + 1 = b.range.first + offset by omega] at at'

end Positions

section Producers

/-- What a published batch's state is over its base: a grown valid state whose new events all carry
the new generation. -/
structure Published (before state : State) : Prop where
  old : (toState before).Valid
  new : (toState state).Valid
  grows : StartupStep.Grows (toState before) (toState state)
  stamped : ∃ added, (toState state).authority = (toState before).authority ++ added ∧
    ∀ e ∈ added, e.generation = state.generation

theorem Published.gens {before state : State} (published : Published before state) (st : Stream) :
    ∀ pos g, expectedStreamGeneration before st pos = some g →
      expectedStreamGeneration state st pos = some g := by
  intro pos g found
  rw [← FvapiProof.Store.Formats.expected_stream_generation_exact] at found ⊢
  exact WriterCarry.expected_grows published.grows found

theorem prefix_back {α β : Type} {f : α → β} {g : β → α} (back : ∀ x, g (f x) = x)
    {xs ys : List α} (grown : xs.map f <+: ys.map f) : xs <+: ys := by
  have mapped := grown.map g
  simpa [Function.comp_def, back] using mapped

/-- One of the root's stored histories: the production reader returns the cached head (children
included: the next append rebuilds from them), whose items are the given ones. -/
structure StreamStored (root : SealedRoot) (stream : Stream) (head : Head)
    (items : List Fvapi.Json.Value) : Prop where
  read : historyHead? root.state root.data.world (headValue head) stream = some head
  items : headItems root.data.world head = items

/-- One stream's step: the seal's append over a readable history leaves a readable one. -/
theorem stream_step (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {st : Stream}
    (segmented : Segmented st) (streamValid : st.Valid) {before root : SealedRoot} {state : State}
    {initial data : CandidateData} {old head : Head} {olds values : List Fvapi.Json.Value}
    (published : Published before.state state) (stored : StreamStored before st old olds)
    (appended : Appended hash founder state.generation initial data old head values)
    (keepsOld : Keeps before.data root.data) (keepsNew : Keeps data root.data)
    (stateIs : root.state = state)
    (fresh : ∀ i, olds.length ≤ i → i < olds.length + values.length →
      expectedStreamGeneration state st (i + 1) = some state.generation) :
    StreamStored root st head (olds ++ values) := by
  obtain ⟨read, items⟩ := append_reads_stamped shape callerValid segmented streamValid
    stored.read stored.items (fun _ _ found => keeps_records keepsOld found) (published.gens st)
    fresh appended.ran keepsNew
    (fun nonempty => headStored_keeps (appended.nodes nonempty) keepsNew)
  exact ⟨by rw [stateIs]; exact read, items⟩

/-- A stream of references to named objects grows by the new objects' references. -/
theorem references_grow {α : Type} {xs ys : Hist α} (grown : xs.toList <+: ys.toList)
    {name : α → LogicalRef} {A B : AddressMap}
    (agree : ∀ x ∈ xs.toList, B (name x) = A (name x)) :
    (xs.toList.map fun x => refValue (A (name x))) ++
        ((ys.drop xs.length).map fun x => refValue (B (name x))) =
      ys.toList.map fun x => refValue (B (name x)) := by
  obtain ⟨t, whole⟩ := grown
  rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← whole, List.map_append,
    List.drop_left]
  congr 1
  exact List.map_congr_left fun x member => by rw [agree x member]

/-- The root's other three histories read back: the state's own objects, in order. -/
structure StreamsStored (root : SealedRoot) : Prop where
  requests : StreamStored root .requests root.layout.requests
    (root.state.audits.toList.map fun a => refValue (root.data.address (.audit a.ordinal)))
  answers : StreamStored root .answers root.layout.answers
    (root.state.answers.toList.map fun a => refValue (root.data.address (.answer a.caller a.id)))
  changes : StreamStored root .changes root.layout.changes
    (root.state.revisions.toList.map fun r =>
      refValue (root.data.address (.row r.caller r.id r.revision)))

/-- A name the state's own lists hold is an authority root. -/
theorem named_authority {state : State} (valid : (toState state).Valid) {l : LogicalRef}
    (named : toLogicalRef l ∈ FvapiSpec.Store.logicalRefs (toState state)) :
    l ∈ state.authority.flatMap Event.roots := by
  have root := StartupCongruence.logical_root valid named
  simp only [toState, FvapiSpec.StoreModel.chron_eq, List.mem_flatMap, List.mem_map] at root
  obtain ⟨_, ⟨event, eventIn, rfl⟩, rootIn⟩ := root
  simp only [FvapiSpec.StoreModel.toEvent, List.mem_map] at rootIn
  obtain ⟨l', inside, same⟩ := rootIn
  have back : l' = l := by
    simpa using congrArg FvapiSpec.StoreModel.fromLogicalRef same
  subst back
  rw [FvapiProof.Store.Hist.flatMap_eq]
  exact List.mem_flatMap.mpr ⟨event, eventIn, inside⟩

theorem audit_named {state : State} (valid : (toState state).Valid) {a : Audit}
    (member : a ∈ state.audits.toList) :
    .audit a.ordinal ∈ state.authority.flatMap Event.roots :=
  named_authority valid (by
    simpa [FvapiSpec.Store.logicalRefs, toState, toLogicalRef, toAudit] using
      ⟨a, by simpa using member, rfl⟩)

theorem answer_named {state : State} (valid : (toState state).Valid) {a : Answer}
    (member : a ∈ state.answers.toList) :
    .answer a.caller a.id ∈ state.authority.flatMap Event.roots :=
  named_authority valid (by
    simpa [FvapiSpec.Store.logicalRefs, toState, toLogicalRef, toAnswer] using
      ⟨a, by simpa using member, rfl, rfl⟩)

theorem row_named {state : State} (valid : (toState state).Valid) {r : Row}
    (member : r ∈ state.revisions.toList) :
    .row r.caller r.id r.revision ∈ state.authority.flatMap Event.roots :=
  named_authority valid (by
    simpa [FvapiSpec.Store.logicalRefs, toState, toLogicalRef, toRow] using
      ⟨r, by simpa using member, rfl, rfl, rfl⟩)

/-- The seal step of the three histories. -/
theorem seal_streams (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (spine : SpineInv hash before) (stored : StreamsStored before)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (bound : ∀ l ∈ before.state.authority.flatMap Event.roots, BoundIn before.data l)
    (published : Published before.state state)
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    StreamsStored root := by
  obtain ⟨d1, d2, d3, d4, dPre, a1, a2, a3, a4, last, put, stateIs⟩ :=
    sealBatchChunks_streams shape callerValid spine keeps sealed
  have address := sealBatchChunks_address sealed
  have k4 : Keeps d4 root.data := keeps_trans last (putRecord_keeps put)
  have k3 : Keeps d3 root.data := keeps_trans a4.keeps k4
  have k2 : Keeps d2 root.data := keeps_trans a3.keeps k3
  have kOld : Keeps before.data root.data :=
    keeps_trans keeps (keeps_trans a1.keeps (keeps_trans a2.keeps k2))
  have b1 : d1.address = candidate.address := a1.bindings
  have b2 : d2.address = candidate.address := a2.bindings.trans b1
  have b3 : d3.address = candidate.address := a3.bindings.trans b2
  have agree : ∀ l ∈ before.state.authority.flatMap Event.roots,
      candidate.address l = before.data.address l := fun l named =>
    address_keeps logical (bound l named)
  obtain ⟨added, authority, stamps⟩ := published.stamped
  have counted : ∀ {α : Type} {xs ys : Hist α}, xs.toList <+: ys.toList →
      xs.toList.length + (ys.drop xs.length).length = ys.toList.length := by
    intro α xs ys grown
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, List.length_drop]
    have := grown.length_le
    omega
  have audits : before.state.audits.toList <+: state.audits.toList :=
    prefix_back (g := FvapiSpec.StoreModel.fromAudit) (fun _ => by simp)
      (show before.state.audits.toList.map toAudit <+: state.audits.toList.map toAudit from
        published.grows.1)
  have answers : before.state.answers.toList <+: state.answers.toList :=
    prefix_back (g := FvapiSpec.StoreModel.fromAnswer) (fun _ => by simp)
      (show before.state.answers.toList.map toAnswer <+: state.answers.toList.map toAnswer from
        published.grows.2.2.2.2.1)
  have rows : before.state.revisions.toList <+: state.revisions.toList :=
    prefix_back (g := FvapiSpec.StoreModel.fromRow) (fun _ => by simp)
      (show before.state.revisions.toList.map toRow <+: state.revisions.toList.map toRow from
        published.grows.2.2.1)
  constructor
  · have step := stream_step shape callerValid (st := .requests) trivial trivial published
      stored.requests a2 kOld k2 stateIs (fun i late inside => by
        simp only [List.length_map] at late inside
        rw [counted audits] at inside
        rw [← FvapiProof.Store.Formats.expected_stream_generation_exact]
        exact requests_new published.old published.new published.grows authority stamps
          (by simpa [toState] using late) (by simpa [toState] using inside))
    rw [b1, references_grow (name := fun a : Audit => .audit a.ordinal) audits
      (fun a member => agree _ (audit_named published.old member))] at step
    rw [stateIs, address]
    exact step
  · have step := stream_step shape callerValid (st := .answers) trivial trivial published
      stored.answers a3 kOld k3 stateIs (fun i late inside => by
        simp only [List.length_map] at late inside
        rw [counted answers] at inside
        rw [← FvapiProof.Store.Formats.expected_stream_generation_exact]
        exact answers_new published.old published.new published.grows authority stamps
          (by simpa [toState] using late) (by simpa [toState] using inside))
    rw [b2, references_grow (name := fun a : Answer => .answer a.caller a.id) answers
      (fun a member => agree _ (answer_named published.old member))] at step
    rw [stateIs, address]
    exact step
  · have step := stream_step shape callerValid (st := .changes) trivial trivial published
      stored.changes a4 kOld k4 stateIs (fun i late inside => by
        simp only [List.length_map] at late inside
        rw [counted rows] at inside
        rw [← FvapiProof.Store.Formats.expected_stream_generation_exact]
        exact changes_new published.old published.new published.grows authority stamps
          (by simpa [toState] using late) (by simpa [toState] using inside))
    rw [b3, references_grow (name := fun r : Row => .row r.caller r.id r.revision) rows
      (fun r member => agree _ (row_named published.old member))] at step
    rw [stateIs, address]
    exact step

/-- Genesis: three empty histories. -/
theorem genesis_streams {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder hash store now = .ok root) : StreamsStored root := by
  unfold sealGenesisLive at sealed
  obtain ⟨stateIs, layoutIs, -, -, -⟩ := finishLive_spec sealed
  have empty : ∀ (st : Stream), st.Valid →
      historyHead? root.state root.data.world (headValue ⟨st, 0, 0, none⟩) st =
        some ⟨st, 0, 0, none⟩ := fun st valid =>
    historyHead_empty (h := ⟨st, 0, 0, none⟩) ⟨valid, Or.inl ⟨rfl, rfl, rfl⟩⟩ rfl
  constructor <;> rw [layoutIs, stateIs] <;> constructor
  all_goals first
    | exact empty _ trivial
    | simp [headItems]

end Producers

#print axioms append_reads_stamped
#print axioms seal_streams
#print axioms genesis_streams

end FvapiProof.Store.WriterStreams
