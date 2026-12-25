import FvapiProof.Store.LivePin

open private Fvapi.Store.emitBoundPage from Fvapi.Store.Read

/-! Store walks SW-K2, pins + cursors (contract K6: "pins and cursors retain neither" the current
projection nor dirty state; "clear the new fields in both pin/cursor roots"): every pin and bound
collection of a read state holds a root without the writer-only fields (SW-K2 index sidecars +
size cache, SW-N6a gen/row indexes, SW-N4 written flags, SW-A3 attempt positions, section A point
sidecars), kept by every
read-state transition `LivePin.ChargeExact` covers. -/
namespace FvapiProof.Store.K2Pins

open Fvapi.Store FvapiProof.Store.LivePin

/-- A read root without writer-only state. -/
def WriterFree (root : SealedRoot) : Prop :=
  root.chunks = {} ∧ root.gens = {} ∧ root.rows = {} ∧ root.written = {} ∧ root.sizes = {} ∧
    root.positions = {} ∧ root.points = {} ∧ root.basisIdx = {}

/-- Every pin and bound collection holds a writer-free root. -/
def ReadsFree (reads : ReadState) : Prop :=
  (∀ pin ∈ reads.pins, WriterFree pin.root) ∧ ∀ bound ∈ reads.collections, WriterFree bound.root

theorem readsFree_empty : ReadsFree {} :=
  ⟨fun _ inside => (by cases inside), fun _ inside => (by cases inside)⟩

/-- A pin `bindPin` installs is writer-free. -/
theorem readsFree_bindPin {limits : Limits} {reads after : ReadState} {instanceId id : String}
    {root : SealedRoot} (free : ReadsFree reads)
    (installed : bindPin limits reads instanceId id root = .ok after) : ReadsFree after := by
  unfold bindPin at installed
  by_cases guard : ¬ Hex 32 id ∨ id ∈ reads.released ∨ reads.pins.any (fun pin => pin.id == id)
  · simp only [guard, ↓reduceIte] at installed
    simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at installed
  simp only [guard, ↓reduceIte] at installed
  split at installed
  · simp [throw, throwThe, MonadExceptOf.throw] at installed
  · simp only [pure, Except.pure, Except.ok.injEq] at installed
    subst installed
    refine ⟨fun p inside => ?_, free.2⟩
    rcases List.mem_append.mp inside with old | new
    · exact free.1 p old
    · rw [List.mem_singleton.mp new]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem readsFree_emit {limits : Limits} {reads after : ReadState} {bound : BoundCollection}
    {position limit budget now : Nat} {entropy rest : List Entropy} {value : Fvapi.Json.Value}
    (free : ReadsFree reads)
    (emitted : Fvapi.Store.emitBoundPage limits reads bound position limit budget now entropy =
      .ok (after, value, rest))
    (boundFree : WriterFree bound.root) : ReadsFree after := by
  obtain ⟨pins, collections⟩ := emitBoundPage_shape emitted
  refine ⟨fun pin inside => free.1 pin (pins ▸ inside), fun b inside => ?_⟩
  rcases collections b inside with old | rfl
  · exact free.2 b old
  · exact boundFree

theorem readsFree_releasePin {reads after : ReadState} {id : String} (free : ReadsFree reads)
    (released : releasePin reads id = .ok after) : ReadsFree after := by
  unfold releasePin at released
  cases located : readPin reads id with
  | error failure => simp [located, bind, Except.bind] at released
  | ok pin =>
    simp only [located, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at released
    subst released
    exact ⟨fun p inside => free.1 p (List.mem_filter.mp inside).1, free.2⟩

theorem readsFree_expire {reads : ReadState} (free : ReadsFree reads) (now : Nat) :
    ReadsFree (reads.expire now) :=
  ⟨free.1, fun b inside => free.2 b (List.mem_filter.mp inside).1⟩

/-- A pin a free read state hands out is writer-free. -/
theorem readPin_free {reads : ReadState} {id : String} {pin : ReadPin} (free : ReadsFree reads)
    (found : readPin reads id = .ok pin) : WriterFree pin.root :=
  free.1 pin (readPin_mem found)

/-- A first page binds its collection to the pin's root. -/
theorem readsFree_firstPageTrace {limits : Limits} {reads after : ReadState} {pin : ReadPin}
    {data : CandidateData} {caller collection : String} {filter : Fvapi.Json.Value}
    {owner : Option BlobRef} {position limit budget now : Nat} {entropy rest : List Entropy}
    {value : Fvapi.Json.Value} (free : ReadsFree reads) (pinFree : WriterFree pin.root)
    (paged : firstPageTrace limits reads pin data caller collection filter owner position limit
      budget now entropy = .ok (after, value, rest)) :
    ReadsFree after := by
  simp only [firstPageTrace] at paged
  obtain ⟨list, -, paged⟩ := FvapiProof.Store.StartupSound.bind_ok.mp paged
  try dsimp only at paged
  cases purpose : purposeOfCollection collection with
  | none =>
    simp only [purpose] at paged
    split at paged
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at paged
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at paged
      obtain ⟨rfl, -, -⟩ := paged
      exact free
  | some kind =>
    simp only [purpose] at paged
    split at paged
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at paged
    cases counted : counter reads.lastCollection 1 with
    | error failure =>
      simp only [counted] at paged
      cases paged
    | ok collectionId =>
      simp only [counted] at paged
      obtain ⟨_, _, paged⟩ := FvapiProof.Store.StartupSound.bind_ok.mp paged
      obtain ⟨triple, emitted, paged⟩ := FvapiProof.Store.StartupSound.bind_ok.mp paged
      obtain ⟨emittedReads, emittedValue, emittedRest⟩ := triple
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at paged
      obtain ⟨rfl, -, -⟩ := paged
      have kept := readsFree_emit free emitted pinFree
      exact ⟨kept.1, kept.2⟩

/-- A continued page reuses a bound collection the state already holds. -/
theorem readsFree_continuePageTrace {limits : Limits} {reads after : ReadState}
    {instanceId handle caller collection : String} {filter : Fvapi.Json.Value}
    {pin : Option String} {limit budget now : Nat} {entropy rest : List Entropy}
    {value : Fvapi.Json.Value} (free : ReadsFree reads)
    (paged : continuePageTrace limits reads instanceId handle caller collection filter pin limit
      budget now entropy = .ok (after, value, rest)) :
    ReadsFree after := by
  simp only [continuePageTrace] at paged
  cases purpose : purposeOfCollection collection with
  | none => simp [purpose, throw, throwThe, MonadExceptOf.throw] at paged
  | some kind =>
    simp only [purpose] at paged
    cases foundAt : reads.cursors.find? (fun cursor => cursor.handle == handle) with
    | none => simp [foundAt, throw, throwThe, MonadExceptOf.throw] at paged
    | some found =>
      simp only [foundAt] at paged
      cases located : reads.collections.find? (fun bound =>
          bound.context.collectionId == found.context.collectionId) with
      | none => simp [located, throw, throwThe, MonadExceptOf.throw] at paged
      | some bound =>
        simp only [located] at paged
        split at paged
        · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at paged
        try dsimp only at paged
        split at paged
        · simp [throw, throwThe, MonadExceptOf.throw] at paged
        exact readsFree_emit free paged (free.2 bound (List.mem_of_find?_eq_some located))

theorem readsFree_ofTrace
    {trace : Except PageFailure (ReadState × Fvapi.Json.Value × List Entropy)}
    {after : ReadState} {value : Fvapi.Json.Value} {rest : List Entropy}
    (kept : ∀ reads value remaining, trace = .ok (reads, value, remaining) → ReadsFree reads)
    (ran : FvapiProof.Store.ModelCursorDemand.ofTrace trace = (.ok (after, value), rest)) :
    ReadsFree after := by
  cases trace with
  | error failure => cases ran
  | ok triple =>
    obtain ⟨reads, result, remaining⟩ := triple
    simp only [FvapiProof.Store.ModelCursorDemand.ofTrace, Prod.mk.injEq, Except.ok.injEq] at ran
    obtain ⟨⟨rfl, -⟩, -⟩ := ran
    exact kept _ _ _ rfl

/-- The demand first page (`DevRuntime`'s model reads) = its trace over the realized tape. -/
theorem readsFree_firstPageDemand {limits : Limits} {reads after : ReadState} {pin : ReadPin}
    {data : CandidateData} {caller collection : String} {filter : Fvapi.Json.Value}
    {owner : Option BlobRef} {position limit budget now : Nat} {tape rest : List Entropy}
    {value : Fvapi.Json.Value} (free : ReadsFree reads) (pinFree : WriterFree pin.root)
    (ran : (firstPageDemand limits reads pin data caller collection filter owner position limit
      budget now).run tape = (.ok (after, value), rest)) :
    ReadsFree after := by
  rw [FvapiProof.Store.ModelCursorDemand.firstPageDemand_run] at ran
  exact readsFree_ofTrace (fun _ _ _ paged => readsFree_firstPageTrace free pinFree paged) ran

theorem readsFree_continuePageDemand {limits : Limits} {reads after : ReadState}
    {instanceId handle caller collection : String} {filter : Fvapi.Json.Value}
    {pin : Option String} {limit budget now : Nat} {tape rest : List Entropy}
    {value : Fvapi.Json.Value} (free : ReadsFree reads)
    (ran : (continuePageDemand limits reads instanceId handle caller collection filter pin limit
      budget now).run tape = (.ok (after, value), rest)) :
    ReadsFree after := by
  rw [FvapiProof.Store.ModelCursorDemand.continuePageDemand_run] at ran
  exact readsFree_ofTrace (fun _ _ _ paged => readsFree_continuePageTrace free paged) ran

#print axioms readsFree_bindPin
#print axioms readsFree_firstPageDemand
#print axioms readsFree_continuePageDemand

end FvapiProof.Store.K2Pins
