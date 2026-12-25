import FvapiProof.Store.LiveUse
import FvapiProof.Store.ModelCursorDemand
import Fvapi.Store.Read

open private Fvapi.Store.objectCompare Fvapi.Store.objectAddress Fvapi.Store.CandidateData.objects
  from Fvapi.Store.Candidates
open private Fvapi.Store.viewCharge Fvapi.Store.emitBoundPage Fvapi.Store.cursorPageValue
  from Fvapi.Store.Read

/-! Store walks SW-K1 pins: the frozen read side (d5e6fa2) restated as reference definitions over
the frozen closure reads `frozenReads` (a frozen root's `selected`). Under `LiveExact`: the
installed pin serves every lookup of the frozen pin (`observe`, objects, typed `World`, `holds`,
totals) and `bindPin` = the frozen bind's decision; every pin + bound collection a `ReadState`
holds carries the frozen per-page charge of its root (`ChargeExact`), kept by every read
transition, and under it the shipped page emitter = the frozen one. -/
namespace FvapiProof.Store.LivePin

open Fvapi.Store FvapiProof.Store.LiveUse FvapiProof.Store.LiveExact
  FvapiProof.Store.LiveClosure

private instance : Ord (Bool × String) := lexOrd

private theorem object_compare_pair (first second : Bool × String) :
    Fvapi.Store.objectCompare first second = compare first second := by
  obtain ⟨first, a⟩ := first
  obtain ⟨second, b⟩ := second
  cases first <;> cases second <;> rfl

private instance : Std.TransCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => object_compare_pair first second
  rw [same]
  infer_instance

private instance : Std.LawfulEqCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => object_compare_pair first second
  rw [same]
  infer_instance

/-! ### Lookups determined by observations -/

theorem get_of_observe {first second : CandidateData} (same : first.observe = second.observe)
    (address : Bool × String) :
    (Fvapi.Store.CandidateData.objects first).get? address =
      (Fvapi.Store.CandidateData.objects second).get? address := by
  have point := congrFun same (keyAt address)
  unfold CandidateData.observe at point
  rw [address_keyAt] at point
  cases one : (Fvapi.Store.CandidateData.objects first).get? address <;>
    cases two : (Fvapi.Store.CandidateData.objects second).get? address <;>
    simp_all

theorem world_of_observe {first second : CandidateData} (same : first.observe = second.observe) :
    first.world = second.world := by
  unfold CandidateData.world
  simp only [get_of_observe same]

theorem holds_of_observe {first second : CandidateData} (same : first.observe = second.observe) :
    first.holds = second.holds := by
  funext key
  unfold CandidateData.holds
  simp only [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?,
    get_of_observe same]

theorem foldl_bytes (pairs : List ((Bool × String) × Bytes)) (start : Nat) :
    pairs.foldl (fun count pair => count + pair.2.length) start =
      start + (pairs.map fun pair => pair.2.length).sum := by
  induction pairs generalizing start with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem toList_perm {first second : CandidateData}
    (same : ∀ address, (Fvapi.Store.CandidateData.objects first).get? address =
      (Fvapi.Store.CandidateData.objects second).get? address) :
    (Fvapi.Store.CandidateData.objects first).toList.Perm
      (Fvapi.Store.CandidateData.objects second).toList := by
  have distinct : ∀ data : CandidateData,
      (Fvapi.Store.CandidateData.objects data).toList.Nodup := fun data =>
    (Std.TreeMap.distinct_keys_toList).imp fun {a b} different equal =>
      different (by rw [equal]; exact Std.LawfulEqCmp.compare_eq_iff_eq.mpr rfl)
  apply (List.perm_ext_iff_of_nodup (distinct first) (distinct second)).mpr
  intro pair
  obtain ⟨address, bytes⟩ := pair
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.mem_toList_iff_getElem?_eq_some,
    ← Std.TreeMap.get?_eq_getElem?, ← Std.TreeMap.get?_eq_getElem?, same]

/-- Equal object lookups ⇒ equal byte + object totals (no tree-shape equality needed). -/
theorem totals_of_get {first second : CandidateData}
    (same : ∀ address, (Fvapi.Store.CandidateData.objects first).get? address =
      (Fvapi.Store.CandidateData.objects second).get? address) :
    first.byteCount = second.byteCount ∧ first.objectCount = second.objectCount := by
  have perm := toList_perm same
  constructor
  · unfold CandidateData.byteCount
    rw [Std.TreeMap.foldl_eq_foldl_toList, Std.TreeMap.foldl_eq_foldl_toList]
    rw [foldl_bytes, foldl_bytes, (perm.map _).sum_nat]
  · unfold CandidateData.objectCount
    rw [← Std.TreeMap.length_toList, ← Std.TreeMap.length_toList, perm.length_eq]

theorem restrict_holds (data : CandidateData) (selected : List ObjectKey)
    (held : ∀ key ∈ selected, ∃ bytes, data.observe key = .bytes bytes) (key : ObjectKey) :
    (data.restrict selected).holds key = selected.contains key := by
  unfold CandidateData.holds
  rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?, restrict_get]
  by_cases inside : key ∈ selected
  · obtain ⟨bytes, observed⟩ := held key inside
    unfold CandidateData.observe at observed
    cases found : (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress key) with
    | none => rw [found] at observed; cases observed
    | some value => simp [inside]
  · simp [inside]

/-! ### Frozen references (d5e6fa2) -/

/-- A root's frozen closure reads: the visit from its reference over its own data (d5e6fa2: a
sealed root's `selected`). -/
def frozenReads (hash : Hash) (root : SealedRoot) : List ObjectKey :=
  (visitList hash root.data.observe [] [.record root.reference]).2

/-- d5e6fa2 `retainedViewBytes`: the per-page cursor charge recomputed from a root. -/
def retainedViewBytesFrozen (root : SealedRoot) : Nat :=
  Fvapi.Store.viewCharge root root.data.byteCount root.data.objectCount

/-- The installed pin's root (`bindPin`). -/
def pinRoot (root : SealedRoot) : SealedRoot :=
  { root with
    data := root.data.over root.live.backing
    frozenSelected := []
    live := {}
    fresh := []
    gens := {}
    rows := {}
    written := {}
    chunks := {}
    sizes := {}
    positions := {}
    points := {}
    basisIdx := {} }

/-- d5e6fa2's pin root: the root restricted to its selected list. -/
def frozenPinRoot (root : SealedRoot) (selected : List ObjectKey) : SealedRoot :=
  { root with
    data := root.data.restrict selected
    frozenSelected := selected }

/-- d5e6fa2 `bindPin`, its `root.selected` = `selected`. -/
def bindPinFrozen (limits : Limits) (reads : ReadState) (instanceId id : String)
    (root : SealedRoot) (selected : List ObjectKey) : Except RuntimeError ReadState := do
  if ¬ Hex 32 id ∨ id ∈ reads.released ∨ reads.pins.any (fun pin => pin.id == id) then
    throw (.semantic .invalid)
  let (selectedBytes, selectedObjects) := root.data.selectedSize selected
  let bytes := Fvapi.Store.viewCharge root selectedBytes selectedObjects
  match reserve limits reads.usage { pinnedBytes := bytes } with
  | .error resource => throw (.busy (resourceName resource))
  | .ok _ =>
    return { reads with
      pins := reads.pins ++ [⟨id, instanceId, frozenPinRoot root selected, bytes⟩] }

/-- d5e6fa2 `readSelectedObject`: list membership in the pin root's selected list. -/
def readSelectedObjectFrozen (pin : ReadPin) (reference : ObjectRef) :
    Except RuntimeError Bytes := do
  (selectedReadPermission pin.root.frozenSelected reference).mapError RuntimeError.ofDecision
  let source := pin.root.data.observe (objectKey reference)
  let _ ← (readObject sha256 reference source).mapError RuntimeError.object
  match source with
  | .bytes bytes => return bytes
  | _ => throw (.object (.corrupt .node))

/-- d5e6fa2 `emitBoundPage`: the cursor's pinned charge = `retainedViewBytes bound.root`. -/
def emitBoundPageFrozen (limits : Limits) (reads : ReadState) (bound : BoundCollection)
    (position limit budget now : Nat) (entropy : List Entropy) :
    Except PageFailure (ReadState × Fvapi.Json.Value × List Entropy) := do
  if limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ maxNumber < budget ∨
      bound.items.length < position then throw ⟨.semantic .invalid, entropy⟩
  let selected := page bound.items position limit budget (fun items more =>
    (Fvapi.Json.print (Fvapi.Store.cursorPageValue bound position items
      (if more then some (String.ofList (List.replicate 32 '0')) else none))).size)
  match selected.next with
  | none => return (reads, Fvapi.Store.cursorPageValue bound position selected.items none, entropy)
  | some next =>
    if ¬ bound.context.Valid then throw ⟨.semantic .invalid, entropy⟩
    if maxNumber < now + limits.cursorLifetime then
      throw ⟨.semantic (.overflow "cursor_expiry"), entropy⟩
    let retained := 512 + (Fvapi.Json.print bound.context.filters).size +
      (Fvapi.Json.print (.arr bound.items)).size
    let pinned := retainedViewBytesFrozen bound.root
    let add : Usage := { cursorCount := 1, cursorBytes := retained, pinnedBytes := pinned }
    match reserve limits reads.usage add with
    | .error resource => throw ⟨.busy (resourceName resource), entropy⟩
    | .ok _ => pure ()
    let (allocation, remaining) := allocateCursorTrace limits reads.cursors now bound.context
      next retained pinned entropy
    let cursor ← allocation.mapError fun error => PageFailure.mk (pinError error) remaining
    let cursors ← (installCursor reads.cursors cursor).mapError fun error =>
      PageFailure.mk (pinError error) remaining
    let collections := if reads.collections.any (fun previous =>
        previous.context.collectionId == bound.context.collectionId) then reads.collections
      else reads.collections ++ [bound]
    return ({ reads with cursors, collections },
      Fvapi.Store.cursorPageValue bound position selected.items (some cursor.handle), remaining)

/-! ### The installed pin = the frozen pin -/

theorem exact_reads {hash : Hash} {root : SealedRoot}
    (exact : LiveExact hash root.data.observe root.live root.reference) :
    ∃ keys, Exact hash root.data.observe root.live (objectKey (.record root.reference)) keys ∧
      (∀ key, key ∈ keys ↔ key ∈ frozenReads hash root) ∧ (frozenReads hash root).Nodup ∧
      ∀ key ∈ frozenReads hash root, ∃ bytes, root.data.observe key = .bytes bytes := by
  obtain ⟨final, reads, keys, visited, same, E⟩ := exact
  have readsEq : frozenReads hash root = reads := by
    unfold frozenReads
    rw [visited]
  rw [readsEq]
  refine ⟨keys, E, same, visit_reads_nodup visited, fun key inside => ?_⟩
  obtain ⟨entry, found⟩ := (E.support key).mpr ((same key).mpr inside)
  obtain ⟨-, bytes, -, observed, -⟩ := E.entry key entry found
  exact ⟨bytes, observed⟩

section Pin

variable {hash : Hash} {root : SealedRoot}
  (exact : LiveExact hash root.data.observe root.live root.reference)
include exact

theorem pin_observe_frozen :
    (root.data.over root.live.backing).observe =
      (root.data.restrict (frozenReads hash root)).observe := by
  obtain ⟨keys, E, same, -, -⟩ := exact_reads exact
  exact pin_observe E.backing same

/-- No unrestricted backing: the pin's map holds exactly the frozen pin's objects. -/
theorem pin_get (address : Bool × String) :
    (Fvapi.Store.CandidateData.objects (root.data.over root.live.backing)).get? address =
      (Fvapi.Store.CandidateData.objects (root.data.restrict (frozenReads hash root))).get?
        address :=
  get_of_observe (pin_observe_frozen exact) address

theorem pin_world :
    (root.data.over root.live.backing).world =
      (root.data.restrict (frozenReads hash root)).world :=
  world_of_observe (pin_observe_frozen exact)

theorem pin_holds :
    (root.data.over root.live.backing).holds = (frozenReads hash root).contains := by
  obtain ⟨-, -, -, -, held⟩ := exact_reads exact
  rw [holds_of_observe (pin_observe_frozen exact)]
  funext key
  exact restrict_holds _ _ held key

/-- The pin's charge = the frozen per-page charge of the installed root = that of the frozen
pin's root; the live totals = the frozen `selectedSize`. -/
theorem pin_charge :
    Fvapi.Store.viewCharge root root.live.bytes root.live.objects =
        retainedViewBytesFrozen (pinRoot root) ∧
      Fvapi.Store.viewCharge root root.live.bytes root.live.objects =
        retainedViewBytesFrozen (frozenPinRoot root (frozenReads hash root)) ∧
      root.data.selectedSize (frozenReads hash root) = (root.live.bytes, root.live.objects) := by
  obtain ⟨keys, E, same, unique, held⟩ := exact_reads exact
  have live := pin_totals E unique same
  have restricted := restrict_totals root.data _ unique held
  have backing := totals_of_get (pin_get exact)
  have pair := live.trans restricted.symm
  simp only [Prod.mk.injEq] at pair
  refine ⟨?_, ?_, live.symm⟩
  · unfold retainedViewBytesFrozen pinRoot Fvapi.Store.viewCharge
    dsimp only
    rw [backing.1, backing.2, pair.1, pair.2]
  · unfold retainedViewBytesFrozen frozenPinRoot Fvapi.Store.viewCharge
    dsimp only
    rw [pair.1, pair.2]

/-- `bindPin` = the frozen bind: the same decision and error; on success the frozen state with
the installed pin in place of the frozen one, at the same charge. -/
theorem bindPin_frozen {limits : Limits} {reads : ReadState} {instanceId id : String} :
    bindPin limits reads instanceId id root =
      (bindPinFrozen limits reads instanceId id root (frozenReads hash root)).map fun _ =>
        { reads with pins := reads.pins ++
          [⟨id, instanceId, pinRoot root, retainedViewBytesFrozen (pinRoot root)⟩] } := by
  obtain ⟨charge, -, totals⟩ := pin_charge exact
  unfold bindPin bindPinFrozen
  rw [totals]
  by_cases guard : ¬ Hex 32 id ∨ id ∈ reads.released ∨ reads.pins.any (fun pin => pin.id == id)
  · simp only [guard, ↓reduceIte]
    rfl
  · simp only [guard, ↓reduceIte]
    rw [charge]
    cases reserve limits reads.usage { pinnedBytes := retainedViewBytesFrozen (pinRoot root) } with
    | error resource => rfl
    | ok used => rfl

theorem readSelectedObject_frozen (id instanceId : String) (bytes frozenBytes : Nat)
    (reference : ObjectRef) :
    readSelectedObject ⟨id, instanceId, pinRoot root, bytes⟩ reference =
      readSelectedObjectFrozen
        ⟨id, instanceId, frozenPinRoot root (frozenReads hash root), frozenBytes⟩ reference := by
  unfold readSelectedObject readSelectedObjectFrozen pinRoot frozenPinRoot
  dsimp only
  rw [pin_holds exact, selectedReadPermissionBy_eq, pin_observe_frozen exact]
  rfl

end Pin

/-! ### Cursor charges -/

/-- Every pin + bound collection carries the frozen per-page charge of its root: d5e6fa2
recomputed `retainedViewBytes bound.root` per page; a shipped bound stores its pin's charge. -/
def ChargeExact (reads : ReadState) : Prop :=
  (∀ pin ∈ reads.pins, pin.bytes = retainedViewBytesFrozen pin.root) ∧
    ∀ bound ∈ reads.collections, bound.pinned = retainedViewBytesFrozen bound.root

theorem chargeExact_empty : ChargeExact {} :=
  ⟨fun _ inside => (by cases inside), fun _ inside => (by cases inside)⟩

/-- Under its charge invariant the shipped emitter = the frozen one. -/
theorem emitBoundPage_frozen {limits : Limits} {reads : ReadState} {bound : BoundCollection}
    {position limit budget now : Nat} {entropy : List Entropy}
    (charge : bound.pinned = retainedViewBytesFrozen bound.root) :
    Fvapi.Store.emitBoundPage limits reads bound position limit budget now entropy =
      emitBoundPageFrozen limits reads bound position limit budget now entropy := by
  unfold Fvapi.Store.emitBoundPage emitBoundPageFrozen
  rw [charge]
  all_goals rfl

theorem emitBoundPage_shape {limits : Limits} {reads after : ReadState} {bound : BoundCollection}
    {position limit budget now : Nat} {entropy rest : List Entropy} {value : Fvapi.Json.Value}
    (emitted : Fvapi.Store.emitBoundPage limits reads bound position limit budget now entropy =
      .ok (after, value, rest)) :
    after.pins = reads.pins ∧ ∀ b ∈ after.collections, b ∈ reads.collections ∨ b = bound := by
  simp only [Fvapi.Store.emitBoundPage] at emitted
  by_cases g : limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ maxNumber < budget ∨
      bound.items.length < position
  · simp [g, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  simp only [g, ↓reduceIte] at emitted
  generalize 512 + (Fvapi.Json.print bound.context.filters).size +
    (Fvapi.Json.print (Fvapi.Json.Value.arr bound.items)).size = retained at emitted
  generalize bound.pinned = pinned at emitted
  split at emitted
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at emitted
    obtain ⟨rfl, -, -⟩ := emitted
    exact ⟨rfl, fun b inside => .inl inside⟩
  rename_i next _
  by_cases valid : bound.context.Valid
  case neg =>
    simp [valid, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  simp only [valid, not_true_eq_false, ↓reduceIte] at emitted
  by_cases expiry : maxNumber < now + limits.cursorLifetime
  · simp [expiry, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  simp only [expiry, ↓reduceIte] at emitted
  cases reserved : reserve limits reads.usage
      { cursorCount := 1, cursorBytes := retained, pinnedBytes := pinned } with
  | error resource =>
    simp [reserved, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  | ok used =>
    simp only [reserved] at emitted
    generalize allocateCursorTrace limits reads.cursors now bound.context next retained pinned
      entropy = out at emitted
    obtain ⟨allocation, remaining⟩ := out
    cases allocation with
    | error failure => simp [Except.mapError, Bind.bind, Except.bind] at emitted
    | ok cursor =>
      cases installed : installCursor reads.cursors cursor with
      | error failure =>
        simp [installed, Except.mapError, Bind.bind, Except.bind] at emitted
      | ok cursors =>
        simp only [installed, Except.mapError, Bind.bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at emitted
        obtain ⟨rfl, -, -⟩ := emitted
        refine ⟨rfl, fun b inside => ?_⟩
        dsimp only at inside
        split at inside
        · exact .inl inside
        · rcases List.mem_append.mp inside with old | new
          · exact .inl old
          · exact .inr (List.mem_singleton.mp new)

theorem chargeExact_emit {limits : Limits} {reads after : ReadState} {bound : BoundCollection}
    {position limit budget now : Nat} {entropy rest : List Entropy} {value : Fvapi.Json.Value}
    (charged : ChargeExact reads)
    (emitted : Fvapi.Store.emitBoundPage limits reads bound position limit budget now entropy =
      .ok (after, value, rest))
    (charge : bound.pinned = retainedViewBytesFrozen bound.root) :
    ChargeExact after := by
  obtain ⟨pins, collections⟩ := emitBoundPage_shape emitted
  refine ⟨fun pin inside => charged.1 pin (pins ▸ inside), fun b inside => ?_⟩
  rcases collections b inside with old | rfl
  · exact charged.2 b old
  · exact charge

theorem readPin_mem {reads : ReadState} {id : String} {pin : ReadPin}
    (found : readPin reads id = .ok pin) : pin ∈ reads.pins := by
  unfold readPin at found
  by_cases closed : id ∈ reads.released
  · simp [closed] at found
  simp only [closed, ↓reduceIte] at found
  cases located : reads.pins.find? (fun pin => pin.id == id) with
  | none => simp [located] at found
  | some candidate =>
    simp only [located, Except.ok.injEq] at found
    subst found
    exact List.mem_of_find?_eq_some located

theorem chargeExact_releasePin {reads after : ReadState} {id : String}
    (charged : ChargeExact reads) (released : releasePin reads id = .ok after) :
    ChargeExact after := by
  unfold releasePin at released
  cases located : readPin reads id with
  | error failure => simp [located, bind, Except.bind] at released
  | ok pin =>
    simp only [located, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at released
    subst released
    exact ⟨fun p inside => charged.1 p (List.mem_filter.mp inside).1, charged.2⟩

theorem chargeExact_expire {reads : ReadState} (charged : ChargeExact reads) (now : Nat) :
    ChargeExact (reads.expire now) :=
  ⟨charged.1, fun b inside => charged.2 b (List.mem_filter.mp inside).1⟩

theorem chargeExact_bindPin {hash : Hash} {root : SealedRoot} {limits : Limits}
    {reads after : ReadState} {instanceId id : String}
    (exact : LiveExact hash root.data.observe root.live root.reference)
    (charged : ChargeExact reads)
    (installed : bindPin limits reads instanceId id root = .ok after) :
    ChargeExact after := by
  rw [bindPin_frozen exact] at installed
  cases frozen : bindPinFrozen limits reads instanceId id root (frozenReads hash root) with
  | error failure => simp [frozen, Except.map] at installed
  | ok state =>
    simp only [frozen, Except.map, Except.ok.injEq] at installed
    subst installed
    refine ⟨fun p inside => ?_, charged.2⟩
    rcases List.mem_append.mp inside with old | new
    · exact charged.1 p old
    · rw [List.mem_singleton.mp new]

/-- A first page binds its collection to the pin it reads: the stored charge = the pin's. -/
theorem chargeExact_firstPageTrace {limits : Limits} {reads after : ReadState} {pin : ReadPin}
    {data : CandidateData} {caller collection : String} {filter : Fvapi.Json.Value}
    {owner : Option BlobRef} {position limit budget now : Nat} {entropy rest : List Entropy}
    {value : Fvapi.Json.Value} (charged : ChargeExact reads)
    (pinCharge : pin.bytes = retainedViewBytesFrozen pin.root)
    (paged : firstPageTrace limits reads pin data caller collection filter owner position limit
      budget now entropy = .ok (after, value, rest)) :
    ChargeExact after := by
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
      exact charged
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
      have kept := chargeExact_emit charged emitted pinCharge
      exact ⟨kept.1, kept.2⟩

/-- A continued page reuses a bound collection the state already holds. -/
theorem chargeExact_continuePageTrace {limits : Limits} {reads after : ReadState}
    {instanceId handle caller collection : String} {filter : Fvapi.Json.Value}
    {pin : Option String} {limit budget now : Nat} {entropy rest : List Entropy}
    {value : Fvapi.Json.Value} (charged : ChargeExact reads)
    (paged : continuePageTrace limits reads instanceId handle caller collection filter pin limit
      budget now entropy = .ok (after, value, rest)) :
    ChargeExact after := by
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
        exact chargeExact_emit charged paged (charged.2 bound (List.mem_of_find?_eq_some located))

/-- A page trace's outcome, as a demand run reports it, keeps the charge invariant. -/
theorem chargeExact_ofTrace
    {trace : Except PageFailure (ReadState × Fvapi.Json.Value × List Entropy)}
    {after : ReadState} {value : Fvapi.Json.Value} {rest : List Entropy}
    (kept : ∀ reads value remaining, trace = .ok (reads, value, remaining) → ChargeExact reads)
    (ran : FvapiProof.Store.ModelCursorDemand.ofTrace trace = (.ok (after, value), rest)) :
    ChargeExact after := by
  cases trace with
  | error failure => cases ran
  | ok triple =>
    obtain ⟨reads, result, remaining⟩ := triple
    simp only [FvapiProof.Store.ModelCursorDemand.ofTrace, Prod.mk.injEq, Except.ok.injEq] at ran
    obtain ⟨⟨rfl, -⟩, -⟩ := ran
    exact kept _ _ _ rfl

/-- The demand first page (`DevRuntime`'s model reads) = its trace over the realized tape. -/
theorem chargeExact_firstPageDemand {limits : Limits} {reads after : ReadState} {pin : ReadPin}
    {data : CandidateData} {caller collection : String} {filter : Fvapi.Json.Value}
    {owner : Option BlobRef} {position limit budget now : Nat} {tape rest : List Entropy}
    {value : Fvapi.Json.Value} (charged : ChargeExact reads)
    (pinCharge : pin.bytes = retainedViewBytesFrozen pin.root)
    (ran : (firstPageDemand limits reads pin data caller collection filter owner position limit
      budget now).run tape = (.ok (after, value), rest)) :
    ChargeExact after := by
  rw [FvapiProof.Store.ModelCursorDemand.firstPageDemand_run] at ran
  exact chargeExact_ofTrace (fun _ _ _ paged => chargeExact_firstPageTrace charged pinCharge paged)
    ran

theorem chargeExact_continuePageDemand {limits : Limits} {reads after : ReadState}
    {instanceId handle caller collection : String} {filter : Fvapi.Json.Value}
    {pin : Option String} {limit budget now : Nat} {tape rest : List Entropy}
    {value : Fvapi.Json.Value} (charged : ChargeExact reads)
    (ran : (continuePageDemand limits reads instanceId handle caller collection filter pin limit
      budget now).run tape = (.ok (after, value), rest)) :
    ChargeExact after := by
  rw [FvapiProof.Store.ModelCursorDemand.continuePageDemand_run] at ran
  exact chargeExact_ofTrace (fun _ _ _ paged => chargeExact_continuePageTrace charged paged) ran

end FvapiProof.Store.LivePin
