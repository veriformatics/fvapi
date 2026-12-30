import FvapiProof.Store.LiveUse
import FvapiProof.Store.ModelDemand
import Fvapi.Store.Read

open private Fvapi.Store.objectAddress Fvapi.Store.CandidateData.objects
  from Fvapi.Store.Candidates
open private Fvapi.Store.viewCharge Fvapi.Store.emitBoundPage from Fvapi.Store.Read

/-! Store walks SW-K1 pins: the frozen read side (d5e6fa2) restated as reference definitions over
the frozen closure reads `frozenReads` (a frozen root's `selected`). Under `LiveExact`: the
installed pin serves every lookup of the frozen pin (`observe`, objects, typed `World`, `holds`,
totals) and `bindPin` = the frozen bind's decision. What every pin + bound collection of a
`ReadState` satisfies stays true through every read transition (`Holds`), the frozen per-page charge
of its root among it (`ChargeExact`). -/
namespace FvapiProof.Store.LivePin

open Fvapi.Store FvapiProof.Store.LiveUse FvapiProof.Store.LiveExact
  FvapiProof.Store.LiveClosure
open FvapiProof.Store.ModelDemand (run_bindM run_pure)

theorem bind_pure {α β : Type} (v : α) (k : α → EntropyDemand β) :
    (pure v >>= k : EntropyDemand β) = k v := rfl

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
  simp only [Std.ExtTreeMap.contains_eq_isSome_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?,
    get_of_observe same]

theorem foldl_bytes (pairs : List ((Bool × String) × Bytes)) (start : Nat) :
    pairs.foldl (fun count pair => count + pair.2.size) start =
      start + (pairs.map fun pair => pair.2.size).sum := by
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
    (Std.ExtTreeMap.distinct_keys_toList).imp fun {a b} different equal =>
      different (by rw [equal]; exact Std.LawfulEqCmp.compare_eq_iff_eq.mpr rfl)
  apply (List.perm_ext_iff_of_nodup (distinct first) (distinct second)).mpr
  intro pair
  obtain ⟨address, bytes⟩ := pair
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, ← Std.ExtTreeMap.get?_eq_getElem?,
    ← Std.ExtTreeMap.get?_eq_getElem?, same]

/-- Equal object lookups ⇒ equal byte + object totals (no tree-shape equality needed). -/
theorem totals_of_get {first second : CandidateData}
    (same : ∀ address, (Fvapi.Store.CandidateData.objects first).get? address =
      (Fvapi.Store.CandidateData.objects second).get? address) :
    first.byteCount = second.byteCount ∧ first.objectCount = second.objectCount := by
  have perm := toList_perm same
  constructor
  · unfold CandidateData.byteCount
    rw [Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeMap.foldl_eq_foldl_toList]
    rw [foldl_bytes, foldl_bytes, (perm.map _).sum_nat]
  · unfold CandidateData.objectCount
    rw [← Std.ExtTreeMap.length_toList, ← Std.ExtTreeMap.length_toList, perm.length_eq]

theorem restrict_holds (data : CandidateData) (selected : List ObjectKey)
    (held : ∀ key ∈ selected, ∃ bytes, data.observe key = .bytes bytes) (key : ObjectKey) :
    (data.restrict selected).holds key = selected.contains key := by
  unfold CandidateData.holds
  rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, restrict_get]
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
def readSelectedObjectFrozen (hash : Hash) (pin : ReadPin) (reference : ObjectRef) :
    Except RuntimeError Bytes := do
  (selectedReadPermission pin.root.frozenSelected reference).mapError RuntimeError.ofDecision
  let source := pin.root.data.observe (objectKey reference)
  let _ ← (readObject hash reference source).mapError RuntimeError.object
  match source with
  | .bytes bytes => return bytes
  | _ => throw (.object (.corrupt .node))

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
    readSelectedObject hash ⟨id, instanceId, pinRoot root, bytes⟩ reference =
      readSelectedObjectFrozen hash
        ⟨id, instanceId, frozenPinRoot root (frozenReads hash root), frozenBytes⟩ reference := by
  unfold readSelectedObject readSelectedObjectFrozen pinRoot frozenPinRoot
  dsimp only
  rw [pin_holds exact, selectedReadPermissionBy_eq, pin_observe_frozen exact]
  rfl

end Pin

/-! ### What a read state holds -/

/-- Every pin of a read state is a `P`, every bound collection a `Q`. -/
structure Holds (P : ReadPin → Prop) (Q : BoundCollection → Prop) (reads : ReadState) : Prop where
  pins : ∀ pin ∈ reads.pins, P pin
  collections : ∀ bound ∈ reads.collections, Q bound

section Holds

variable {P : ReadPin → Prop} {Q : BoundCollection → Prop} {limits : Limits}
  {reads after : ReadState}

theorem holds_empty : Holds P Q {} :=
  ⟨fun _ inside => (by cases inside), fun _ inside => (by cases inside)⟩

theorem readPin_mem {id : String} {pin : ReadPin}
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

theorem holds_bindPin {root : SealedRoot} {instanceId id : String} (held : Holds P Q reads)
    (new : P ⟨id, instanceId, pinRoot root,
      Fvapi.Store.viewCharge root root.live.bytes root.live.objects⟩)
    (installed : bindPin limits reads instanceId id root = .ok after) : Holds P Q after := by
  unfold bindPin at installed
  by_cases guard : ¬ Hex 32 id ∨ id ∈ reads.released ∨ reads.pins.any (fun pin => pin.id == id)
  · simp only [guard, ↓reduceIte] at installed
    simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at installed
  simp only [guard, ↓reduceIte] at installed
  split at installed
  · simp [throw, throwThe, MonadExceptOf.throw] at installed
  · simp only [pure, Except.pure, Except.ok.injEq] at installed
    subst installed
    refine ⟨fun pin inside => ?_, held.collections⟩
    rcases List.mem_append.mp inside with old | last
    · exact held.pins pin old
    · rw [List.mem_singleton.mp last]
      exact new

theorem holds_drop (held : Holds P Q reads) (id : String) : Holds P Q (reads.drop id) :=
  ⟨fun pin inside => held.pins pin (List.mem_filter.mp inside).1, held.collections⟩

theorem holds_releasePin {id : String} (held : Holds P Q reads)
    (released : releasePin reads id = .ok after) : Holds P Q after := by
  unfold releasePin at released
  cases located : readPin reads id with
  | error failure => simp [located, bind, Except.bind] at released
  | ok pin =>
    simp only [located, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at released
    subst released
    exact ⟨fun p inside => held.pins p (List.mem_filter.mp inside).1, held.collections⟩

theorem holds_expire (held : Holds P Q reads) (now : Nat) : Holds P Q (reads.expire now) :=
  ⟨held.pins, fun b inside => held.collections b (List.mem_filter.mp inside).1⟩

/-- Expiry keeps the collections that a live cursor reads. -/
theorem expire_collections (reads : ReadState) (now : Nat) :
    (reads.expire now).collections = reads.collections.filter fun collection =>
      (expireCursors now reads.cursors).any fun cursor =>
        cursor.context.collectionId == collection.context.collectionId := by
  have general : ∀ (cursors : List Cursor) (named : Std.TreeSet String) (id : String),
      (cursors.foldl (fun named cursor => named.insert cursor.context.collectionId)
        named).contains id = (named.contains id ||
          cursors.any fun cursor => cursor.context.collectionId == id) := by
    intro cursors
    induction cursors with
    | nil => intro named id; simp
    | cons cursor rest ih =>
      intro named id
      rw [List.foldl_cons, ih, Std.TreeSet.contains_insert, List.any_cons]
      have same : (compare cursor.context.collectionId id == .eq) =
          (cursor.context.collectionId == id) := by
        rw [Bool.eq_iff_iff]
        simp
      rw [same]
      cases cursor.context.collectionId == id <;> cases named.contains id <;> simp
  unfold ReadState.expire
  dsimp only
  congr 1
  funext collection
  rw [general]
  simp

theorem holds_install {bound : BoundCollection} {next now : Nat} {handle : String}
    (held : Holds P Q reads) (new : Q bound)
    (installed : reads.install limits bound next now handle = .ok after) : Holds P Q after := by
  unfold ReadState.install at installed
  split at installed
  · cases installed
  · simp only [Except.ok.injEq] at installed
    subst installed
    refine ⟨held.pins, fun b inside => ?_⟩
    dsimp only at inside
    split at inside
    · exact held.collections b inside
    · rcases List.mem_append.mp inside with old | last
      · exact held.collections b old
      · rw [List.mem_singleton.mp last]
        exact new

theorem holds_emit {hash : Hash} {bound : BoundCollection} {position limit budget now : Nat}
    {tape rest : List Entropy} {value : Fvapi.Json.Value} (held : Holds P Q reads) (new : Q bound)
    (ran : (Fvapi.Store.emitBoundPage hash limits reads bound position limit budget now).run tape =
      (.ok (after, value), rest)) : Holds P Q after := by
  unfold Fvapi.Store.emitBoundPage at ran
  cases paged : bound.page hash position limit budget with
  | error failure =>
    simp only [paged, run_pure, Prod.mk.injEq, reduceCtorEq, false_and] at ran
  | ok selected =>
    simp only [paged] at ran
    cases more : selected.next with
    | none =>
      simp only [more, run_pure, Prod.mk.injEq, Except.ok.injEq] at ran
      rw [← ran.1.1]
      exact held
    | some next =>
      simp only [more] at ran
      cases roomy : reads.room limits bound next now with
      | error failure =>
        simp only [roomy, run_pure, Prod.mk.injEq, reduceCtorEq, false_and] at ran
      | ok _ =>
        simp only [roomy] at ran
        rw [run_bindM] at ran
        generalize (allocateDemand (reads.cursors.map Cursor.handle) 8).run tape = drawn at ran
        obtain ⟨⟨allocation, _⟩, left⟩ := drawn
        cases allocation with
        | error failure =>
          simp only [run_pure, Prod.mk.injEq, reduceCtorEq, false_and] at ran
        | ok handle =>
          cases installed : reads.install limits bound next now handle with
          | error failure =>
            simp only [bind_pure, installed, Except.map, run_pure, Prod.mk.injEq, reduceCtorEq,
              false_and] at ran
          | ok final =>
            simp only [bind_pure, installed, Except.map, run_pure, Prod.mk.injEq,
              Except.ok.injEq] at ran
            rw [← ran.1.1]
            exact holds_install held new installed

/-- A first page keeps its own collection at most, found over the pin that it reads. -/
theorem holds_firstPage {hash : Hash} {pin : ReadPin} {data : CandidateData}
    {caller collection : String} {filter : Fvapi.Json.Value} {owner : Option BlobRef}
    {position limit budget now : Nat} {tape rest : List Entropy} {value : Fvapi.Json.Value}
    (held : Holds P Q reads)
    (new : ∀ purpose members collectionId, purposeOfCollection collection = some purpose →
      readMembers pin.root data caller collection filter owner hash = .ok members →
      Q (pin.bound caller purpose filter members collectionId))
    (ran : (firstPage hash limits reads pin data caller collection filter owner position limit
      budget now).run tape = (.ok (after, value), rest)) : Holds P Q after := by
  unfold firstPage at ran
  cases purposed : purposeOfCollection collection with
  | none =>
    simp only [purposed, run_pure, Prod.mk.injEq] at ran
    cases paged : plainPage hash pin.root data caller collection filter owner position limit
        budget with
    | error failure => simp only [paged, Except.map, reduceCtorEq, false_and] at ran
    | ok answer =>
      simp only [paged, Except.map, Except.ok.injEq, Prod.mk.injEq] at ran
      rw [← ran.1.1]
      exact held
  | some purpose =>
    simp only [purposed] at ran
    cases found : readMembers pin.root data caller collection filter owner hash with
    | error failure =>
      simp only [found, run_pure, Prod.mk.injEq, reduceCtorEq, false_and] at ran
    | ok members =>
      simp only [found, bind_pure] at ran
      by_cases misplaced : position ≠ 0
      · simp only [misplaced, ↓reduceIte, run_pure, Prod.mk.injEq, reduceCtorEq, false_and,
          ne_eq, not_false_eq_true] at ran
      simp only [misplaced, ↓reduceIte] at ran
      cases counted : counter reads.lastCollection 1 with
      | error failure =>
        simp only [counted, run_pure, Prod.mk.injEq, reduceCtorEq, false_and] at ran
      | ok collectionId =>
        simp only [counted] at ran
        rw [run_bindM] at ran
        generalize emitted : (Fvapi.Store.emitBoundPage hash limits reads
          (pin.bound caller purpose filter members collectionId) 0 limit budget now).run tape =
            result at ran
        obtain ⟨result, left⟩ := result
        cases result with
        | error failure =>
          simp only [Except.map, run_pure, Prod.mk.injEq, reduceCtorEq, false_and] at ran
        | ok pair =>
          simp only [Except.map, run_pure, Prod.mk.injEq, Except.ok.injEq] at ran
          have kept := holds_emit held (new purpose members collectionId purposed found) emitted
          rw [← ran.1.1]
          exact ⟨kept.pins, kept.collections⟩

/-- A continued page reads a collection that the state holds already. -/
theorem holds_continuePage {hash : Hash} {instanceId handle caller collection : String}
    {filter : Fvapi.Json.Value} {pin : Option String} {limit budget now : Nat}
    {tape rest : List Entropy} {value : Fvapi.Json.Value} (held : Holds P Q reads)
    (ran : (continuePage hash limits reads instanceId handle caller collection filter pin limit
      budget now).run tape = (.ok (after, value), rest)) : Holds P Q after := by
  unfold continuePage at ran
  cases resumed : reads.resume instanceId handle caller collection filter pin now with
  | error failure =>
    simp only [resumed, run_pure, Prod.mk.injEq, reduceCtorEq, false_and] at ran
  | ok found =>
    obtain ⟨bound, position⟩ := found
    simp only [resumed] at ran
    refine holds_emit held (held.collections bound ?_) ran
    unfold ReadState.resume at resumed
    repeat' split at resumed
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at resumed; done)
      | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at resumed
         rw [← resumed.1]
         exact List.mem_of_find?_eq_some ‹_›)

end Holds

/-! ### Cursor charges -/

/-- Every pin + bound collection carries the frozen per-page charge of its root: d5e6fa2
recomputed `retainedViewBytes bound.root` per page; a shipped bound stores its pin's charge. -/
def ChargeExact : ReadState → Prop :=
  Holds (fun pin => pin.bytes = retainedViewBytesFrozen pin.root)
    fun bound => bound.pinned = retainedViewBytesFrozen bound.root

theorem chargeExact_bindPin {hash : Hash} {root : SealedRoot} {limits : Limits}
    {reads after : ReadState} {instanceId id : String}
    (exact : LiveExact hash root.data.observe root.live root.reference)
    (charged : ChargeExact reads)
    (installed : bindPin limits reads instanceId id root = .ok after) : ChargeExact after :=
  holds_bindPin charged (pin_charge exact).1 installed

/-- A first page binds its collection to the pin it reads: the stored charge = the pin's. -/
theorem chargeExact_firstPage {hash : Hash} {limits : Limits} {reads after : ReadState}
    {pin : ReadPin} {data : CandidateData} {caller collection : String} {filter : Fvapi.Json.Value}
    {owner : Option BlobRef} {position limit budget now : Nat} {tape rest : List Entropy}
    {value : Fvapi.Json.Value} (charged : ChargeExact reads)
    (pinCharge : pin.bytes = retainedViewBytesFrozen pin.root)
    (ran : (firstPage hash limits reads pin data caller collection filter owner position limit
      budget now).run tape = (.ok (after, value), rest)) : ChargeExact after :=
  holds_firstPage charged (fun _ _ _ _ _ => pinCharge) ran

end FvapiProof.Store.LivePin
