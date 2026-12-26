import FvapiProof.Store.SnapshotLocal
import FvapiProof.Store.SnapshotRetain
import FvapiProof.Store.SnapshotReadSource
import FvapiProof.Store.StartupExact
import FvapiProof.Store.Model.GuardBridge

open private Fvapi.Store.snapshotSource Fvapi.Store.validatedSnapshot from Fvapi.Store.Collections
open private Fvapi.Store.Startup.reconstruct Fvapi.Store.Startup.retainCache
  Fvapi.Store.Startup.graph from Fvapi.Store.Startup

/-! Snapshot acquisition: `validatedSnapshot` accepts exactly the reviewed representations, and
its sealed root reads the snapshot's own closure under bindings that agree on every root. -/
namespace FvapiProof.Store.SnapshotAcquire

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreModel

/-- The current pointer `validatedSnapshot` synthesizes. -/
def currentOf (snapshot : Fvapi.Store.SnapshotData) : Fvapi.Json.Value :=
  .object [("format", .str "fvapi.store.current.v1"),
    ("generation", Fvapi.Store.refValue snapshot.root.erase),
    ("number", .int snapshot.state.generation)]

section CurrentValue

attribute [local simp] Fvapi.Json.Value.object Fvapi.Json.Value.sortMembers Fvapi.Store.refValue
  Fvapi.Store.jsonObject List.mergeSort List.MergeSort.Internal.splitInTwo List.splitAt
  List.splitAt.go

theorem current_valid (snapshot : Fvapi.Store.SnapshotData)
    (rootValid : snapshot.root.erase.Valid)
    (bound : snapshot.state.generation ≤ Fvapi.Store.maxNumber) :
    FvapiSpec.Json.Valid (currentOf snapshot) ∧ Denotes currentSchema (currentOf snapshot) := by
  obtain ⟨⟨hexSize, hexChars⟩, positive, small⟩ := rootValid
  have kindAt : snapshot.root.erase.kind = .generation := rfl
  have maxAt : Fvapi.Store.maxNumber = 9007199254740991 := rfl
  unfold currentOf
  refine ⟨?_, ?_⟩
  · unfold FvapiSpec.Json.Valid
    simp [FvapiSpec.Json.intsFit, FvapiSpec.Json.intsFitMembers, FvapiSpec.Json.stringsFit,
      FvapiSpec.Json.stringsFitMembers, FvapiSpec.Json.depth, FvapiSpec.Json.depthMembers,
      FvapiSpec.Json.keysAscend, FvapiSpec.Json.keysAscendMembers, hexSize, kindAt]
    and_intros
    all_goals first
      | decide
      | (simp only [FvapiSpec.Json.maxInt]; omega)
  · show Denotes (.record [required "format" (literal "fvapi.store.current.v1"),
      required "generation" (refSchema .generation), ("number", true, atom .number)]) _
    simp [Denotes, FieldsDenote, required, refSchema, member, literal, atom, kindAt,
      ScalarDenotes]
    exact ⟨⟨rfl, ⟨hexSize, hexChars⟩, by omega, by simpa [maxNumber, maxAt] using small⟩,
      by simpa [maxNumber, maxAt] using bound⟩

end CurrentValue

section CurrentFields

attribute [local simp] Fvapi.Json.Value.object Fvapi.Json.Value.sortMembers List.mergeSort
  List.MergeSort.Internal.splitInTwo List.splitAt List.splitAt.go

theorem current_generation (snapshot : Fvapi.Store.SnapshotData) :
    field (currentOf snapshot) "generation" = refValue (toRecordRef snapshot.root).erase := by
  have same : refValue (toRecordRef snapshot.root).erase =
      Fvapi.Store.refValue snapshot.root.erase := by
    rw [← FvapiProof.Store.Formats.ref_value_exact]
    rfl
  rw [same]
  simp [currentOf, field, member]

theorem current_number (snapshot : Fvapi.Store.SnapshotData) :
    numberAt (currentOf snapshot) "number" = snapshot.state.generation := by
  simp [currentOf, numberAt, member]

end CurrentFields

theorem current_decode (snapshot : Fvapi.Store.SnapshotData)
    (rootValid : snapshot.root.erase.Valid)
    (bound : snapshot.state.generation ≤ Fvapi.Store.maxNumber) :
    Fvapi.Store.decodeCurrent (Fvapi.Store.encodeCurrent (currentOf snapshot)) =
      .ok (currentOf snapshot) := by
  obtain ⟨valid, shape⟩ := current_valid snapshot rootValid bound
  have encoded := FvapiProof.Store.Formats.encode_current_exact (currentOf snapshot)
  have outcome : CurrentOutcome
      (FvapiSpec.StoreModel.toBytes (Fvapi.Store.encodeCurrent (currentOf snapshot)))
      (.ok (currentOf snapshot)) := by
    rw [encoded]
    exact .ok ⟨FvapiProof.Json.round_trip _ valid, valid, rfl, shape⟩
  have mapped := (FvapiProof.Store.Formats.decode_current_exact _ _).mpr outcome
  rw [FvapiSpec.StoreModel.bytesRoundTrip] at mapped
  cases decoded : Fvapi.Store.decodeCurrent (Fvapi.Store.encodeCurrent (currentOf snapshot)) with
  | error e =>
    rw [decoded] at mapped
    cases mapped
  | ok v =>
    rw [decoded] at mapped
    simp only [Except.mapError, Except.ok.injEq] at mapped
    rw [mapped]

/-- The spec-side observation function of a snapshot's key-indexed source. -/
def observations (snapshot : Fvapi.Store.SnapshotData) : ObjectObservations :=
  fun key => Convert.source (Fvapi.Store.snapshotSource snapshot (Convert.keyBack key))

theorem startup_snapshot (hash : Hash) (limits : Limits) (snapshot : Fvapi.Store.SnapshotData)
    (rootValid : snapshot.root.erase.Valid)
    (bound : snapshot.state.generation ≤ Fvapi.Store.maxNumber) {cache : ReadCache}
    {generation : Fvapi.Json.Value} {reads : List ObjectKey}
    (visited : Visit hash (observations snapshot) [] (.record (toRecordRef snapshot.root).erase)
      (.ok (cache, .record .generation generation)) reads)
    (agreement : numberAt (currentOf snapshot) "number" = numberAt generation "number") :
    (Fvapi.Store.startup (Convert.hashBack hash) (fromLimits limits)
      (Fvapi.Store.encodeCurrent (currentOf snapshot)) (Fvapi.Store.snapshotSource snapshot)).1 =
      Fvapi.Store.Startup.reconstruct (Convert.hashBack hash) (fromLimits limits)
        (currentOf snapshot) generation (Convert.recordBack (toRecordRef snapshot.root).erase)
        (Convert.cacheBack cache) (reads.map Convert.keyBack) := by
  let observed : StartupObservations := ⟨.ok (), .missing, observations snapshot, .ok ()⟩
  have objectsAt : (FvapiProof.Store.Startup.C.observations observed).objects =
      Fvapi.Store.snapshotSource snapshot := by
    funext key
    simp only [FvapiProof.Store.Startup.C.observations, observed, observations,
      FvapiProof.Store.Startup.C.sourceBack, FvapiProof.Store.Startup.C.key,
      FvapiProof.Store.Formats.key_roundtrip_prod, FvapiProof.Store.Formats.source_roundtrip_prod]
  have after := FvapiProof.Store.Startup.after_current_reconstruct hash limits observed
    (currentOf snapshot) generation (toRecordRef snapshot.root) cache reads
    (current_generation snapshot) visited agreement
  rw [objectsAt] at after
  unfold Fvapi.Store.startup
  rw [current_decode snapshot rootValid bound]
  simp only [after]
  rfl

open FvapiProof.Store.Traversal in
/-- A successful closure Visit over the snapshot source caches every reachable object with the
snapshot world's bytes. -/
theorem visit_agree (hash : Hash) (snapshot : Fvapi.Store.SnapshotData) {root : ObjectRef}
    {cache : ReadCache} {value : ObjectValue} {reads : List ObjectKey}
    (visited : Visit hash (observations snapshot) [] root (.ok (cache, value)) reads) :
    FvapiProof.Store.SnapshotLocal.Agree (Convert.world snapshot.world)
      (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache)))
      (Reachable (Convert.world snapshot.world) [root]) := by
  have law := FvapiProof.Store.Snapshot.snapshotSourceWorld snapshot
  obtain ⟨rank, bound, good, selected⟩ := visit_list_closed hash (observations snapshot)
    (Convert.world snapshot.world) law [root] [] (fun _ => 0) 0
    (closed_cache_empty hash _ _ [root]) [root] (fun ref member => Reachable.root member) cache
    reads (visit_as_list hash _ [] root _ reads visited)
  have cacheWorld : CacheWorld cache
      (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache))) := by
    simpa only [FvapiProof.Store.Formats.cache_roundtrip_spec] using
      FvapiProof.Store.Formats.cache_world_exact (Convert.cacheBack cache)
  have bytesAt : ∀ ref, Reachable (Convert.world snapshot.world) [root] ref →
      (Convert.world snapshot.world).bytes ref =
        (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache))).bytes ref := by
    intro ref reached
    obtain ⟨_, entry, found, _⟩ := closed_reachable hash (observations snapshot)
      (Convert.world snapshot.world) [root] cache rank bound good selected ref reached
    have keyAt := FvapiProof.Store.Traversal.cached_some_key cache _ entry found
    have aligned := good.aligned entry
      (FvapiProof.Store.Traversal.cached_member cache _ entry found)
    rw [keyAt] at aligned
    have alignedAt : Convert.source (Fvapi.Store.snapshotSource snapshot
        (Convert.keyBack (objectKey ref))) = .bytes entry.bytes := aligned
    rw [law.bytes ref, alignedAt, cacheWorld.1 ref, found]
    rfl
  refine ⟨bytesAt, fun r reached => ?_⟩
  have same := bytesAt _ reached
  apply Option.ext
  intro p
  rw [law.records r p, cacheWorld.2 r p, same]
  constructor
  · rintro ⟨bytes, present, encoding⟩
    exact ⟨bytes, present,
      (FvapiProof.Store.Formats.envelope_success_exact r.kind p bytes).mpr encoding⟩
  · rintro ⟨bytes, present, outcome⟩
    exact ⟨bytes, present,
      (FvapiProof.Store.Formats.envelope_success_exact r.kind p bytes).mp outcome⟩

/-- What acquisition fixes about the returned sealed root: the snapshot's state, the startup
cache as its bytes, its own reviewed representation over that cache, bindings agreeing with the
snapshot's on every root, and the cache agreeing with the snapshot world on its closure. -/
def Acquired (hash : Hash) (limits : Limits) (snapshot : Fvapi.Store.SnapshotData)
    (sealed : Fvapi.Store.SealedRoot) : Prop :=
  sealed.state = snapshot.state ∧ ∃ cache : ReadCache,
    (∀ key, sealed.data.observe key =
      FvapiProof.Store.SnapshotRetain.cacheObserve (Convert.cacheBack cache) key) ∧
    sealed.data.world = Fvapi.Store.cacheWorld (Convert.cacheBack cache) ∧
    Representation hash limits (toState snapshot.state)
      (FvapiProof.Store.StartupSound.modelAddress sealed.data.address)
      (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache)))
      (toRecordRef snapshot.root) ∧
    FvapiProof.Store.StartupCongruence.Agree (toAddress snapshot.address)
      (FvapiProof.Store.StartupSound.modelAddress sealed.data.address)
      ((toState snapshot.state).authority.flatMap Event.roots) ∧
    FvapiProof.Store.SnapshotLocal.Agree (Convert.world snapshot.world)
      (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache)))
      (Reachable (Convert.world snapshot.world) [.record (toRecordRef snapshot.root).erase])

theorem visit_retained (hash : Hash) (observed : ObjectObservations) {root : ObjectRef}
    {cache : ReadCache} {value : ObjectValue} {reads : List ObjectKey}
    (visited : Visit hash observed [] root (.ok (cache, value)) reads) :
    (∀ entry ∈ Convert.cacheBack cache,
      FvapiProof.Store.StartupRetain.Retainable (Convert.hashBack hash) entry) ∧
      FvapiProof.Store.StartupRetain.Coherent (Convert.cacheBack cache) := by
  have good := FvapiProof.Store.StartupRetain.visit_read_entries hash observed [] cache root
    value reads visited (fun _ member => by cases member)
  refine ⟨fun entry member => ?_, FvapiProof.Store.StartupRetain.read_entries_coherent good⟩
  simp only [Convert.cacheBack, List.mem_map] at member
  obtain ⟨original, inside, rfl⟩ := member
  obtain ⟨_, reference, read, keyed, accepted⟩ := good original inside
  exact FvapiProof.Store.StartupRetain.read_entry_retainable hash original reference read keyed
    accepted

/-- A reviewed snapshot over its Visit: `reconstruct` seals it, with every acquisition fact. -/
theorem visit_core (hash : Hash) (limits : Limits) (snapshot : Fvapi.Store.SnapshotData)
    {cache : ReadCache} {generation : Fvapi.Json.Value} {reads : List ObjectKey}
    (visited : Visit hash (observations snapshot) [] (.record (toRecordRef snapshot.root).erase)
      (.ok (cache, .record .generation generation)) reads)
    (rep : Representation hash limits (toState snapshot.state) (toAddress snapshot.address)
      (Convert.world snapshot.world) (toRecordRef snapshot.root)) :
    ∃ sealed, Fvapi.Store.Startup.reconstruct (Convert.hashBack hash) (fromLimits limits)
      (currentOf snapshot) generation (Convert.recordBack (toRecordRef snapshot.root).erase)
      (Convert.cacheBack cache) (reads.map Convert.keyBack) = .ok sealed ∧
      Acquired hash limits snapshot sealed ∧
      numberAt (currentOf snapshot) "number" = numberAt generation "number" := by
  have agree := visit_agree hash snapshot visited
  have repC := FvapiProof.Store.SnapshotLocal.representation_local agree rep
  have postread : PostReadValid hash limits (currentOf snapshot) (toRecordRef snapshot.root)
      cache (toState snapshot.state) := by
    refine ⟨?_, toAddress snapshot.address, _, ?_, repC⟩
    · rw [current_number]
      rfl
    · simpa only [FvapiProof.Store.Formats.cache_roundtrip_spec] using
        FvapiProof.Store.Formats.cache_world_exact (Convert.cacheBack cache)
  obtain ⟨sealed, okAt, stateAt, agreeAll, initial, initialAt, physical⟩ :=
    FvapiProof.Store.StartupExact.reconstruct_complete hash limits (observations snapshot)
      (currentOf snapshot) generation (toRecordRef snapshot.root) cache reads
      (toState snapshot.state) visited postread
  have payloadAt := FvapiProof.Store.Startup.visited_record_payload hash (observations snapshot)
    _ cache generation reads visited
  have agreement := FvapiProof.Store.Startup.postread_number hash limits (currentOf snapshot)
    generation (toRecordRef snapshot.root) cache (toState snapshot.state) payloadAt postread
  obtain ⟨retainable, coherent⟩ := visit_retained hash (observations snapshot) visited
  have observedAt := FvapiProof.Store.SnapshotRetain.retain_observe (Convert.hashBack hash)
    (Convert.cacheBack cache) retainable coherent initial initialAt
  have worldAt := FvapiProof.Store.SnapshotRetain.observe_world initial (Convert.cacheBack cache)
    observedAt
  have stateEq : sealed.state = snapshot.state := by rw [stateAt, stateRoundTrip]
  have represents := FvapiProof.Store.StartupViews.reconstruct_represents hash limits
    (observations snapshot) (currentOf snapshot) generation (toRecordRef snapshot.root) cache
    reads sealed visited okAt
  rw [stateEq] at represents
  refine ⟨sealed, okAt, ⟨stateEq, cache, fun key => ?_, ?_, represents, agreeAll _ repC, agree⟩,
    agreement⟩
  · rw [physical.1]
    exact observedAt key
  · rw [physical.2]
    exact worldAt

/-- Production's root-address check = reviewed address agreement on every root. -/
theorem address_check (s : Fvapi.Store.State) (a b : Fvapi.Store.AddressMap) :
    FvapiProof.Store.StartupCongruence.Agree (toAddress a)
      (FvapiProof.Store.StartupSound.modelAddress b)
      ((toState s).authority.flatMap Event.roots) ↔
    ((s.authority.flatMap Fvapi.Store.Event.roots).all
      fun logical => decide (a logical = b logical)) = true := by
  have authorityAt : s.authority.toList = (toState s).authority.map fromEvent := by
    simp [toState, List.map_map, Function.comp_def]
  have rootsAt : s.authority.flatMap Fvapi.Store.Event.roots =
      ((toState s).authority.flatMap Event.roots).map fromLogicalRef := by
    rw [FvapiProof.Store.Hist.flatMap_eq, authorityAt]
    exact FvapiProof.Store.StartupStep.roots_from _
  have pointwise : ∀ logical, toAddress a logical =
      FvapiProof.Store.StartupSound.modelAddress b logical ↔
        a (fromLogicalRef logical) = b (fromLogicalRef logical) := by
    intro logical
    simp only [toAddress, FvapiProof.Store.StartupSound.modelAddress,
      FvapiProof.Store.Formats.model_record]
    constructor
    · intro same
      simpa only [FvapiProof.Store.Formats.record_roundtrip_prod] using
        congrArg Convert.recordBack same
    · intro same
      rw [same]
  rw [rootsAt, List.all_eq_true]
  constructor
  · intro agree logical inside
    obtain ⟨spec, specIn, rfl⟩ := List.mem_map.mp inside
    exact decide_eq_true ((pointwise spec).mp (agree spec specIn))
  · intro checked logical inside
    exact (pointwise logical).mpr (of_decide_eq_true (checked _ (List.mem_map_of_mem inside)))

theorem validated_complete (hash : Hash) (limits : Limits) (snapshot : Fvapi.Store.SnapshotData)
    (rep : Representation hash limits (toState snapshot.state) (toAddress snapshot.address)
      (Convert.world snapshot.world) (toRecordRef snapshot.root)) :
    ∃ sealed, Fvapi.Store.validatedSnapshot (Convert.hashBack hash) (fromLimits limits) snapshot =
      .ok sealed ∧ Acquired hash limits snapshot sealed := by
  have limitsValid : (fromLimits limits).Valid := rep.1
  have bound : snapshot.state.generation ≤ Fvapi.Store.maxNumber := rep.2.1.1.2.1
  obtain ⟨_, _, members, stored, _⟩ := rep.2.2.2.2.1
  have rootStored := stored (.record (toRecordRef snapshot.root).erase)
    ((members _).mpr (Reachable.root (List.mem_singleton.mpr rfl)))
  have rootValid : snapshot.root.erase.Valid :=
    (FvapiProof.Store.Model.recordValidExact _).mpr rootStored.1
  obtain ⟨cache, reads, listed⟩ :=
    FvapiProof.Store.Snapshot.snapshotClosureReadable hash limits snapshot rep
  obtain ⟨value, visited⟩ := FvapiProof.Store.Startup.visit_list_success_single hash _ _ cache
    reads listed
  obtain ⟨payload, valueAt⟩ := FvapiProof.Store.Startup.visit_record_value hash _ _ cache value
    reads visited
  subst valueAt
  obtain ⟨sealed, okAt, acquired, agreement⟩ := visit_core hash limits snapshot visited rep
  have started := startup_snapshot hash limits snapshot rootValid bound visited agreement
  rw [okAt] at started
  refine ⟨sealed, ?_, acquired⟩
  obtain ⟨stateEq, _, _, _, _, agreeRoots, _⟩ := acquired
  have checked := (address_check snapshot.state snapshot.address sealed.data.address).mp agreeRoots
  have allowed : ¬ (¬ (fromLimits limits).Valid ∨ ¬ snapshot.root.erase.Valid ∨
      Fvapi.Store.maxNumber < snapshot.state.generation) := by
    rintro (bad | bad | bad)
    · exact bad limitsValid
    · exact bad rootValid
    · exact Nat.not_lt_of_ge bound bad
  have passed : ¬ (snapshot.state ≠ sealed.state ∨
      ¬ ((snapshot.state.authority.flatMap Fvapi.Store.Event.roots).all fun logical =>
        Decidable.decide (snapshot.address logical = sealed.data.address logical)) = true) := by
    rintro (bad | bad)
    · exact bad stateEq.symm
    · exact bad checked
  simp only [currentOf] at started
  unfold Fvapi.Store.validatedSnapshot
  simp only [allowed, ↓reduceIte]
  rw [started]
  simp only [pure, Except.pure, bind, Except.bind, passed, ↓reduceIte]

theorem validated_sound (hash : Hash) (limits : Limits) (snapshot : Fvapi.Store.SnapshotData)
    (sealed : Fvapi.Store.SealedRoot)
    (accepted : Fvapi.Store.validatedSnapshot (Convert.hashBack hash) (fromLimits limits)
      snapshot = .ok sealed) :
    Representation hash limits (toState snapshot.state) (toAddress snapshot.address)
      (Convert.world snapshot.world) (toRecordRef snapshot.root) ∧
      Acquired hash limits snapshot sealed := by
  unfold Fvapi.Store.validatedSnapshot at accepted
  split at accepted
  · cases accepted
  rename_i guard
  have rootValid : snapshot.root.erase.Valid :=
    Classical.byContradiction fun bad => guard (.inr (.inl bad))
  have bound : snapshot.state.generation ≤ Fvapi.Store.maxNumber :=
    Nat.le_of_not_lt fun bad => guard (.inr (.inr bad))
  simp only at accepted
  split at accepted
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at accepted
  rename_i root startedRaw
  simp only [pure, Except.pure, bind, Except.bind] at accepted
  split at accepted
  · cases accepted
  rename_i check
  simp only [Except.ok.injEq] at accepted
  subst accepted
  have started : (Fvapi.Store.startup (Convert.hashBack hash) (fromLimits limits)
      (Fvapi.Store.encodeCurrent (currentOf snapshot)) (Fvapi.Store.snapshotSource snapshot)).1 =
      .ok root := startedRaw
  have stateEq : snapshot.state = root.state := Classical.byContradiction fun bad =>
    check (.inl bad)
  have allCheck : ((snapshot.state.authority.flatMap Fvapi.Store.Event.roots).all
      fun logical => decide (snapshot.address logical = root.data.address logical)) = true :=
    Classical.byContradiction fun bad => check (.inr bad)
  unfold Fvapi.Store.startup at started
  rw [current_decode snapshot rootValid bound] at started
  simp only at started
  have refAt : Fvapi.Store.objectRefOf (Fvapi.Store.field (currentOf snapshot) "generation") =
      some (.record snapshot.root.erase) := by
    have reference := FvapiProof.Store.Startup.generation_reference (toRecordRef snapshot.root)
    rw [← FvapiProof.Store.Formats.field_equal, current_generation]
    exact reference.trans rfl
  unfold Fvapi.Store.Startup.afterCurrent at started
  rw [refAt] at started
  simp only at started
  cases visitedP : Fvapi.Store.visitList (Convert.hashBack hash)
      (Fvapi.Store.snapshotSource snapshot) [] [.record snapshot.root.erase] with
  | mk loaded readsN =>
    rw [visitedP] at started
    simp only at started
    cases loaded with
    | error e => simp at started
    | ok cacheN =>
      simp only at started
      cases payloadP : (Fvapi.Store.cacheWorld cacheN).records snapshot.root.erase with
      | none =>
        rw [payloadP] at started
        simp [Fvapi.Store.Startup.graph] at started
      | some generation =>
        rw [payloadP] at started
        simp only at started
        split at started
        · simp at started
        simp only at started
        have specList := (FvapiProof.Store.Traversal.visit_list_exact (Convert.hashBack hash)
          (Fvapi.Store.snapshotSource snapshot) [] [.record snapshot.root.erase] (.ok cacheN)
          readsN).mp visitedP
        simp only [FvapiProof.Store.Formats.hash_roundtrip_spec, List.map_cons, List.map_nil,
          Except.mapError, Except.map] at specList
        have rootAt : Convert.object (.record snapshot.root.erase) =
            .record (toRecordRef snapshot.root).erase := rfl
        rw [rootAt] at specList
        obtain ⟨value, visited⟩ := FvapiProof.Store.Startup.visit_list_success_single hash _ _ _
          _ specList
        obtain ⟨payload, valueAt⟩ := FvapiProof.Store.Startup.visit_record_value hash _ _ _ value
          _ visited
        subst valueAt
        have payloadAt := FvapiProof.Store.Startup.visited_record_payload hash _ _ _ payload _
          visited
        have recordAt : Convert.recordBack (toRecordRef snapshot.root).erase =
            snapshot.root.erase := rfl
        rw [FvapiProof.Store.Formats.cache_roundtrip_prod, recordAt, payloadP] at payloadAt
        obtain rfl : generation = payload := Option.some.inj payloadAt
        have okAt : Fvapi.Store.Startup.reconstruct (Convert.hashBack hash) (fromLimits limits)
            (currentOf snapshot) generation (Convert.recordBack (toRecordRef snapshot.root).erase)
            (Convert.cacheBack (Convert.cache cacheN))
            ((readsN.map Convert.key).map Convert.keyBack) =
            .ok root := by
          rw [FvapiProof.Store.Formats.cache_roundtrip_prod, recordAt, List.map_map]
          simpa only [Function.comp_def, FvapiProof.Store.Formats.key_roundtrip_prod,
            List.map_id'] using started
        have represents := FvapiProof.Store.StartupViews.reconstruct_represents hash limits
          (observations snapshot) (currentOf snapshot) generation (toRecordRef snapshot.root)
          (Convert.cache cacheN) (readsN.map Convert.key) root visited okAt
        rw [← stateEq] at represents
        have agreeRoots := (address_check snapshot.state snapshot.address root.data.address).mpr
          allCheck
        have moved := FvapiProof.Store.StartupCongruence.representation_congr represents
          (fun logical inside => (agreeRoots logical inside).symm)
        have repW := FvapiProof.Store.SnapshotLocal.representation_local
          (FvapiProof.Store.SnapshotLocal.agree_symm (visit_agree hash snapshot visited)) moved
        obtain ⟨sealed', okAt', acquired, _⟩ := visit_core hash limits snapshot visited repW
        have same : sealed' = root := Except.ok.inj (okAt'.symm.trans okAt)
        subst same
        exact ⟨repW, acquired⟩

end FvapiProof.Store.SnapshotAcquire
