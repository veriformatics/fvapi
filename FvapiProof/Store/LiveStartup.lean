import FvapiProof.Store.LiveExact
import FvapiProof.Store.StartupBind
import FvapiProof.Store.SurfacePrivate
import FvapiProof.Store.StartupSound
import FvapiProof.Store.SnapshotRetain

open private Fvapi.Store.Startup.replayEvents Fvapi.Store.Startup.replayGroup
  Fvapi.Store.Startup.replayGroups Fvapi.Store.Startup.graph Fvapi.Store.Startup.required
  Fvapi.Store.Startup.witness Fvapi.Store.Startup.bindEffect Fvapi.Store.Startup.reconstruct
  Fvapi.Store.Startup.retainCache from Fvapi.Store.Startup

/-! Store walks SW-K1: startup's live set (`reconstruct`'s `LiveSet.ofCache`) is exact. Replay only
binds logical references (its candidate bytes = the retained cache's), so the reconstructed
candidate observes the visit's bytes and its frozen closure visit = startup's own. -/
namespace FvapiProof.Store.LiveStartup

open Fvapi.Store FvapiProof.Store.StartupBind

theorem replayEvents_physical (world : World) :
    ∀ (values : List Fvapi.Json.Value) (working after : State) (data data' : CandidateData),
      Fvapi.Store.Startup.replayEvents world working data values = .ok (after, data') →
      SamePhysical data data' := by
  intro values
  induction values with
  | nil =>
    intro working after data data' replayed
    simp only [Fvapi.Store.Startup.replayEvents, Except.ok.injEq, Prod.mk.injEq] at replayed
    obtain ⟨rfl, rfl⟩ := replayed
    exact ⟨rfl, rfl⟩
  | cons value rest ih =>
    intro working after data data' replayed
    unfold Fvapi.Store.Startup.replayEvents at replayed
    rcases bound : Fvapi.Store.Startup.bindEffect working world data value with _ | data₁
    · simp [bound, bind, Except.bind] at replayed
    rcases witnessed : Fvapi.Store.Startup.witness working world value with _ | ⟨command, facts⟩
    · simp [bound, witnessed, bind, Except.bind] at replayed
    rcases typed : Fvapi.Store.replayTyped working command facts with _ | next
    · simp [bound, witnessed, typed, bind, Except.bind, Fvapi.Store.Startup.graph] at replayed
    by_cases step : next.counters.operation = working.counters.operation + 1
    case neg =>
      simp [bound, witnessed, typed, step, bind, Except.bind, Fvapi.Store.Startup.graph]
        at replayed
    rcases last : next.authority.toList.getLast? with _ | event
    · simp [bound, witnessed, typed, step, last, bind, Except.bind,
        Fvapi.Store.Startup.graph, Fvapi.Store.Startup.required] at replayed
    by_cases encoded : Fvapi.Store.eventValue data₁.address event = value
    case neg =>
      simp [bound, witnessed, typed, step, last, encoded, bind, Except.bind,
        Fvapi.Store.Startup.graph, Fvapi.Store.Startup.required] at replayed
    have rest' : Fvapi.Store.Startup.replayEvents world next data₁ rest = .ok (after, data') := by
      simpa [bound, witnessed, typed, step, last, encoded, bind, Except.bind,
        Fvapi.Store.Startup.required] using replayed
    exact (bindEffect_physical bound).trans (ih next after data₁ data' rest')

theorem replayGroup_physical (world : World) (values : List Fvapi.Json.Value)
    (before after : State) (data data' : CandidateData)
    (replayed : Fvapi.Store.Startup.replayGroup world before data values = .ok (after, data')) :
    SamePhysical data data' := by
  unfold Fvapi.Store.Startup.replayGroup at replayed
  rcases events : Fvapi.Store.Startup.replayEvents world before data values with
    _ | ⟨working, data₁⟩
  · simp [events, bind, Except.bind] at replayed
  by_cases room : before.generation < Fvapi.Store.maxNumber
  case neg =>
    simp [events, room, bind, Except.bind, Fvapi.Store.Startup.graph] at replayed
  have same : data' = data₁ := by
    simp [events, room, bind, Except.bind, pure, Except.pure] at replayed
    exact replayed.2.symm
  subst same
  exact replayEvents_physical world values before working data data' events

theorem replayGroups_physical (world : World) :
    ∀ (fuel : Nat) (values : List Fvapi.Json.Value) (state final : State)
      (data data' : CandidateData),
      Fvapi.Store.Startup.replayGroups world fuel state data values = .ok (final, data') →
      SamePhysical data data' := by
  intro fuel
  induction fuel with
  | zero =>
    intro values state final data data' replayed
    cases values with
    | nil =>
      simp only [Fvapi.Store.Startup.replayGroups, Except.ok.injEq, Prod.mk.injEq] at replayed
      obtain ⟨rfl, rfl⟩ := replayed
      exact ⟨rfl, rfl⟩
    | cons value rest =>
      simp [Fvapi.Store.Startup.replayGroups, Fvapi.Store.Startup.graph] at replayed
  | succ fuel ih =>
    intro values state final data data' replayed
    cases values with
    | nil =>
      simp only [Fvapi.Store.Startup.replayGroups, Except.ok.injEq, Prod.mk.injEq] at replayed
      obtain ⟨rfl, rfl⟩ := replayed
      exact ⟨rfl, rfl⟩
    | cons value rest =>
      unfold Fvapi.Store.Startup.replayGroups at replayed
      by_cases label : Fvapi.Store.numberAt value "generation" = state.generation + 1
      case neg =>
        simp [label, bind, Except.bind, Fvapi.Store.Startup.graph] at replayed
      rcases grouped : Fvapi.Store.Startup.replayGroup world state data
          (value :: rest.takeWhile (fun v => Fvapi.Store.numberAt v "generation" ==
            state.generation + 1)) with _ | ⟨next, data₁⟩
      · simp [label, grouped, bind, Except.bind] at replayed
      by_cases published : next.generation = state.generation + 1
      case neg =>
        simp [label, grouped, published, bind, Except.bind, Fvapi.Store.Startup.graph]
          at replayed
      have remaining : Fvapi.Store.Startup.replayGroups world fuel next data₁
          (rest.dropWhile (fun v => Fvapi.Store.numberAt v "generation" ==
            state.generation + 1)) = .ok (final, data') := by
        simpa [label, grouped, published, bind, Except.bind] using replayed
      exact (replayGroup_physical world _ state next data data₁ grouped).trans
        (ih _ next final data₁ data' remaining)

/-- `liveNewOf` re-derives a validated read's reference + references from its bytes. -/
theorem liveNewOf_valid {hash : Hash} {reference : ObjectRef} {bytes : Bytes} {value : ObjectValue}
    (read : readObject hash reference (.bytes bytes) = .ok value) :
    liveNewOf (objectKey reference) bytes =
      some ⟨objectKey reference, reference, bytes, valueEdges value⟩ := by
  have length := FvapiProof.Store.AdmissionLoans.readObject_ok_len read
  cases reference with
  | blob ref =>
    obtain ⟨b, same, rfl⟩ := FvapiProof.Store.AdmissionWalk.readObject_blob_ok read
    cases same
    obtain ⟨digest, size⟩ := ref
    simp only [ObjectRef.bytes] at length
    subst length
    rfl
  | record ref =>
    obtain ⟨payload, rfl, decoded⟩ := FvapiProof.Store.AdmissionLoans.readObject_record_ok read
    obtain ⟨envelope, decodedEnv, payloadEq⟩ :=
      FvapiProof.Store.AdmissionLoans.decodeRecord_ok decoded
    obtain ⟨envelope', decodedEnv', kind⟩ := FvapiProof.Store.LiveWalk.decodeRecord_kind decoded
    rw [decodedEnv] at decodedEnv'
    cases decodedEnv'
    obtain ⟨kindOf, digest, size⟩ := ref
    simp only [ObjectRef.bytes] at length
    subst length
    simp only at kind payloadEq
    simp [liveNewOf, objectKey, decodedEnv, kind, payloadEq, valueEdges]

/-- `reconstruct`'s root: its live set = `LiveSet.ofCache` over the visit's cache + the
reconstructed candidate, its reference = the visited root, nothing fresh. -/
theorem reconstruct_live {hash : Hash} {limits : Limits} {current generation : Fvapi.Json.Value}
    {root : AnyRecordRef} {cache : ReadCache} {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache selected =
      .ok sealed) :
    sealed.live = LiveSet.ofCache cache sealed.data root ∧ sealed.reference = root ∧
      sealed.fresh = [] ∧ sealed.frozenSelected = selected ∧
      sealed.gens = GenIndex.ofState sealed.state ∧
      sealed.rows = RowIndex.ofState sealed.state := by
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
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A successful visit's cache retains to a candidate observing exactly that cache. -/
theorem visit_retained {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {cache : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok cache, reads)) {initial : CandidateData}
    (retained : Fvapi.Store.Startup.retainCache hash cache = .ok initial) :
    ∀ key, initial.observe key = FvapiProof.Store.SnapshotRetain.cacheObserve cache key := by
  open FvapiSpec.Store.Formats in
  obtain ⟨value, trace⟩ := FvapiProof.Store.LiveClosure.spec_visit visited
  have good := FvapiProof.Store.StartupRetain.visit_read_entries _ _ [] _ _ value _ trace
    (fun _ member => by cases member)
  have coherent := FvapiProof.Store.StartupRetain.read_entries_coherent good
  rw [FvapiProof.Store.Formats.cache_roundtrip_prod] at coherent
  have retainable : ∀ entry ∈ cache, FvapiProof.Store.StartupRetain.Retainable hash entry := by
    intro entry member
    obtain ⟨-, reference, value', keyed, read⟩ :=
      good (Convert.cacheEntry entry) (List.mem_map.mpr ⟨entry, member, rfl⟩)
    have spec := FvapiProof.Store.StartupRetain.read_entry_retainable _ _ reference value' keyed
      read
    simpa only [FvapiProof.Store.Formats.hash_roundtrip_prod,
      FvapiProof.Store.Formats.cache_entry_roundtrip_prod] using spec
  exact FvapiProof.Store.SnapshotRetain.retain_observe hash cache retainable coherent initial
    retained

theorem cached_of_mem {cache : ReadCache} {entry : CacheEntry}
    (unique : (cache.map CacheEntry.key).Nodup) (member : entry ∈ cache) :
    cached cache entry.key = some entry := by
  induction cache with
  | nil => cases member
  | cons head tail ih =>
    obtain ⟨absent, rest⟩ : head.key ∉ tail.map CacheEntry.key ∧
        (tail.map CacheEntry.key).Nodup := by simpa using unique
    unfold cached
    rcases List.mem_cons.mp member with rfl | inside
    · simp
    · have different : head.key ≠ entry.key := fun same =>
        absent (same ▸ List.mem_map.mpr ⟨entry, inside, rfl⟩)
      have := ih rest inside
      unfold cached at this
      simp [different, this]

open FvapiProof.Store.LiveWalk FvapiProof.Store.LiveSeal FvapiProof.Store.LiveCount
  FvapiProof.Store.LiveClosure FvapiProof.Store.LiveExact in
/-- An all-NEW live set built from exactly a root's frozen reads (each validated) is exact. -/
theorem startup_exact_of {hash : Hash} {observe : ObjectObservations} {root : AnyRecordRef}
    {final : ReadCache} {reads : List ObjectKey} {found : List LiveNew}
    (visited : visitList hash observe [] [.record root] = (.ok final, reads))
    (freshItems : ∀ item ∈ found, NewRead hash observe {} item)
    (matched : found.map LiveNew.key = reads) :
    LiveExact hash observe (({} : LiveSet).advance found (some (objectKey (.record root))) none)
      root := by
  obtain ⟨-, -, -, complete⟩ := visit_closure visited
  have soundReads := visit_sound visited
  have unique : (found.map LiveNew.key).Nodup := by
    rw [matched]
    exact visit_reads_nodup visited
  have parents : ∀ item ∈ found, item.key ≠ objectKey (.record root) →
      ∃ parent ∈ found, 0 < hits parent.edges item.key := by
    intro item member notRoot
    have inReads : item.key ∈ reads := by
      rw [← matched]
      exact List.mem_map.mpr ⟨item, member, rfl⟩
    rcases store_reach_cases (soundReads item.key inReads) with isRoot |
      ⟨parent, reference, edge, bytes, value, reachedParent, keyOf, observed, read, inside, edgeKey⟩
    · exact absurd isRoot notRoot
    · have parentIn := complete parent reachedParent
      rw [← matched] at parentIn
      obtain ⟨other, otherIn, otherKey⟩ := List.mem_map.mp parentIn
      obtain ⟨otherRef, otherObserved, -, otherValue, otherRead, otherEdges⟩ :=
        freshItems other otherIn
      rw [otherKey, observed] at otherObserved
      cases otherObserved
      have refEq := readObject_unique read otherRead (keyOf.trans (otherKey ▸ otherRef).symm)
      subst refEq
      rw [read] at otherRead
      cases otherRead
      exact ⟨other, otherIn, hits_of_mem (by rw [← otherEdges]; exact inside) edgeKey⟩
  have inv := fresh_inv freshItems unique parents
  have validatedStart : Validated hash observe (startOf {} found (objectKey (.record root))) := by
    intro key entry lookup
    rw [find_startOf] at lookup
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [find_foldl_add_mem found {} item member unique] at lookup
      simp only [Option.map_some, Option.some.injEq] at lookup
      subst lookup
      obtain ⟨itemKey, itemObserved, -, value, read, edges⟩ := freshItems item member
      exact ⟨itemKey, item.bytes, value, itemObserved, read, edges⟩
    · rw [find_foldl_add_out found {} key (fun item member same =>
        inFound (List.mem_map.mpr ⟨item, member, same⟩))] at lookup
      simp [LiveSet.find?] at lookup
  refine ⟨final, reads, found.map LiveNew.key, visited, fun key => by rw [matched], ?_⟩
  rw [advance_eq_none]
  exact exact_of_inv inv validatedStart

theorem cacheObserve_source (cache : ReadCache) :
    FvapiProof.Store.SnapshotRetain.cacheObserve cache = cacheSource cache := by
  funext key
  unfold FvapiProof.Store.SnapshotRetain.cacheObserve cacheSource
  cases cached cache key <;> rfl

open FvapiProof.Store.LiveWalk FvapiProof.Store.LiveSeal FvapiProof.Store.LiveCount
  FvapiProof.Store.LiveClosure FvapiProof.Store.LiveExact in
/-- SW-K1 `liveExact_startup`: startup's root (both routes: the model backend's resumed visit
computes `startup`, `startupBegin_sound`) has an exact live set. -/
theorem exact_startup {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    LiveExact hash sealed.data.observe sealed.live sealed.reference := by
  unfold startup at opened
  rcases decoded : decodeCurrent current with error | value
  · rw [decoded] at opened
    simp at opened
  rw [decoded] at opened
  dsimp only at opened
  rcases after : Startup.afterCurrent hash limits value objects with ⟨result, vreads, checked⟩
  rw [after] at opened
  simp only [Prod.mk.injEq] at opened
  obtain ⟨rfl, rfl⟩ := opened
  unfold Startup.afterCurrent at after
  rcases chosen : objectRefOf (field value "generation") with _ | ref
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases ref with blobRef | root
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases visit : visitList hash objects [] [.record root] with ⟨loaded, visitReads⟩
  simp only [chosen, visit] at after
  rcases loaded with error | cache
  · simp at after
  rcases record : (cacheWorld cache).records root with _ | generation
  · simp [record, Fvapi.Store.Startup.graph] at after
  simp only [record] at after
  by_cases numbers : numberAt value "number" = numberAt generation "number"
  case neg => simp [numbers] at after
  simp only [numbers, ne_eq, not_true_eq_false, ↓reduceIte, Prod.mk.injEq] at after
  obtain ⟨recon, rfl, -⟩ := after
  obtain ⟨liveEq, refEq, -⟩ := reconstruct_live recon
  obtain ⟨values, initial, -, retainedAt, replayed⟩ :=
    (FvapiProof.Store.StartupSound.reconstruct_ok recon).replay
  have physical := replayGroups_physical _ _ _ _ _ _ _ replayed
  have observeEq : sealed.data.observe = cacheSource cache := by
    funext key
    rw [physical.1, visit_retained visit retainedAt key, cacheObserve_source]
  have visited : visitList hash sealed.data.observe [] [.record root] =
      (.ok cache, visitReads) := by
    rw [observeEq]
    exact (visit_replay visit).1
  rw [refEq, liveEq]
  have keysEq : visitReads = cache.map CacheEntry.key := visit_reads_keys visit
  have readsNodup := visit_reads_nodup visit
  have aligned := (visit_replay visit).2
  have entryObserved : ∀ entry ∈ cache, sealed.data.observe entry.key = .bytes entry.bytes := by
    intro entry member
    rw [observeEq]
    unfold cacheSource
    rw [cached_of_mem (keysEq ▸ readsNodup) member]
  have itemOf : ∀ entry ∈ cache, ∃ item,
      (match sealed.data.observe entry.key with
        | .bytes bytes => liveNewOf entry.key bytes
        | _ => none) = some item ∧ item.key = entry.key ∧
      NewRead hash sealed.data.observe {} item := by
    intro entry member
    have inReads : entry.key ∈ visitReads := by
      rw [keysEq]
      exact List.mem_map.mpr ⟨entry, member, rfl⟩
    obtain ⟨reference, bytes, value, keyOf, observed, read⟩ :=
      visit_reads_validated visit entry.key inReads
    have sourceAt := aligned entry.key inReads
    have cachedAt : cacheSource cache entry.key = .bytes entry.bytes := by
      rw [← observeEq]
      exact entryObserved entry member
    rw [cachedAt, observed] at sourceAt
    cases sourceAt
    refine ⟨⟨entry.key, reference, entry.bytes, valueEdges value⟩, ?_, rfl, ?_⟩
    · rw [entryObserved entry member]
      simp only
      rw [← keyOf]
      exact liveNewOf_valid read
    · exact ⟨keyOf, entryObserved entry member, by simp [LiveSet.contains], value, read, rfl⟩
  have foundKeys : (cache.filterMap fun item => match sealed.data.observe item.key with
      | .bytes bytes => liveNewOf item.key bytes
      | _ => none).map LiveNew.key = cache.map CacheEntry.key := by
    have general : ∀ part : ReadCache, (∀ entry ∈ part, entry ∈ cache) →
        (part.filterMap fun item => match sealed.data.observe item.key with
          | .bytes bytes => liveNewOf item.key bytes
          | _ => none).map LiveNew.key = part.map CacheEntry.key := by
      intro part
      induction part with
      | nil => intro _; rfl
      | cons head tail ih =>
        intro inside
        obtain ⟨item, produced, itemKey, -⟩ := itemOf head (inside head List.mem_cons_self)
        rw [List.filterMap_cons, produced]
        simp only [List.map_cons, itemKey]
        rw [ih (fun entry member => inside entry (List.mem_cons_of_mem _ member))]
    exact general cache (fun _ member => member)
  have freshItems : ∀ item ∈ (cache.filterMap fun item => match sealed.data.observe item.key with
      | .bytes bytes => liveNewOf item.key bytes
      | _ => none), NewRead hash sealed.data.observe {} item := by
    intro item member
    obtain ⟨entry, entryIn, produced⟩ := List.mem_filterMap.mp member
    obtain ⟨item', produced', -, fresh⟩ := itemOf entry entryIn
    rw [produced'] at produced
    cases produced
    exact fresh
  have matched : (cache.filterMap fun item => match sealed.data.observe item.key with
      | .bytes bytes => liveNewOf item.key bytes
      | _ => none).map LiveNew.key = visitReads := by
    rw [foundKeys, keysEq]
  exact startup_exact_of visited freshItems matched

open FvapiProof.Store.LiveClosure in
/-- Startup's root keeps its own closure visit's reads as `frozenSelected` (both routes). -/
theorem startup_selected {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    sealed.frozenSelected =
      (visitList hash sealed.data.observe [] [.record sealed.reference]).2 := by
  unfold startup at opened
  rcases decoded : decodeCurrent current with error | value
  · rw [decoded] at opened
    simp at opened
  rw [decoded] at opened
  dsimp only at opened
  rcases after : Startup.afterCurrent hash limits value objects with ⟨result, vreads, checked⟩
  rw [after] at opened
  simp only [Prod.mk.injEq] at opened
  obtain ⟨rfl, rfl⟩ := opened
  unfold Startup.afterCurrent at after
  rcases chosen : objectRefOf (field value "generation") with _ | ref
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases ref with blobRef | root
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases visit : visitList hash objects [] [.record root] with ⟨loaded, visitReads⟩
  simp only [chosen, visit] at after
  rcases loaded with error | cache
  · simp at after
  rcases record : (cacheWorld cache).records root with _ | generation
  · simp [record, Fvapi.Store.Startup.graph] at after
  simp only [record] at after
  by_cases numbers : numberAt value "number" = numberAt generation "number"
  case neg => simp [numbers] at after
  simp only [numbers, ne_eq, not_true_eq_false, ↓reduceIte, Prod.mk.injEq] at after
  obtain ⟨recon, rfl, -⟩ := after
  obtain ⟨-, refEq, -, selectedEq, -, -⟩ := reconstruct_live recon
  obtain ⟨values, initial, -, retainedAt, replayed⟩ :=
    (FvapiProof.Store.StartupSound.reconstruct_ok recon).replay
  have physical := replayGroups_physical _ _ _ _ _ _ _ replayed
  have observeEq : sealed.data.observe = cacheSource cache := by
    funext key
    rw [physical.1, visit_retained visit retainedAt key, cacheObserve_source]
  have visited : visitList hash sealed.data.observe [] [.record root] =
      (.ok cache, visitReads) := by
    rw [observeEq]
    exact (visit_replay visit).1
  rw [refEq, visited, selectedEq]

/-- Every successful startup returns a `reconstruct` result (both routes reconstruct). -/
theorem startup_reconstructs {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    ∃ value generation root cache selected,
      Fvapi.Store.Startup.reconstruct hash limits value generation root cache selected =
        .ok sealed := by
  unfold startup at opened
  rcases decoded : decodeCurrent current with error | value
  · rw [decoded] at opened
    simp at opened
  rw [decoded] at opened
  dsimp only at opened
  rcases after : Startup.afterCurrent hash limits value objects with ⟨result, vreads, checked⟩
  rw [after] at opened
  simp only [Prod.mk.injEq] at opened
  obtain ⟨rfl, rfl⟩ := opened
  unfold Startup.afterCurrent at after
  rcases chosen : objectRefOf (field value "generation") with _ | ref
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases ref with blobRef | root
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases visit : visitList hash objects [] [.record root] with ⟨loaded, visitReads⟩
  simp only [chosen, visit] at after
  rcases loaded with error | cache
  · simp at after
  rcases record : (cacheWorld cache).records root with _ | generation
  · simp [record, Fvapi.Store.Startup.graph] at after
  simp only [record] at after
  by_cases numbers : numberAt value "number" = numberAt generation "number"
  case neg => simp [numbers] at after
  simp only [numbers, ne_eq, not_true_eq_false, ↓reduceIte, Prod.mk.injEq] at after
  obtain ⟨recon, -, -⟩ := after
  exact ⟨value, generation, root, cache, visitReads, recon⟩

end FvapiProof.Store.LiveStartup
