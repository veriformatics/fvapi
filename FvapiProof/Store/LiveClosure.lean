import FvapiProof.Store.LiveCount
import FvapiProof.Store.Formats.TraversalClosure
import FvapiProof.Store.StartupVisit

/-! Store walks SW-K1: what a successful frozen closure visit establishes, in production terms
(through the reviewed traversal theory: `visit_list_exact`, `cached_visit_closed`): every read key
is cached, its validated references lead to read keys of lower rank. -/
namespace FvapiProof.Store.LiveClosure

open Fvapi.Store

/-! ### Reads = the final cache's keys -/

theorem traverse_reads_keys (hash : Hash) (observe : ObjectObservations) (fuel : Nat)
    (cache : ReadCache) (tasks : List VisitTask) (readsRev : List ObjectKey) (final : ReadCache)
    (reads : List ObjectKey) (keys : readsRev.reverse = cache.map CacheEntry.key)
    (ran : traverse hash observe fuel cache tasks readsRev = (.ok final, reads)) :
    reads = final.map CacheEntry.key := by
  match tasks with
  | [] =>
    conv at ran => lhs; unfold traverse
    simp only [Prod.mk.injEq, Except.ok.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact keys
  | .finish key :: rest =>
    rw [FvapiProof.Store.AdmissionWalk.trav_finish] at ran
    exact traverse_reads_keys hash observe fuel (blacken cache key) rest readsRev final reads
      (by rw [keys, FvapiProof.Store.LiveWalk.blacken_keys]) ran
  | .enter reference :: rest =>
    by_cases valid : reference.Valid
    case neg =>
      rw [FvapiProof.Store.AdmissionWalk.trav_invalid (h := valid)] at ran
      cases ran
    cases hc : cached cache (objectKey reference) with
    | some entry =>
      cases hr : readObject hash reference (.bytes entry.bytes) with
      | error e =>
        rw [FvapiProof.Store.LiveWalk.trav_hit_error (valid := valid) (hc := hc) (he := hr)] at ran
        cases ran
      | ok v =>
        by_cases gray : entry.shade = .gray
        · rw [FvapiProof.Store.LiveWalk.trav_hit_gray (valid := valid) (hc := hc) (hv := hr)
            (hg := gray)] at ran
          cases ran
        · rw [FvapiProof.Store.AdmissionWalk.trav_hit_cont (valid := valid) (hc := hc) (v := v)
            (hv := hr) (hg := gray)] at ran
          exact traverse_reads_keys hash observe fuel cache rest readsRev final reads keys ran
    | none =>
      cases hr : readObject hash reference (observe (objectKey reference)) with
      | error e =>
        rw [FvapiProof.Store.LiveWalk.trav_miss_error (valid := valid) (hc := hc) (he := hr)] at ran
        cases ran
      | ok v =>
        obtain ⟨b, hs⟩ := FvapiProof.Store.AdmissionWalk.readObject_ok_bytes hr
        by_cases empty : fuel = 0
        · subst empty
          have hb := hr
          rw [hs] at hb
          conv at ran => lhs; unfold traverse
          simp [valid, hc, hb, hs] at ran
        · obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
          rw [FvapiProof.Store.AdmissionWalk.trav_miss_read (valid := valid) (hc := hc) (v := v)
            (hv := hr) (b := b) (hs := hs) (m := m)] at ran
          exact traverse_reads_keys hash observe m (cache ++ [⟨objectKey reference, b, .gray⟩])
            _ (objectKey reference :: readsRev) final reads (by simp [keys]) ran
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

theorem visit_reads_keys {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads)) :
    reads = final.map CacheEntry.key :=
  traverse_reads_keys hash observe addressKeyBudget [] [.enter root] [] final reads rfl visited

theorem traverse_keys_nodup (hash : Hash) (observe : ObjectObservations) (fuel : Nat)
    (cache : ReadCache) (tasks : List VisitTask) (readsRev : List ObjectKey) (final : ReadCache)
    (reads : List ObjectKey) (distinct : (cache.map CacheEntry.key).Nodup)
    (ran : traverse hash observe fuel cache tasks readsRev = (.ok final, reads)) :
    (final.map CacheEntry.key).Nodup := by
  match tasks with
  | [] =>
    conv at ran => lhs; unfold traverse
    simp only [Prod.mk.injEq, Except.ok.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    exact distinct
  | .finish key :: rest =>
    rw [FvapiProof.Store.AdmissionWalk.trav_finish] at ran
    exact traverse_keys_nodup hash observe fuel (blacken cache key) rest readsRev final reads
      (by rw [FvapiProof.Store.LiveWalk.blacken_keys]; exact distinct) ran
  | .enter reference :: rest =>
    by_cases valid : reference.Valid
    case neg =>
      rw [FvapiProof.Store.AdmissionWalk.trav_invalid (h := valid)] at ran
      cases ran
    cases hc : cached cache (objectKey reference) with
    | some entry =>
      cases hr : readObject hash reference (.bytes entry.bytes) with
      | error e =>
        rw [FvapiProof.Store.LiveWalk.trav_hit_error (valid := valid) (hc := hc) (he := hr)] at ran
        cases ran
      | ok v =>
        by_cases gray : entry.shade = .gray
        · rw [FvapiProof.Store.LiveWalk.trav_hit_gray (valid := valid) (hc := hc) (hv := hr)
            (hg := gray)] at ran
          cases ran
        · rw [FvapiProof.Store.AdmissionWalk.trav_hit_cont (valid := valid) (hc := hc) (v := v)
            (hv := hr) (hg := gray)] at ran
          exact traverse_keys_nodup hash observe fuel cache rest readsRev final reads distinct ran
    | none =>
      cases hr : readObject hash reference (observe (objectKey reference)) with
      | error e =>
        rw [FvapiProof.Store.LiveWalk.trav_miss_error (valid := valid) (hc := hc) (he := hr)] at ran
        cases ran
      | ok v =>
        obtain ⟨b, hs⟩ := FvapiProof.Store.AdmissionWalk.readObject_ok_bytes hr
        by_cases empty : fuel = 0
        · subst empty
          have hb := hr
          rw [hs] at hb
          conv at ran => lhs; unfold traverse
          simp [valid, hc, hb, hs] at ran
        · obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
          rw [FvapiProof.Store.AdmissionWalk.trav_miss_read (valid := valid) (hc := hc) (v := v)
            (hv := hr) (b := b) (hs := hs) (m := m)] at ran
          refine traverse_keys_nodup hash observe m (cache ++ [⟨objectKey reference, b, .gray⟩])
            _ (objectKey reference :: readsRev) final reads ?_ ran
          rw [List.map_append, List.nodup_append]
          refine ⟨distinct, by simp, ?_⟩
          intro a inside other last same
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at last
          subst last
          exact FvapiProof.Store.LiveWalk.cached_none hc (same ▸ inside)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

theorem visit_reads_nodup {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads)) : reads.Nodup := by
  rw [visit_reads_keys visited]
  exact traverse_keys_nodup hash observe addressKeyBudget [] [.enter root] [] final reads
    List.nodup_nil visited

/-- Reachability along validated references from `root`. -/
inductive StoreReach (hash : Hash) (observe : ObjectObservations) (root : ObjectKey) :
    ObjectKey → Prop
  | root : StoreReach hash observe root root
  | edge {parent : ObjectKey} {reference edge : ObjectRef} {bytes : Bytes} {value : ObjectValue} :
      StoreReach hash observe root parent → objectKey reference = parent →
      observe parent = .bytes bytes → readObject hash reference (.bytes bytes) = .ok value →
      edge ∈ valueEdges value → StoreReach hash observe root (objectKey edge)

/-! ### The reviewed traversal theory, through the conversions -/

section Bridge

open FvapiSpec.Store.Formats

theorem visit_list_single {hash : FvapiSpec.Store.Hash}
    {observed : FvapiSpec.Store.ObjectObservations} {cache final : FvapiSpec.Store.ReadCache}
    {root : FvapiSpec.Store.ObjectRef} {reads : List FvapiSpec.Store.ObjectKey}
    (trace : FvapiSpec.Store.VisitList hash observed cache [root] (.ok final) reads) :
    ∃ value, FvapiSpec.Store.Visit hash observed cache root (.ok (final, value)) reads := by
  cases trace with
  | cons first rest =>
    cases rest with
    | nil => exact ⟨_, by simpa using first⟩

theorem spec_visit {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads)) :
    ∃ value, FvapiSpec.Store.Visit (Convert.hash hash)
      (fun key => Convert.source (observe (Convert.keyBack key))) []
      (Convert.object root) (.ok (Convert.cache final, value)) (reads.map Convert.key) := by
  have trace := (FvapiProof.Store.Traversal.visit_list_exact hash observe [] [root]
    (.ok final) reads).mp visited
  rw [show Convert.cache ([] : ReadCache) = [] from rfl] at trace
  simp only [List.map_cons, List.map_nil, Except.mapError, Except.map] at trace
  exact visit_list_single trace

theorem visit_replay {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads)) :
    visitList hash (cacheSource final) [] [root] = (.ok final, reads) ∧
      ∀ key ∈ reads, cacheSource final key = observe key := by
  obtain ⟨value, spec⟩ := spec_visit visited
  have replay := FvapiProof.Store.StartupVisit.startup_cache_replay (Convert.hash hash) _
    (Convert.object root) (Convert.cache final) value (reads.map Convert.key) spec
  simp only [FvapiProof.Store.Formats.hash_roundtrip_prod,
    FvapiProof.Store.Formats.cache_roundtrip_prod, FvapiProof.Store.Formats.object_roundtrip_prod,
    List.map_map, Function.comp_def, FvapiProof.Store.Formats.key_roundtrip_prod,
    List.map_id'] at replay
  refine ⟨replay, ?_⟩
  have agree := FvapiProof.Store.StartupVisit.cache_observed_agree (Convert.hash hash) _
    (Convert.object root) (Convert.cache final) value _ spec
  intro key member
  have same := agree (Convert.key key) (List.mem_map.mpr ⟨key, member, rfl⟩)
  unfold FvapiProof.Store.Formats.cacheObserved at same
  simp only [FvapiProof.Store.Formats.cache_roundtrip_prod,
    FvapiProof.Store.Formats.key_roundtrip_prod] at same
  simpa only [FvapiProof.Store.Formats.source_roundtrip_prod] using
    congrArg Convert.sourceBack same

/-- A production read → the reviewed `ObjectRead`. -/
theorem spec_read {hash : Hash} {reference : ObjectRef} {bytes : Bytes} {value : ObjectValue}
    (read : readObject hash reference (.bytes bytes) = .ok value) :
    FvapiSpec.Store.ObjectRead (Convert.hash hash) (Convert.object reference)
      (.bytes (FvapiSpec.StoreModel.toBytes bytes)) (.ok (Convert.value value)) := by
  apply (FvapiProof.Store.Formats.read_object_exact _ _ _ _).mp
  simp only [Convert.read, FvapiProof.Store.Formats.hash_roundtrip_prod,
    FvapiProof.Store.Formats.object_roundtrip_prod, Convert.sourceBack,
    FvapiSpec.StoreModel.bytesRoundTrip, read, Except.mapError, Except.map]

/-- The reviewed `ObjectRead` → a production read. -/
theorem prod_read {hash : Hash} {reference : FvapiSpec.Store.ObjectRef}
    {bytes : FvapiSpec.Store.Bytes} {value : FvapiSpec.Store.ObjectValue}
    (read : FvapiSpec.Store.ObjectRead (Convert.hash hash) reference (.bytes bytes) (.ok value)) :
    readObject hash (Convert.objectBack reference)
      (.bytes (FvapiSpec.StoreModel.fromBytes bytes)) = .ok (Convert.valueBack value) := by
  have exact := (FvapiProof.Store.Formats.read_object_exact _ _ _ _).mpr read
  simp only [Convert.read, FvapiProof.Store.Formats.hash_roundtrip_prod, Convert.sourceBack]
    at exact
  cases outcome : readObject hash (Convert.objectBack reference)
      (.bytes (FvapiSpec.StoreModel.fromBytes bytes)) with
  | error e =>
    rw [outcome] at exact
    cases exact
  | ok actual =>
    rw [outcome] at exact
    simp only [Except.mapError, Except.map, Except.ok.injEq] at exact
    rw [← exact, FvapiProof.Store.Formats.value_roundtrip_prod]

theorem spec_edges (value : ObjectValue) (edge : ObjectRef) (inside : edge ∈ valueEdges value) :
    Convert.object edge ∈ FvapiSpec.Store.valueEdges (Convert.value value) := by
  have back := FvapiProof.Store.Traversal.value_edges_back (Convert.value value)
  rw [FvapiProof.Store.Formats.value_roundtrip_prod] at back
  rw [back] at inside
  obtain ⟨specEdge, member, rfl⟩ := List.mem_map.mp inside
  rwa [FvapiProof.Store.Formats.object_roundtrip_spec]

theorem visit_closed_facts {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads)) :
    ∃ rank bound, FvapiProof.Store.Traversal.ClosedCache (Convert.hash hash)
        (FvapiProof.Store.Formats.cacheObserved final) (Convert.world (cacheWorld final))
        [Convert.object root] (Convert.cache final) rank bound ∧
      FvapiSpec.Store.Stored (Convert.hash hash) (Convert.world (cacheWorld final))
        (Convert.object root) ∧
      FvapiProof.Store.Traversal.Black (Convert.cache final)
        (FvapiSpec.Store.objectKey (Convert.object root)) := by
  obtain ⟨replay, -⟩ := visit_replay visited
  obtain ⟨rank, bound, good, selected⟩ :=
    FvapiProof.Store.Formats.cached_visit_closed hash final [root] final (by rw [replay])
  exact ⟨rank, bound, good, selected _ (List.mem_singleton_self _)⟩

/-- A key black in the reviewed cache is a production read. -/
theorem black_read {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads)) {reference : ObjectRef}
    (black : FvapiProof.Store.Traversal.Black (Convert.cache final)
      (FvapiSpec.Store.objectKey (Convert.object reference))) :
    objectKey reference ∈ reads := by
  obtain ⟨entry, found, -⟩ := black
  rw [FvapiProof.Store.Formats.cached_back_exact, ← FvapiProof.Store.Formats.key_of_object,
    FvapiProof.Store.Formats.key_roundtrip_prod] at found
  cases hit : Fvapi.Store.cached final (objectKey reference) with
  | none => rw [hit] at found; cases found
  | some original =>
    obtain ⟨inside, sameKey⟩ := FvapiProof.Store.LiveWalk.cached_some hit
    rw [visit_reads_keys visited]
    exact List.mem_map.mpr ⟨original, inside, sameKey⟩

/-- A validated read of a read key and one of its references: the child is a read key of lower
rank, readable by that reference. -/
theorem edge_facts {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads))
    {rank : FvapiSpec.Store.ObjectKey → Nat} {bound : Nat}
    (good : FvapiProof.Store.Traversal.ClosedCache (Convert.hash hash)
      (FvapiProof.Store.Formats.cacheObserved final) (Convert.world (cacheWorld final))
      [Convert.object root] (Convert.cache final) rank bound)
    (rootFacts : FvapiSpec.Store.Stored (Convert.hash hash) (Convert.world (cacheWorld final))
        (Convert.object root) ∧
      FvapiProof.Store.Traversal.Black (Convert.cache final)
        (FvapiSpec.Store.objectKey (Convert.object root)))
    {key : ObjectKey} (member : key ∈ reads) {reference : ObjectRef} {bytes : Bytes}
    {value : ObjectValue} (keyOf : objectKey reference = key)
    (observed : observe key = .bytes bytes)
    (read : readObject hash reference (.bytes bytes) = .ok value) {edge : ObjectRef}
    (inside : edge ∈ valueEdges value) :
    objectKey edge ∈ reads ∧ rank (Convert.key (objectKey edge)) < rank (Convert.key key) ∧
      ∃ child, readObject hash edge (observe (objectKey edge)) = .ok child := by
  obtain ⟨-, aligned⟩ := visit_replay visited
  have keys := visit_reads_keys visited
  have law := FvapiProof.Store.Formats.cache_source_world final
  have sourceOf : ∀ other ∈ reads, FvapiProof.Store.Formats.cacheObserved final
      (Convert.key other) = Convert.source (observe other) := by
    intro other inside
    unfold FvapiProof.Store.Formats.cacheObserved
    rw [FvapiProof.Store.Formats.key_roundtrip_prod, aligned other inside]
  have source : FvapiProof.Store.Formats.cacheObserved final
      (FvapiSpec.Store.objectKey (Convert.object reference)) =
        .bytes (FvapiSpec.StoreModel.toBytes bytes) := by
    rw [← FvapiProof.Store.Formats.key_of_object, keyOf, sourceOf key member, observed]
    rfl
  obtain ⟨stored, valueAt⟩ := FvapiProof.Store.Traversal.read_stored _ _ _ law _ _ source _
    (spec_read read)
  have cachedKey : ∃ entry ∈ Convert.cache final,
      entry.key = FvapiSpec.Store.objectKey (Convert.object reference) := by
    rw [keys] at member
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    refine ⟨Convert.cacheEntry entry, List.mem_map.mpr ⟨entry, inside, rfl⟩, ?_⟩
    rw [← FvapiProof.Store.Formats.key_of_object, keyOf]
    rfl
  obtain ⟨entry, entryIn, entryKey⟩ := cachedKey
  obtain ⟨rooted, rootedStored, reachable, rootedKey⟩ := good.rooted entry entryIn
  have same := FvapiProof.Store.Traversal.stored_same_key _ _ _ law _ _ rootedStored stored
    (rootedKey.trans entryKey)
  subst same
  obtain ⟨-, black⟩ := FvapiProof.Store.Traversal.closed_reachable _ _ _ _ _ _ _ good
    (fun selected member => by
      rw [List.mem_singleton] at member
      subst member
      exact rootFacts) _ reachable
  have edgeAt := (FvapiProof.Store.Traversal.value_edges_at _ _ _ valueAt
    (Convert.object edge)).mpr (spec_edges value edge inside)
  obtain ⟨childStored, childBlack, lower⟩ := (good.ranked _ stored black).2 _ edgeAt
  have childIn := black_read visited childBlack
  refine ⟨childIn, ?_, ?_⟩
  · rw [← FvapiProof.Store.Formats.key_of_object, ← FvapiProof.Store.Formats.key_of_object,
      keyOf] at lower
    exact lower
  · obtain ⟨childBytes, childValue, childSource, childRead, -⟩ :=
      FvapiProof.Store.Traversal.stored_read _ _ _ law _ childStored
    rw [← FvapiProof.Store.Formats.key_of_object, sourceOf _ childIn] at childSource
    have observedChild : observe (objectKey edge) =
        .bytes (FvapiSpec.StoreModel.fromBytes childBytes) := by
      have back := congrArg Convert.sourceBack childSource
      rw [FvapiProof.Store.Formats.source_roundtrip_prod] at back
      exact back
    refine ⟨Convert.valueBack childValue, ?_⟩
    rw [observedChild]
    simpa only [FvapiProof.Store.Formats.object_roundtrip_prod] using prod_read childRead

/-- Every read key has a validated read of `observe`'s bytes. -/
theorem visit_reads_validated {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads)) :
    ∀ key ∈ reads, ∃ reference bytes value, objectKey reference = key ∧
      observe key = .bytes bytes ∧ readObject hash reference (.bytes bytes) = .ok value := by
  obtain ⟨rank, bound, good, rootFacts⟩ := visit_closed_facts visited
  obtain ⟨-, aligned⟩ := visit_replay visited
  have law := FvapiProof.Store.Formats.cache_source_world final
  have keys := visit_reads_keys visited
  intro key member
  have listed := member
  rw [keys] at listed
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp listed
  obtain ⟨reference, stored, -, keyOf⟩ :=
    good.rooted (Convert.cacheEntry entry) (List.mem_map.mpr ⟨entry, inside, rfl⟩)
  obtain ⟨bytes, value, source, read, -⟩ :=
    FvapiProof.Store.Traversal.stored_read _ _ _ law _ stored
  have keyEq : objectKey (Convert.objectBack reference) = entry.key := by
    rw [FvapiProof.Store.Formats.key_back_of_object, keyOf]
    simp [Convert.cacheEntry]
  refine ⟨Convert.objectBack reference, FvapiSpec.StoreModel.fromBytes bytes,
    Convert.valueBack value, keyEq, ?_, prod_read read⟩
  unfold FvapiProof.Store.Formats.cacheObserved at source
  rw [← FvapiProof.Store.Formats.key_back_of_object, keyEq, aligned _ member] at source
  have back := congrArg Convert.sourceBack source
  rw [FvapiProof.Store.Formats.source_roundtrip_prod] at back
  exact back

/-- Every read key is reachable from the root along validated references. -/
theorem visit_sound {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads)) :
    ∀ key ∈ reads, StoreReach hash observe (objectKey root) key := by
  obtain ⟨rank, bound, good, rootFacts⟩ := visit_closed_facts visited
  obtain ⟨-, aligned⟩ := visit_replay visited
  have law := FvapiProof.Store.Formats.cache_source_world final
  have keys := visit_reads_keys visited
  have selected : ∀ selected ∈ [Convert.object root],
      FvapiSpec.Store.Stored (Convert.hash hash) (Convert.world (cacheWorld final)) selected ∧
        FvapiProof.Store.Traversal.Black (Convert.cache final)
          (FvapiSpec.Store.objectKey selected) := by
    intro selected member
    rw [List.mem_singleton] at member
    subst member
    exact rootFacts
  have lift : ∀ reference, FvapiSpec.Store.Reachable (Convert.world (cacheWorld final))
      [Convert.object root] reference →
      StoreReach hash observe (objectKey root) (objectKey (Convert.objectBack reference)) := by
    intro reference reachable
    induction reachable with
    | root member =>
      rw [List.mem_singleton] at member
      subst member
      rw [FvapiProof.Store.Formats.object_roundtrip_prod]
      exact StoreReach.root
    | @child parent child reachedParent edge ih =>
      obtain ⟨parentStored, parentBlack⟩ := FvapiProof.Store.Traversal.closed_reachable _ _ _ _ _
        _ _ good selected _ reachedParent
      obtain ⟨bytes, value, source, read, valueAt⟩ :=
        FvapiProof.Store.Traversal.stored_read _ _ _ law _ parentStored
      have inside := (FvapiProof.Store.Traversal.value_edges_at _ _ _ valueAt child).mp edge
      have parentIn : objectKey (Convert.objectBack parent) ∈ reads := by
        apply black_read visited
        rw [FvapiProof.Store.Formats.object_roundtrip_spec]
        exact parentBlack
      have observed : observe (objectKey (Convert.objectBack parent)) =
          .bytes (FvapiSpec.StoreModel.fromBytes bytes) := by
        rw [← aligned _ parentIn]
        unfold FvapiProof.Store.Formats.cacheObserved at source
        rw [← FvapiProof.Store.Formats.key_back_of_object] at source
        have back := congrArg Convert.sourceBack source
        rw [FvapiProof.Store.Formats.source_roundtrip_prod] at back
        exact back
      have edges := FvapiProof.Store.Traversal.value_edges_back value
      have member : Convert.objectBack child ∈ valueEdges (Convert.valueBack value) := by
        rw [edges]
        exact List.mem_map.mpr ⟨child, inside, rfl⟩
      exact StoreReach.edge ih rfl observed (prod_read read) member
  intro key member
  rw [keys] at member
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨reference, -, reachable, keyOf⟩ :=
    good.rooted (Convert.cacheEntry entry) (List.mem_map.mpr ⟨entry, inside, rfl⟩)
  have reached := lift reference reachable
  rw [FvapiProof.Store.Formats.key_back_of_object, keyOf] at reached
  simpa [Convert.cacheEntry] using reached

end Bridge

/-- What a successful frozen closure visit from `root` establishes: the root read; every
validated reference of a read key leads to a read key of lower rank, readable by that reference;
every key reachable along validated references is read. -/
theorem visit_closure {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {final : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok final, reads)) :
    ∃ rank : ObjectKey → Nat, objectKey root ∈ reads ∧
      (∀ key ∈ reads, ∀ reference bytes value, objectKey reference = key →
        observe key = .bytes bytes → readObject hash reference (.bytes bytes) = .ok value →
        ∀ edge ∈ valueEdges value, objectKey edge ∈ reads ∧ rank (objectKey edge) < rank key ∧
          ∃ child, readObject hash edge (observe (objectKey edge)) = .ok child) ∧
      (∀ key, StoreReach hash observe (objectKey root) key → key ∈ reads) := by
  obtain ⟨rank, bound, good, rootFacts⟩ := visit_closed_facts visited
  have rootIn := black_read visited rootFacts.2
  refine ⟨fun key => rank (FvapiSpec.Store.Formats.Convert.key key), rootIn, ?_, ?_⟩
  · intro key member reference bytes value keyOf observed read edge inside
    exact edge_facts visited good rootFacts member keyOf observed read inside
  · intro key reached
    induction reached with
    | root => exact rootIn
    | edge _ keyOf observed read inside ih =>
      exact (edge_facts visited good rootFacts ih keyOf observed read inside).1

end FvapiProof.Store.LiveClosure
