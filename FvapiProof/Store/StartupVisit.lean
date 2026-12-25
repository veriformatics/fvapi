import FvapiProof.Store.StartupRetain

/-! S3 bridge: a successful startup Visit replays over its own cache. The visit reads only keys it
caches, with the observed bytes, so the production closure checks over `cacheSource cache`
(`selected_cross_records`, `selected_structural_callers`, `cached_success_closure`) apply to the
startup cache itself. -/
namespace FvapiProof.Store.StartupVisit

open FvapiSpec.Store FvapiProof.Store.Traversal

mutual
theorem visit_agree (hash : Hash) (observed observed' : ObjectObservations) (cache : ReadCache)
    (reference : ObjectRef) (result : Except ReadError (ReadCache × ObjectValue))
    (reads : List ObjectKey) (trace : Visit hash observed cache reference result reads)
    (agree : ∀ key ∈ reads, observed' key = observed key) :
    Visit hash observed' cache reference result reads := by
  cases trace with
  | invalid invalid => exact .invalid invalid
  | cacheError valid found read => exact .cacheError valid found read
  | cycle valid found gray read => exact .cycle valid found gray read
  | reuse valid found black read => exact .reuse valid found black read
  | firstError valid absent read =>
    refine .firstError valid absent ?_
    rw [agree _ (by simp)]
    exact read
  | childError valid absent present read children =>
    refine .childError valid absent ?_ read (visit_list_agree hash observed observed' _ _ _ _
      children (fun key member => agree key (List.mem_cons_of_mem _ member)))
    rw [agree _ (by simp)]
    exact present
  | fresh valid absent present read children =>
    refine .fresh valid absent ?_ read (visit_list_agree hash observed observed' _ _ _ _
      children (fun key member => agree key (List.mem_cons_of_mem _ member)))
    rw [agree _ (by simp)]
    exact present
termination_by (reads.length, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_cons]
  all_goals omega

theorem visit_list_agree (hash : Hash) (observed observed' : ObjectObservations)
    (cache : ReadCache) (references : List ObjectRef) (result : Except ReadError ReadCache)
    (reads : List ObjectKey) (trace : VisitList hash observed cache references result reads)
    (agree : ∀ key ∈ reads, observed' key = observed key) :
    VisitList hash observed' cache references result reads := by
  cases references with
  | nil => cases trace; exact .nil
  | cons reference rest =>
    cases trace with
    | firstError first =>
      exact .firstError (visit_agree hash observed observed' _ _ _ _ first agree)
    | restError first remaining =>
      exact .restError
        (visit_agree hash observed observed' _ _ _ _ first
          (fun key member => agree key (List.mem_append_left _ member)))
        (visit_list_agree hash observed observed' _ rest _ _ remaining
          (fun key member => agree key (List.mem_append_right _ member)))
    | cons first remaining =>
      exact .cons
        (visit_agree hash observed observed' _ _ _ _ first
          (fun key member => agree key (List.mem_append_left _ member)))
        (visit_list_agree hash observed observed' _ rest _ _ remaining
          (fun key member => agree key (List.mem_append_right _ member)))
termination_by (reads.length, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.cons.injEq, List.length_cons, List.length_append]
  all_goals omega
end

mutual
theorem visit_reads_cached (hash : Hash) (observed : ObjectObservations)
    (cache final : ReadCache) (reference : ObjectRef) (value : ObjectValue)
    (reads : List ObjectKey)
    (trace : Visit hash observed cache reference (.ok (final, value)) reads) :
    ∀ key ∈ reads, ∃ bytes, (cached final key).map CacheEntry.bytes = some bytes := by
  cases trace with
  | reuse _ _ _ _ => intro key member; cases member
  | @fresh cache final reference bytes value reads _ absent _ _ children =>
    intro key member
    rw [cached_blacken_bytes]
    rcases List.mem_cons.mp member with same | inner
    · subst same
      refine ⟨bytes, visit_list_cache_extends hash observed _ _ _ _ children _ bytes ?_⟩
      rw [cached_append, absent]
      simp [cached]
    · exact visit_list_reads_cached hash observed _ _ _ _ children key inner
termination_by (reads.length, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_cons]
  all_goals omega

theorem visit_list_reads_cached (hash : Hash) (observed : ObjectObservations)
    (cache final : ReadCache) (references : List ObjectRef) (reads : List ObjectKey)
    (trace : VisitList hash observed cache references (.ok final) reads) :
    ∀ key ∈ reads, ∃ bytes, (cached final key).map CacheEntry.bytes = some bytes := by
  cases references with
  | nil => cases trace; intro key member; cases member
  | cons reference rest =>
    cases trace with
    | cons first remaining =>
      intro key member
      rcases List.mem_append.mp member with inFirst | inRest
      · obtain ⟨bytes, found⟩ := visit_reads_cached hash observed _ _ _ _ _ first key inFirst
        exact ⟨bytes, visit_list_cache_extends hash observed _ _ _ _ remaining key bytes found⟩
      · exact visit_list_reads_cached hash observed _ _ rest _ remaining key inRest
termination_by (reads.length, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.cons.injEq, List.length_cons, List.length_append]
  all_goals omega
end

open FvapiSpec.Store.Formats in
/-- The cache's own observation function agrees with the startup observations on every key the
Visit read. -/
theorem cache_observed_agree (hash : Hash) (observed : ObjectObservations) (root : ObjectRef)
    (cache : ReadCache) (value : ObjectValue) (reads : List ObjectKey)
    (visited : Visit hash observed [] root (.ok (cache, value)) reads) :
    ∀ key ∈ reads, FvapiProof.Store.Formats.cacheObserved (Convert.cacheBack cache) key =
      observed key := by
  have good := StartupRetain.visit_read_entries hash observed [] cache root value reads visited
    (fun _ member => by cases member)
  intro key member
  obtain ⟨bytes, found⟩ := visit_reads_cached hash observed [] cache root value reads visited key
    member
  cases hit : cached cache key with
  | none => simp [hit] at found
  | some entry =>
    have inside : entry ∈ cache := by
      unfold cached at hit
      exact List.mem_of_find?_eq_some hit
    have keyed : entry.key = key := by
      unfold cached at hit
      simpa using List.find?_some hit
    have observedAt := (good entry inside).1
    rw [keyed] at observedAt
    rw [observedAt]
    unfold FvapiProof.Store.Formats.cacheObserved Fvapi.Store.cacheSource
    rw [cached_back_spec, hit]
    rfl

open FvapiSpec.Store.Formats in
/-- A successful startup Visit's cache = the production closure visit over that cache. -/
theorem startup_cache_replay (hash : Hash) (observed : ObjectObservations) (root : ObjectRef)
    (cache : ReadCache) (value : ObjectValue) (reads : List ObjectKey)
    (visited : Visit hash observed [] root (.ok (cache, value)) reads) :
    Fvapi.Store.visitList (Convert.hashBack hash)
      (Fvapi.Store.cacheSource (Convert.cacheBack cache)) [] [Convert.objectBack root] =
      (.ok (Convert.cacheBack cache), reads.map Convert.keyBack) := by
  have replayed := visit_agree hash observed
    (FvapiProof.Store.Formats.cacheObserved (Convert.cacheBack cache)) [] root _ reads visited
    (cache_observed_agree hash observed root cache value reads visited)
  have listed : VisitList hash (FvapiProof.Store.Formats.cacheObserved (Convert.cacheBack cache))
      [] [root] (.ok cache) reads := by
    simpa only [List.append_nil] using (VisitList.cons replayed .nil :
      VisitList hash _ [] [root] (.ok cache) (reads ++ []))
  apply (FvapiProof.Store.Traversal.visit_list_exact (Convert.hashBack hash)
    (Fvapi.Store.cacheSource (Convert.cacheBack cache)) [] [Convert.objectBack root]
    (.ok (Convert.cacheBack cache)) (reads.map Convert.keyBack)).mpr
  have keys : (reads.map Convert.keyBack).map Convert.key = reads := by
    simp only [List.map_map, Function.comp_def, FvapiProof.Store.Formats.key_roundtrip_spec,
      List.map_id']
  have result : ((Except.ok (Convert.cacheBack cache) :
      Except Fvapi.Store.ReadError Fvapi.Store.ReadCache).mapError Convert.error).map
        Convert.cache = .ok cache := by
    simp only [Except.mapError, Except.map, FvapiProof.Store.Formats.cache_roundtrip_spec]
  rw [keys, result, FvapiProof.Store.Formats.hash_roundtrip_spec]
  simp only [List.map_cons, List.map_nil, FvapiProof.Store.Formats.object_roundtrip_spec]
  exact listed

#print axioms startup_cache_replay

end FvapiProof.Store.StartupVisit
