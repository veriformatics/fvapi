import FvapiProof.Store.TraversalTotal
import FvapiSpec.Store.Formats
import FvapiRef.Store.Traversal

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiProof.Store.Formats

def CacheExtends (before after : ReadCache) : Prop :=
  ∀ key bytes, (cached before key).map CacheEntry.bytes = some bytes →
    (cached after key).map CacheEntry.bytes = some bytes

theorem cached_append (before extra : ReadCache) (key : ObjectKey) :
    cached (before ++ extra) key = (cached before key).or (cached extra key) := by
  simp only [cached, List.find?_append]

theorem cached_blacken_bytes (cache : ReadCache) (key other : ObjectKey) :
    (cached (blacken cache key) other).map CacheEntry.bytes =
      (cached cache other).map CacheEntry.bytes := by
  simp only [blacken, cached, List.find?_map, Option.map_map, Function.comp_def,
    apply_ite, ite_self]

theorem cache_extends_refl (cache : ReadCache) : CacheExtends cache cache := fun _ _ h => h

theorem cache_extends_trans (before middle after : ReadCache)
    (left : CacheExtends before middle) (right : CacheExtends middle after) :
    CacheExtends before after := fun key bytes found => right key bytes (left key bytes found)

theorem cache_extends_append (before extra : ReadCache) :
    CacheExtends before (before ++ extra) := by
  intro key bytes found
  rw [cached_append]
  cases selected : cached before key with
  | none => simp [selected] at found
  | some entry => simpa [selected] using found

theorem cache_extends_blacken (cache : ReadCache) (key : ObjectKey) :
    CacheExtends cache (blacken cache key) := by
  intro other bytes found
  rwa [cached_blacken_bytes]

mutual
theorem visit_cache_extends (hash : Hash) (observed : ObjectObservations) (cache final : ReadCache)
    (reference : ObjectRef) (value : ObjectValue) (reads : List ObjectKey)
    (trace : Visit hash observed cache reference (.ok (final, value)) reads) :
    CacheExtends cache final := by
  cases trace with
  | reuse _ _ _ _ => exact cache_extends_refl cache
  | @fresh cache final reference bytes value reads _ _ _ _ children =>
    exact cache_extends_trans cache _ _ (cache_extends_append cache _)
      (cache_extends_trans _ _ _ (visit_list_cache_extends hash observed _ _ _ _ children)
        (cache_extends_blacken final (objectKey reference)))
termination_by (reads.length, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_cons]
  all_goals omega

theorem visit_list_cache_extends (hash : Hash) (observed : ObjectObservations)
    (cache final : ReadCache) (references : List ObjectRef) (reads : List ObjectKey)
    (trace : VisitList hash observed cache references (.ok final) reads) :
    CacheExtends cache final := by
  cases references with
  | nil => cases trace; exact cache_extends_refl cache
  | cons reference rest =>
    cases trace with
    | cons first remaining =>
      exact cache_extends_trans cache _ final
        (visit_cache_extends hash observed _ _ _ _ _ first)
        (visit_list_cache_extends hash observed _ _ rest _ remaining)
termination_by (reads.length, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.cons.injEq, List.length_cons, List.length_append]
  all_goals omega
end

theorem visit_cached_read (hash : Hash) (observed : ObjectObservations) (cache final : ReadCache)
    (reference : ObjectRef) (value : ObjectValue) (reads : List ObjectKey)
    (trace : Visit hash observed cache reference (.ok (final, value)) reads) :
    ∃ bytes, (cached final (objectKey reference)).map CacheEntry.bytes = some bytes ∧
      ObjectRead hash reference (.bytes bytes) (.ok value) := by
  cases trace with
  | reuse _ found _ outcome => exact ⟨_, by simp [found], outcome⟩
  | @fresh cache final reference bytes value reads _ missing _ outcome children =>
    have added :
        (cached (cache ++ [⟨objectKey reference, bytes, .gray⟩])
          (objectKey reference)).map CacheEntry.bytes = some bytes := by
      rw [cached_append, missing]
      simp [cached, List.find?]
    have retained := visit_list_cache_extends hash observed _ _ _ _ children
      (objectKey reference) bytes added
    exact ⟨bytes, by rwa [cached_blacken_bytes], outcome⟩

theorem visit_as_list (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (reference : ObjectRef) (result : Except ReadError (ReadCache × ObjectValue))
    (reads : List ObjectKey) (trace : Visit hash observed cache reference result reads) :
    VisitList hash observed cache [reference] (result.map Prod.fst) reads := by
  cases result with
  | error error => exact VisitList.firstError trace
  | ok final =>
    simpa only [List.append_nil, Except.map] using
      VisitList.cons trace (VisitList.nil (cache := final.1))

theorem visit_execution_back (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (reference : ObjectRef) (result : Except ReadError (ReadCache × ObjectValue))
    (reads : List ObjectKey) (trace : Visit hash observed cache reference result reads) :
    Fvapi.Store.visit (Convert.hashBack hash) (observationsBack observed)
      (Convert.cacheBack cache) (Convert.objectBack reference) =
        (((result.mapError Convert.errorBack).map fun value =>
          (Convert.cacheBack value.1, Convert.valueBack value.2)), reads.map Convert.keyBack) := by
  have listTrace := visit_as_list hash observed cache reference result reads trace
  have execution := (visit_list_back_exact hash observed cache [reference]
    (result.map Prod.fst) reads).mpr listTrace
  simp only [List.map_cons, List.map_nil] at execution
  cases result with
  | error error =>
    simp only [Except.map, Except.mapError] at execution
    simp only [Fvapi.Store.visit, execution, Except.map, Except.mapError]
  | ok final =>
    simp only [Except.map, Except.mapError] at execution
    obtain ⟨bytes, found, outcome⟩ := visit_cached_read hash observed cache final.1
      reference final.2 reads trace
    obtain ⟨entry, selected, same⟩ := Option.map_eq_some_iff.mp found
    have decoded := read_back_exact hash reference (.bytes bytes) (.ok final.2) outcome
    simp only [Convert.sourceBack, Except.mapError, Except.map] at decoded
    simp only [Fvapi.Store.visit, execution, Except.map, Except.mapError, key_back_of_object,
      cached_back_spec, selected, Option.map_some, Convert.cacheEntryBack, same, decoded]

theorem visit_result_roundtrip (result : Except ReadError (ReadCache × ObjectValue)) :
    (((((result.mapError Convert.errorBack).map fun value =>
      (Convert.cacheBack value.1, Convert.valueBack value.2)).mapError Convert.error).map
        fun value => (Convert.cache value.1, Convert.value value.2))) = result := by
  cases result <;> simp [Except.mapError, Except.map]

theorem visit_back_exact (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (reference : ObjectRef) (result : Except ReadError (ReadCache × ObjectValue))
    (reads : List ObjectKey) :
    Fvapi.Store.visit (Convert.hashBack hash) (observationsBack observed)
      (Convert.cacheBack cache) (Convert.objectBack reference) =
        (((result.mapError Convert.errorBack).map fun value =>
          (Convert.cacheBack value.1, Convert.valueBack value.2)), reads.map Convert.keyBack) ↔
      Visit hash observed cache reference result reads := by
  constructor
  · intro same
    obtain ⟨actual, actualReads, trace, _, _⟩ :=
      visit_total hash observed cache [] (seen_empty cache) reference
    have execution := visit_execution_back hash observed cache reference actual actualReads trace
    have paired := execution.symm.trans same
    have resultAt := congrArg (fun result : Except Fvapi.Store.ReadError
        (Fvapi.Store.ReadCache × Fvapi.Store.ObjectValue) =>
      (result.mapError Convert.error).map fun value =>
        (Convert.cache value.1, Convert.value value.2))
        (congrArg Prod.fst paired)
    simp only [visit_result_roundtrip] at resultAt
    have readsAt := keys_back_inj actualReads reads (congrArg Prod.snd paired)
    cases resultAt
    cases readsAt
    exact trace
  · exact visit_execution_back hash observed cache reference result reads

theorem visit_exact (hash : Fvapi.Store.Hash) (observed : Fvapi.Store.ObjectObservations)
    (cache : Fvapi.Store.ReadCache) (reference : Fvapi.Store.ObjectRef)
    (result : Except Fvapi.Store.ReadError (Fvapi.Store.ReadCache × Fvapi.Store.ObjectValue))
    (reads : List Fvapi.Store.ObjectKey) :
    Fvapi.Store.visit hash observed cache reference = (result, reads) ↔
      Visit (Convert.hash hash)
        (fun key => Convert.source (observed (Convert.keyBack key)))
        (Convert.cache cache) (Convert.object reference)
        ((result.mapError Convert.error).map fun value =>
          (Convert.cache value.1, Convert.value value.2)) (reads.map Convert.key) := by
  have sourceRoundTrip :
      observationsBack (fun key => Convert.source (observed (Convert.keyBack key))) = observed := by
    funext key
    simp only [observationsBack, key_roundtrip_prod, source_roundtrip_prod]
  have exact := visit_back_exact (Convert.hash hash)
    (fun key => Convert.source (observed (Convert.keyBack key)))
    (Convert.cache cache) (Convert.object reference)
    ((result.mapError Convert.error).map fun value =>
      (Convert.cache value.1, Convert.value value.2)) (reads.map Convert.key)
  have resultRoundTrip :
      (((result.mapError Convert.error).map fun value =>
        (Convert.cache value.1, Convert.value value.2)).mapError Convert.errorBack).map
          (fun value => (Convert.cacheBack value.1, Convert.valueBack value.2)) = result := by
    cases result <;> simp [Except.mapError, Except.map]
  simpa only [hash_roundtrip_prod, sourceRoundTrip, cache_roundtrip_prod, object_roundtrip_prod,
    List.map_map, Function.comp_def, key_roundtrip_prod, List.map_id', resultRoundTrip] using exact

#print axioms visit_list_exact
#print axioms visit_cache_extends
#print axioms visit_cached_read
#print axioms visit_exact

end FvapiProof.Store.Traversal
