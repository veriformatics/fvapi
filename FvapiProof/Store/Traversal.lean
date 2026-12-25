import FvapiProof.Store.TraversalBudget
import FvapiProof.Store.Formats.Graph

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiProof.Store.Formats

def observationsBack (observed : ObjectObservations) : Fvapi.Store.ObjectObservations :=
  fun key => Convert.sourceBack (observed (Convert.key key))

theorem read_result_roundtrip (result : Except Fvapi.Store.ReadError Fvapi.Store.ObjectValue) :
    ((((result.mapError Convert.error).map Convert.value).mapError Convert.errorBack).map
      Convert.valueBack) = result := by
  cases result <;> simp [Except.map, Except.mapError]

theorem read_back_exact (hash : Hash) (reference : ObjectRef) (source : SourceRead)
    (result : Except ReadError ObjectValue) (outcome : ObjectRead hash reference source result) :
    Fvapi.Store.readObject (Convert.hashBack hash) (Convert.objectBack reference)
      (Convert.sourceBack source) =
        (result.mapError Convert.errorBack).map Convert.valueBack := by
  have exact := congrArg (fun output : Except ReadError ObjectValue =>
    (output.mapError Convert.errorBack).map Convert.valueBack) (object_outcome_decoder outcome)
  simpa only [Convert.read, read_result_roundtrip] using exact

theorem cached_back_spec (cache : ReadCache) (key : ObjectKey) :
    Fvapi.Store.cached (Convert.cacheBack cache) (Convert.keyBack key) =
      (cached cache key).map Convert.cacheEntryBack := by
  have exact := congrArg (Option.map Convert.cacheEntryBack)
    (cached_exact (Convert.cacheBack cache) (Convert.keyBack key))
  simpa only [cache_roundtrip_spec, key_roundtrip_spec, Option.map_map, Function.comp_def,
    cache_entry_roundtrip_prod, Option.map_id'] using exact

theorem key_back_eq (left right : ObjectKey) :
    Convert.keyBack left = Convert.keyBack right ↔ left = right := by
  constructor
  · intro same
    simpa only [key_roundtrip_spec] using congrArg Convert.key same
  · intro same
    rw [same]

theorem blacken_back_exact (cache : ReadCache) (key : ObjectKey) :
    Convert.cacheBack (blacken cache key) =
      Fvapi.Store.blacken (Convert.cacheBack cache) (Convert.keyBack key) := by
  simp only [Convert.cacheBack, blacken, Fvapi.Store.blacken, List.map_map]
  apply List.map_congr_left
  intro entry _
  by_cases same : entry.key = key <;>
    simp [Convert.cacheEntryBack, key_back_eq, same, Convert.shadeBack]

theorem value_edges_back (value : ObjectValue) :
    Fvapi.Store.valueEdges (Convert.valueBack value) =
      (valueEdges value).map Convert.objectBack := by
  cases value with
  | blob bytes => rfl
  | record kind payload =>
    have mapped := congrArg (List.map Convert.objectBack)
      (payload_edges_exact (Convert.kindBack kind) payload)
    simpa only [Fvapi.Store.valueEdges, Convert.valueBack, valueEdges, kind_roundtrip_spec,
      List.map_map, Function.comp_def, object_roundtrip_prod, List.map_id'] using mapped

theorem observed_back (observed : ObjectObservations) (reference : ObjectRef) :
    observationsBack observed (Fvapi.Store.objectKey (Convert.objectBack reference)) =
      Convert.sourceBack (observed (objectKey reference)) := by
  simp only [observationsBack, key_back_of_object, key_roundtrip_spec]

def afterReads (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (result : Except ReadError ReadCache) (reads : List ObjectKey)
    (tasks : List Fvapi.Store.VisitTask) (readsRev : List Fvapi.Store.ObjectKey) :
    Except Fvapi.Store.ReadError Fvapi.Store.ReadCache × List Fvapi.Store.ObjectKey :=
  match result with
  | .error error => (.error (Convert.errorBack error),
      readsRev.reverse ++ reads.map Convert.keyBack)
  | .ok cache => Fvapi.Store.traverse (Convert.hashBack hash) (observationsBack observed)
      (fuel - reads.length) (Convert.cacheBack cache) tasks
      ((reads.map Convert.keyBack).reverse ++ readsRev)

theorem finish_step (hash : Fvapi.Store.Hash) (observed : Fvapi.Store.ObjectObservations)
    (fuel : Nat) (cache : Fvapi.Store.ReadCache) (key : Fvapi.Store.ObjectKey)
    (tasks : List Fvapi.Store.VisitTask) (readsRev : List Fvapi.Store.ObjectKey) :
    Fvapi.Store.traverse hash observed fuel cache (.finish key :: tasks) readsRev =
      Fvapi.Store.traverse hash observed fuel (Fvapi.Store.blacken cache key) tasks readsRev := by
  rw [Fvapi.Store.traverse]

mutual
theorem visit_execution (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (reference : ObjectRef) (result : Except ReadError (ReadCache × ObjectValue))
    (reads : List ObjectKey) (trace : Visit hash observed cache reference result reads)
    (fuel : Nat) (enough : reads.length ≤ fuel) (tasks : List Fvapi.Store.VisitTask)
    (readsRev : List Fvapi.Store.ObjectKey) :
    Fvapi.Store.traverse (Convert.hashBack hash) (observationsBack observed) fuel
      (Convert.cacheBack cache) (.enter (Convert.objectBack reference) :: tasks) readsRev =
        afterReads hash observed fuel (result.map Prod.fst) reads tasks readsRev := by
  cases trace with
  | invalid invalid =>
    rw [Fvapi.Store.traverse]
    simp [object_valid, invalid, afterReads, Convert.errorBack, Convert.stageBack, Except.map]
  | cacheError valid found outcome =>
    have decoded := read_back_exact hash reference _ _ outcome
    simp only [Convert.sourceBack, Except.map, Except.mapError] at decoded
    rw [Fvapi.Store.traverse]
    simp only [object_valid, valid, not_true_eq_false, ite_false, key_back_of_object,
      cached_back_spec, found, Option.map_some, Convert.cacheEntryBack,
      decoded, afterReads, Except.map, List.map_nil, List.append_nil]
  | cycle valid found gray outcome =>
    have decoded := read_back_exact hash reference _ _ outcome
    simp only [Convert.sourceBack, Except.map, Except.mapError] at decoded
    rw [Fvapi.Store.traverse]
    simp only [object_valid, valid, not_true_eq_false, ite_false, key_back_of_object,
      cached_back_spec, found, Option.map_some, Convert.cacheEntryBack,
      decoded, gray, Convert.shadeBack, ite_true, afterReads, Except.map,
      Convert.errorBack, Convert.stageBack, List.map_nil, List.append_nil]
  | reuse valid found black outcome =>
    have decoded := read_back_exact hash reference _ _ outcome
    simp only [Convert.sourceBack, Except.map, Except.mapError] at decoded
    rw [Fvapi.Store.traverse]
    simp only [object_valid, valid, not_true_eq_false, ite_false, key_back_of_object,
      cached_back_spec, found, Option.map_some, Convert.cacheEntryBack,
      decoded, black, Convert.shadeBack, reduceCtorEq, afterReads, Except.map,
      List.map_nil, List.length_nil, Nat.sub_zero, List.reverse_nil,
      List.nil_append]
  | firstError valid missing outcome =>
    have decoded := read_back_exact hash reference _ _ outcome
    simp only [Convert.sourceBack, Except.map, Except.mapError] at decoded
    rw [Fvapi.Store.traverse]
    simp only [object_valid, valid, not_true_eq_false, ite_false, key_back_of_object,
      cached_back_spec, missing, Option.map_none, observationsBack, key_roundtrip_spec,
      Convert.sourceBack, decoded, afterReads, Except.map, List.map_cons, List.map_nil,
      List.reverse_cons]
  | @childError cache reference bytes value error reads valid missing source outcome children =>
    have decoded := read_back_exact hash reference _ _ outcome
    simp only [Convert.sourceBack, Except.map, Except.mapError] at decoded
    cases fuel with
    | zero => simp at enough
    | succ remaining =>
      have child := visit_list_execution hash observed _ _ _ _ children remaining
        (by simp only [List.length_cons] at enough; omega)
        (.finish (Convert.keyBack (objectKey reference)) :: tasks)
        (Convert.keyBack (objectKey reference) :: readsRev)
      rw [Fvapi.Store.traverse]
      simp only [object_valid, valid, not_true_eq_false, ite_false, key_back_of_object,
        cached_back_spec, missing, Option.map_none, observationsBack, key_roundtrip_spec,
        source, Convert.sourceBack, decoded, Except.map, value_edges_back,
        List.map_map, Function.comp_def]
      simpa only [Convert.cacheBack, List.map_append, List.map_cons, List.map_nil,
        Convert.cacheEntryBack, Convert.shadeBack, afterReads, Except.map,
        List.reverse_cons, List.map_cons, List.append_assoc, List.singleton_append] using child
  | @fresh cache final reference bytes value reads valid missing source outcome children =>
    have decoded := read_back_exact hash reference _ _ outcome
    simp only [Convert.sourceBack, Except.map, Except.mapError] at decoded
    cases fuel with
    | zero => simp at enough
    | succ remaining =>
      have child := visit_list_execution hash observed _ _ _ _ children remaining
        (by simp only [List.length_cons] at enough; omega)
        (.finish (Convert.keyBack (objectKey reference)) :: tasks)
        (Convert.keyBack (objectKey reference) :: readsRev)
      rw [Fvapi.Store.traverse]
      simp only [object_valid, valid, not_true_eq_false, ite_false, key_back_of_object,
        cached_back_spec, missing, Option.map_none, observationsBack, key_roundtrip_spec,
        source, Convert.sourceBack, decoded, Except.map, value_edges_back,
        List.map_map, Function.comp_def]
      simp only [afterReads, finish_step, ← blacken_back_exact] at child
      simpa only [Convert.cacheBack, List.map_append, List.map_cons, List.map_nil,
        Convert.cacheEntryBack, Convert.shadeBack, afterReads, Except.map,
        List.length_cons, List.reverse_cons, List.map_cons, List.append_assoc,
        List.singleton_append, Nat.add_sub_add_right] using child
termination_by (fuel, 0)
decreasing_by all_goals simp_wf; omega

theorem visit_list_execution (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (references : List ObjectRef) (result : Except ReadError ReadCache) (reads : List ObjectKey)
    (trace : VisitList hash observed cache references result reads)
    (fuel : Nat) (enough : reads.length ≤ fuel) (tasks : List Fvapi.Store.VisitTask)
    (readsRev : List Fvapi.Store.ObjectKey) :
    Fvapi.Store.traverse (Convert.hashBack hash) (observationsBack observed) fuel
      (Convert.cacheBack cache)
      (references.map (fun reference => .enter (Convert.objectBack reference)) ++ tasks) readsRev =
        afterReads hash observed fuel result reads tasks readsRev := by
  cases references with
  | nil => cases trace; simp [afterReads]
  | cons reference rest =>
    cases trace with
    | firstError first =>
      simpa only [List.map_cons, List.cons_append, afterReads, Except.map] using
        visit_execution hash observed _ _ _ _ first fuel enough
          (rest.map (fun reference => .enter (Convert.objectBack reference)) ++ tasks) readsRev
    | @restError cache next _ _ value error firstReads restReads first remaining =>
      have firstStep := visit_execution hash observed _ _ _ _ first fuel
        (by simp only [List.length_append] at enough; omega)
        (rest.map (fun reference => .enter (Convert.objectBack reference)) ++ tasks) readsRev
      have restStep := visit_list_execution hash observed _ _ _ _ remaining
        (fuel - firstReads.length) (by simp only [List.length_append] at enough; omega) tasks
        ((firstReads.map Convert.keyBack).reverse ++ readsRev)
      simp only [afterReads, Except.map] at firstStep restStep
      rw [List.map_cons, List.cons_append, firstStep, restStep]
      simp [afterReads, List.map_append, List.reverse_append, List.append_assoc]
    | @cons cache next final _ _ value firstReads restReads first remaining =>
      have firstStep := visit_execution hash observed _ _ _ _ first fuel
        (by simp only [List.length_append] at enough; omega)
        (rest.map (fun reference => .enter (Convert.objectBack reference)) ++ tasks) readsRev
      have restStep := visit_list_execution hash observed _ _ _ _ remaining
        (fuel - firstReads.length) (by simp only [List.length_append] at enough; omega) tasks
        ((firstReads.map Convert.keyBack).reverse ++ readsRev)
      simp only [afterReads, Except.map] at firstStep restStep
      rw [List.map_cons, List.cons_append, firstStep, restStep]
      simp [afterReads, List.map_append, List.reverse_append, List.append_assoc, Nat.sub_sub]
termination_by (fuel, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have shape := congrArg List.length
        (show references = reference :: rest from by assumption)
      simp only [List.length_cons] at shape
      omega
end

#print axioms visit_execution
#print axioms visit_list_execution
#print axioms read_back_exact
#print axioms blacken_back_exact
#print axioms value_edges_back

end FvapiProof.Store.Traversal
