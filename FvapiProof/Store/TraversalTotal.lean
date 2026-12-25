import FvapiProof.Store.Traversal

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiProof.Store.Formats

def FreshKeys (keys : List ObjectKey) : Prop :=
  keys.Nodup ∧ ∀ key ∈ keys, KeyValid key

def Seen (cache : ReadCache) (keys : List ObjectKey) : Prop :=
  FreshKeys keys ∧ ∀ key ∈ keys, key ∈ cache.map CacheEntry.key

theorem seen_empty (cache : ReadCache) : Seen cache [] := by simp [Seen, FreshKeys]

theorem reference_key_valid (reference : ObjectRef) (valid : reference.Valid) :
    KeyValid (objectKey reference) := by
  cases reference <;> exact valid.1

theorem cached_none_absent (cache : ReadCache) (key : ObjectKey)
    (missing : cached cache key = none) : key ∉ cache.map CacheEntry.key := by
  intro present
  obtain ⟨entry, member, same⟩ := List.mem_map.mp present
  have absent := List.find?_eq_none.mp missing entry member
  exact absent (by simp [same])

theorem fresh_keys_add (cache : ReadCache) (seen : List ObjectKey) (key : ObjectKey)
    (known : Seen cache seen) (valid : KeyValid key) (missing : cached cache key = none) :
    FreshKeys (seen ++ [key]) := by
  have absent : key ∉ seen := fun present =>
    cached_none_absent cache key missing (known.2 key present)
  constructor
  · rw [List.nodup_append]
    refine ⟨known.1.1, by simp, ?_⟩
    intro value member other singleton
    simp only [List.mem_singleton] at singleton
    subst other
    intro same
    subst value
    exact absent member
  · intro value member
    rcases List.mem_append.mp member with old | fresh
    · exact known.1.2 value old
    · simpa only [List.mem_singleton.mp fresh] using valid

theorem seen_add (cache : ReadCache) (seen : List ObjectKey) (key : ObjectKey) (bytes : Bytes)
    (known : Seen cache seen) (valid : KeyValid key) (missing : cached cache key = none) :
    Seen (cache ++ [⟨key, bytes, .gray⟩]) (seen ++ [key]) := by
  refine ⟨fresh_keys_add cache seen key known valid missing, ?_⟩
  intro value member
  rw [List.map_append]
  rcases List.mem_append.mp member with old | fresh
  · exact List.mem_append_left _ (known.2 value old)
  · have same := List.mem_singleton.mp fresh
    subst value
    simp

theorem blacken_keys (cache : ReadCache) (key : ObjectKey) :
    (blacken cache key).map CacheEntry.key = cache.map CacheEntry.key := by
  simp only [blacken, List.map_map]
  apply List.map_congr_left
  intro entry _
  by_cases same : entry.key = key <;> simp [same]

theorem seen_blacken (cache : ReadCache) (seen : List ObjectKey) (key : ObjectKey)
    (known : Seen cache seen) : Seen (blacken cache key) seen := by
  refine ⟨known.1, ?_⟩
  intro value present
  rw [blacken_keys]
  exact known.2 value present

theorem object_read_ok_bytes (hash : Hash) (reference : ObjectRef) (source : SourceRead)
    (value : ObjectValue) (outcome : ObjectRead hash reference source (.ok value)) :
    ∃ bytes, source = .bytes bytes := by
  have decoded := object_outcome_decoder outcome
  cases source with
  | bytes bytes => exact ⟨bytes, rfl⟩
  | missing | wrongNode | io operation errno secondary =>
    by_cases valid : reference.Valid <;>
      simp [Convert.read, Fvapi.Store.readObject, Convert.sourceBack, valid,
        Except.map, Except.mapError] at decoded

set_option exponentiation.threshold 1024 in
mutual
theorem visit_total (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (seen : List ObjectKey) (known : Seen cache seen) (reference : ObjectRef) :
    ∃ result reads, Visit hash observed cache reference result reads ∧
      FreshKeys (seen ++ reads) ∧
      ∀ final value, result = .ok (final, value) → Seen final (seen ++ reads) := by
  by_cases valid : reference.Valid
  · cases found : cached cache (objectKey reference) with
    | some entry =>
      have outcome := read_object_outcome hash reference (.bytes entry.bytes)
      cases decoded : Convert.read hash reference (.bytes entry.bytes) with
      | error error =>
        refine ⟨.error error, [], Visit.cacheError valid found (decoded ▸ outcome), ?_, ?_⟩
        · simpa using known.1
        · intros; contradiction
      | ok value =>
        cases shade : entry.shade with
        | gray =>
          refine ⟨.error (.corrupt .graph), [], Visit.cycle valid found shade
            (decoded ▸ outcome), ?_, ?_⟩
          · simpa using known.1
          · intros; contradiction
        | black =>
          refine ⟨.ok (cache, value), [], Visit.reuse valid found shade
            (decoded ▸ outcome), ?_, ?_⟩
          · simpa using known.1
          · intro final actual same
            cases same
            simpa using known
    | none =>
      have keyValid := reference_key_valid reference valid
      have fresh := fresh_keys_add cache seen (objectKey reference) known keyValid found
      have smaller : seen.length < 2 ^ 513 := by
        have bound := fresh_key_bound (seen ++ [objectKey reference]) fresh.1 fresh.2
        simp only [List.length_append, List.length_singleton] at bound
        omega
      have outcome := read_object_outcome hash reference (observed (objectKey reference))
      cases decoded : Convert.read hash reference (observed (objectKey reference)) with
      | error error =>
        refine ⟨.error error, [objectKey reference],
          Visit.firstError valid found (decoded ▸ outcome), fresh, ?_⟩
        intros; contradiction
      | ok value =>
        have outcome' : ObjectRead hash reference (observed (objectKey reference)) (.ok value) :=
          decoded ▸ outcome
        obtain ⟨bytes, source⟩ := object_read_ok_bytes hash reference _ value outcome'
        have known' := seen_add cache seen (objectKey reference) bytes known keyValid found
        obtain ⟨result, reads, trace, fresh, after⟩ := visit_list_total hash observed
          (cache ++ [⟨objectKey reference, bytes, .gray⟩])
          (seen ++ [objectKey reference]) known' (valueEdges value)
        cases result with
        | error error =>
          refine ⟨.error error, objectKey reference :: reads,
            Visit.childError valid found source (source ▸ outcome') trace, ?_, ?_⟩
          · simpa only [List.append_assoc, List.singleton_append] using fresh
          · intros; contradiction
        | ok final =>
          refine ⟨.ok (blacken final (objectKey reference), value), objectKey reference :: reads,
            Visit.fresh valid found source (source ▸ outcome') trace, ?_, ?_⟩
          · simpa only [List.append_assoc, List.singleton_append] using fresh
          · intro final' value' same
            cases same
            have checked := seen_blacken final _ (objectKey reference) (after final rfl)
            simpa only [List.append_assoc, List.singleton_append] using checked
  · refine ⟨.error (.corrupt .reference), [], Visit.invalid valid, ?_, ?_⟩
    · simpa using known.1
    · intros; contradiction
termination_by (2 ^ 513 - seen.length, 0)
decreasing_by all_goals simp_wf; omega

theorem visit_list_total (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (seen : List ObjectKey) (known : Seen cache seen) (references : List ObjectRef) :
    ∃ result reads, VisitList hash observed cache references result reads ∧
      FreshKeys (seen ++ reads) ∧
      ∀ final, result = .ok final → Seen final (seen ++ reads) := by
  cases references with
  | nil =>
    refine ⟨.ok cache, [], VisitList.nil, ?_, ?_⟩
    · simpa using known.1
    · intro final same
      cases same
      simpa using known
  | cons reference rest =>
    obtain ⟨result, firstReads, first, fresh, after⟩ :=
      visit_total hash observed cache seen known reference
    cases result with
    | error error =>
      refine ⟨.error error, firstReads, VisitList.firstError first, fresh, ?_⟩
      intros; contradiction
    | ok next =>
      have known' := after next.1 next.2 rfl
      obtain ⟨result, restReads, remaining, fresh, after⟩ :=
        visit_list_total hash observed next.1 (seen ++ firstReads) known' rest
      refine ⟨result, firstReads ++ restReads, ?_, ?_, ?_⟩
      · cases result with
        | error error => exact VisitList.restError first remaining
        | ok final => exact VisitList.cons first remaining
      · simpa only [List.append_assoc] using fresh
      · intro final accepted
        simpa only [List.append_assoc] using after final accepted
termination_by (2 ^ 513 - seen.length, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have shape := congrArg List.length
        (show references = reference :: rest from by assumption)
      simp only [List.length_cons] at shape
      have length := List.length_append seen firstReads
      omega
end

theorem after_reads_nil (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (result : Except ReadError ReadCache) (reads : List ObjectKey) :
    afterReads hash observed fuel result reads [] [] =
      ((result.mapError Convert.errorBack).map Convert.cacheBack, reads.map Convert.keyBack) := by
  cases result <;> simp [afterReads, Fvapi.Store.traverse, Except.map, Except.mapError]

theorem cache_result_roundtrip (result : Except ReadError ReadCache) :
    ((((result.mapError Convert.errorBack).map Convert.cacheBack).mapError Convert.error).map
      Convert.cache) = result := by
  cases result <;> simp [Except.mapError, Except.map]

theorem cache_result_back_inj (left right : Except ReadError ReadCache)
    (same : (left.mapError Convert.errorBack).map Convert.cacheBack =
      (right.mapError Convert.errorBack).map Convert.cacheBack) : left = right := by
  have mapped := congrArg (fun result : Except Fvapi.Store.ReadError Fvapi.Store.ReadCache =>
    (result.mapError Convert.error).map Convert.cache) same
  simpa only [cache_result_roundtrip] using mapped

theorem keys_back_inj (left right : List ObjectKey)
    (same : left.map Convert.keyBack = right.map Convert.keyBack) : left = right := by
  have mapped := congrArg (List.map Convert.key) same
  simpa only [List.map_map, Function.comp_def, key_roundtrip_spec, List.map_id'] using mapped

theorem visit_list_deterministic (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (references : List ObjectRef) (left right : Except ReadError ReadCache)
    (leftReads rightReads : List ObjectKey)
    (hl : VisitList hash observed cache references left leftReads)
    (hr : VisitList hash observed cache references right rightReads) :
    left = right ∧ leftReads = rightReads := by
  have l := visit_list_execution hash observed cache references left leftReads hl
    (leftReads.length + rightReads.length) (by omega) [] []
  have r := visit_list_execution hash observed cache references right rightReads hr
    (leftReads.length + rightReads.length) (by omega) [] []
  have same := l.symm.trans r
  rw [after_reads_nil, after_reads_nil] at same
  exact ⟨cache_result_back_inj left right (congrArg Prod.fst same),
    keys_back_inj leftReads rightReads (congrArg Prod.snd same)⟩

theorem visit_list_realization (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (references : List ObjectRef) :
    ∃ result reads, VisitList hash observed cache references result reads ∧
      Fvapi.Store.visitList (Convert.hashBack hash) (observationsBack observed)
        (Convert.cacheBack cache) (references.map Convert.objectBack) =
          ((result.mapError Convert.errorBack).map Convert.cacheBack,
            reads.map Convert.keyBack) := by
  obtain ⟨result, reads, trace, fresh, _⟩ :=
    visit_list_total hash observed cache [] (seen_empty cache) references
  have fresh' : FreshKeys reads := by simpa only [List.nil_append] using fresh
  have budget := fresh_key_budget reads fresh'.1 fresh'.2
  have execution := visit_list_execution hash observed cache references result reads trace
    Fvapi.Store.addressKeyBudget (by omega) [] []
  rw [after_reads_nil] at execution
  refine ⟨result, reads, trace, ?_⟩
  simpa only [Fvapi.Store.visitList, List.map_map, Function.comp_def, List.append_nil]
    using execution

theorem visit_list_back_exact (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (references : List ObjectRef) (result : Except ReadError ReadCache) (reads : List ObjectKey) :
    Fvapi.Store.visitList (Convert.hashBack hash) (observationsBack observed)
      (Convert.cacheBack cache) (references.map Convert.objectBack) =
        ((result.mapError Convert.errorBack).map Convert.cacheBack, reads.map Convert.keyBack) ↔
      VisitList hash observed cache references result reads := by
  obtain ⟨actual, actualReads, trace, execution⟩ :=
    visit_list_realization hash observed cache references
  constructor
  · intro same
    have paired := execution.symm.trans same
    have resultAt := cache_result_back_inj actual result (congrArg Prod.fst paired)
    have readsAt := keys_back_inj actualReads reads (congrArg Prod.snd paired)
    cases resultAt
    cases readsAt
    exact trace
  · intro given
    obtain ⟨rfl, rfl⟩ := visit_list_deterministic hash observed cache references actual result
      actualReads reads trace given
    exact execution

theorem visit_list_exact (hash : Fvapi.Store.Hash) (observed : Fvapi.Store.ObjectObservations)
    (cache : Fvapi.Store.ReadCache) (references : List Fvapi.Store.ObjectRef)
    (result : Except Fvapi.Store.ReadError Fvapi.Store.ReadCache)
    (reads : List Fvapi.Store.ObjectKey) :
    Fvapi.Store.visitList hash observed cache references = (result, reads) ↔
      VisitList (Convert.hash hash)
        (fun key => Convert.source (observed (Convert.keyBack key)))
        (Convert.cache cache) (references.map Convert.object)
        ((result.mapError Convert.error).map Convert.cache) (reads.map Convert.key) := by
  have sourceRoundTrip :
      observationsBack (fun key => Convert.source (observed (Convert.keyBack key))) = observed := by
    funext key
    simp only [observationsBack, key_roundtrip_prod, source_roundtrip_prod]
  have exact := visit_list_back_exact (Convert.hash hash)
    (fun key => Convert.source (observed (Convert.keyBack key)))
    (Convert.cache cache) (references.map Convert.object)
    ((result.mapError Convert.error).map Convert.cache) (reads.map Convert.key)
  have resultRoundTrip :
      ((((result.mapError Convert.error).map Convert.cache).mapError Convert.errorBack).map
        Convert.cacheBack) = result := by
    cases result <;> simp [Except.mapError, Except.map]
  simpa only [hash_roundtrip_prod, sourceRoundTrip, cache_roundtrip_prod, List.map_map,
    Function.comp_def, object_roundtrip_prod, key_roundtrip_prod, List.map_id', resultRoundTrip]
    using exact

#print axioms visit_list_exact
#print axioms visit_list_realization
#print axioms visit_total
#print axioms visit_list_total

end FvapiProof.Store.Traversal
