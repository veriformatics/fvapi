import FvapiProof.Store.TraversalWorld

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiProof.Store.Formats

theorem cached_some_key (cache : ReadCache) (key : ObjectKey) (entry : CacheEntry)
    (found : cached cache key = some entry) : entry.key = key := by
  have picked := List.find?_some (p := fun item : CacheEntry => item.key == key)
    (l := cache) (a := entry) found
  change decide (entry.key = key) = true at picked
  exact of_decide_eq_true picked

theorem cached_member (cache : ReadCache) (key : ObjectKey) (entry : CacheEntry)
    (found : cached cache key = some entry) : entry ∈ cache := List.mem_of_find?_eq_some found

theorem cached_blacken (cache : ReadCache) (key other : ObjectKey) :
    cached (blacken cache key) other = (cached cache other).map fun entry =>
      if entry.key = key then { entry with shade := .black } else entry := by
  simp only [cached, blacken, List.find?_map, Function.comp_def, apply_ite, ite_self]

theorem cached_blacken_other (cache : ReadCache) (key other : ObjectKey) (different : other ≠ key) :
    cached (blacken cache key) other = cached cache other := by
  rw [cached_blacken]
  cases found : cached cache other with
  | none => rfl
  | some entry => simp [cached_some_key cache other entry found, different]

def CacheKeeps (before after : ReadCache) : Prop :=
  ∀ key entry, cached before key = some entry → cached after key = some entry

theorem cache_keeps_append (before extra : ReadCache) : CacheKeeps before (before ++ extra) := by
  intro key entry found
  rw [cached_append, found]
  rfl

mutual
theorem visit_cache_keeps (hash : Hash) (observed : ObjectObservations) (cache final : ReadCache)
    (reference : ObjectRef) (value : ObjectValue) (reads : List ObjectKey)
    (trace : Visit hash observed cache reference (.ok (final, value)) reads) :
    CacheKeeps cache final := by
  cases trace with
  | reuse _ _ _ _ => exact fun _ _ h => h
  | @fresh cache final reference bytes value reads _ missing _ _ children =>
    intro key entry found
    have added := cache_keeps_append cache [⟨objectKey reference, bytes, .gray⟩] key entry found
    have kept := visit_list_cache_keeps hash observed _ _ _ _ children key entry added
    have different : key ≠ objectKey reference := by
      intro same
      subst key
      rw [missing] at found
      cases found
    rwa [cached_blacken_other final (objectKey reference) key different]
termination_by (reads.length, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_cons]
  all_goals omega

theorem visit_list_cache_keeps (hash : Hash) (observed : ObjectObservations)
    (cache final : ReadCache) (references : List ObjectRef) (reads : List ObjectKey)
    (trace : VisitList hash observed cache references (.ok final) reads) :
    CacheKeeps cache final := by
  cases references with
  | nil => cases trace; exact fun _ _ h => h
  | cons reference rest =>
    cases trace with
    | cons first remaining =>
      intro key entry found
      exact visit_list_cache_keeps hash observed _ _ rest _ remaining key entry
        (visit_cache_keeps hash observed _ _ _ _ _ first key entry found)
termination_by (reads.length, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.cons.injEq, List.length_cons, List.length_append]
  all_goals omega
end

def Black (cache : ReadCache) (key : ObjectKey) : Prop :=
  ∃ entry, cached cache key = some entry ∧ entry.shade = .black

theorem black_kept (before after : ReadCache) (keeps : CacheKeeps before after) (key : ObjectKey)
    (black : Black before key) : Black after key := by
  obtain ⟨entry, found, shade⟩ := black
  exact ⟨entry, keeps key entry found, shade⟩

theorem black_append_gray (cache : ReadCache) (key query : ObjectKey) (bytes : Bytes) :
    Black (cache ++ [⟨key, bytes, .gray⟩]) query ↔ Black cache query := by
  unfold Black
  rw [cached_append]
  cases found : cached cache query with
  | some entry => rfl
  | none =>
    by_cases same : key = query
    · subst query
      simp [cached, List.find?]
    · have different : (key == query) = false := by
        change decide (key = query) = false
        simp [same]
      simp [cached, List.find?, different]

theorem gray_not_black (cache : ReadCache) (key : ObjectKey) (entry : CacheEntry)
    (found : cached cache key = some entry) (gray : entry.shade = .gray) : ¬ Black cache key := by
  rintro ⟨other, selected, black⟩
  rw [found] at selected
  cases selected
  rw [gray] at black
  cases black

theorem blacken_black (cache : ReadCache) (key query : ObjectKey) (entry : CacheEntry)
    (found : cached cache key = some entry) :
    Black (blacken cache key) query ↔ Black cache query ∨ query = key := by
  by_cases same : query = key
  · subst query
    simp [Black, cached_blacken, found, cached_some_key cache key entry found]
  · simp only [Black, cached_blacken_other cache key query same, same, or_false]

#print axioms visit_cache_keeps
#print axioms visit_list_cache_keeps
#print axioms blacken_black

end FvapiProof.Store.Traversal
