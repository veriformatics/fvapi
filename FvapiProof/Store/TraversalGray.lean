import FvapiProof.Store.TraversalSound

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiProof.Store.Formats

def Gray (cache : ReadCache) (key : ObjectKey) : Prop :=
  ∃ entry, cached cache key = some entry ∧ entry.shade = .gray

theorem gray_append_other (cache : ReadCache) (key query : ObjectKey) (bytes : Bytes)
    (different : query ≠ key) : Gray (cache ++ [⟨key, bytes, .gray⟩]) query ↔ Gray cache query := by
  unfold Gray
  rw [cached_append]
  have unequal : (key == query) = false := by
    change decide (key = query) = false
    simp [Ne.symm different]
  simp [cached, List.find?, unequal]

theorem gray_blacken_other (cache : ReadCache) (key query : ObjectKey) :
    Gray (blacken cache key) query → query ≠ key ∧ Gray cache query := by
  intro gray
  by_cases same : query = key
  · subst query
    obtain ⟨entry, found, shade⟩ := gray
    rw [cached_blacken] at found
    obtain ⟨original, selected, same⟩ := Option.map_eq_some_iff.mp found
    have keyAt := cached_some_key cache key original selected
    simp only [keyAt, ite_true] at same
    cases same
    cases shade
  · refine ⟨same, ?_⟩
    simpa only [Gray, cached_blacken_other cache key query same] using gray

mutual
theorem visit_gray_reflect (hash : Hash) (observed : ObjectObservations) (cache final : ReadCache)
    (reference : ObjectRef) (value : ObjectValue) (reads : List ObjectKey)
    (trace : Visit hash observed cache reference (.ok (final, value)) reads)
    (key : ObjectKey) (gray : Gray final key) : Gray cache key := by
  cases trace with
  | reuse _ _ _ _ => exact gray
  | @fresh cache final reference bytes value reads _ _ _ _ children =>
    obtain ⟨different, gray⟩ := gray_blacken_other final (objectKey reference) key gray
    have original := visit_list_gray_reflect hash observed _ _ _ _ children key gray
    exact (gray_append_other cache (objectKey reference) key bytes different).mp original
termination_by (reads.length, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_cons]
  all_goals omega

theorem visit_list_gray_reflect (hash : Hash) (observed : ObjectObservations)
    (cache final : ReadCache) (references : List ObjectRef) (reads : List ObjectKey)
    (trace : VisitList hash observed cache references (.ok final) reads)
    (key : ObjectKey) (gray : Gray final key) : Gray cache key := by
  cases references with
  | nil => cases trace; exact gray
  | cons reference rest =>
    cases trace with
    | cons first remaining =>
      exact visit_gray_reflect hash observed _ _ _ _ _ first key
        (visit_list_gray_reflect hash observed _ final rest _ remaining key gray)
termination_by (reads.length, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.cons.injEq, List.length_cons, List.length_append]
  all_goals omega
end

def GrayAbove (hash : Hash) (world : World) (rank : ObjectRef → Nat) (cache : ReadCache)
    (limit : Nat) : Prop :=
  ∀ reference, Stored hash world reference → Gray cache (objectKey reference) → limit ≤ rank
    reference

theorem gray_above_kept (hash : Hash) (observed : ObjectObservations) (world : World)
    (rank : ObjectRef → Nat) (cache final : ReadCache) (references : List ObjectRef)
    (reads : List ObjectKey) (trace : VisitList hash observed cache references (.ok final) reads)
    (limit : Nat) (above : GrayAbove hash world rank cache limit) :
    GrayAbove hash world rank final limit := by
  intro reference stored gray
  exact above reference stored
    (visit_list_gray_reflect hash observed cache final references reads trace _ gray)

theorem gray_above_append (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (rank : ObjectRef → Nat) (cache : ReadCache)
    (limit : Nat) (above : GrayAbove hash world rank cache limit)
    (reference : ObjectRef) (stored : Stored hash world reference) (lower : rank reference < limit)
    (bytes : Bytes) :
    GrayAbove hash world rank (cache ++ [⟨objectKey reference, bytes, .gray⟩]) (rank
      reference) := by
  intro selected selectedStored gray
  by_cases same : objectKey selected = objectKey reference
  · have identity := stored_same_key hash observed world law selected reference selectedStored
      stored same
    cases identity
    exact Nat.le_refl _
  · have original := (gray_append_other cache _ _ bytes same).mp gray
    have bounded := above selected selectedStored original
    omega

#print axioms visit_gray_reflect
#print axioms visit_list_gray_reflect
#print axioms gray_above_append

end FvapiProof.Store.Traversal
