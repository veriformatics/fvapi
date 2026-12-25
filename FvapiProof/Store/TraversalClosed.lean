import FvapiProof.Store.TraversalKeep

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiProof.Store.Formats

structure ClosedCache (hash : Hash) (observed : ObjectObservations) (world : World)
    (roots : List ObjectRef) (cache : ReadCache) (rank : ObjectKey → Nat) (bound : Nat) : Prop where
  aligned : ∀ entry ∈ cache, observed entry.key = .bytes entry.bytes
  rooted : ∀ entry ∈ cache, ∃ reference,
    Stored hash world reference ∧ Reachable world roots reference ∧ objectKey reference = entry.key
  ranked : ∀ reference, Stored hash world reference → Black cache (objectKey reference) →
    rank (objectKey reference) ≤ bound ∧
    ∀ child, Edge world reference child → Stored hash world child ∧
      Black cache (objectKey child) ∧ rank (objectKey child) < rank (objectKey reference)

theorem closed_cache_empty (hash : Hash) (observed : ObjectObservations) (world : World)
    (roots : List ObjectRef) : ClosedCache hash observed world roots [] (fun _ => 0) 0 := by
  constructor
  · simp
  · simp
  · intro reference stored black
    simp [Black, cached] at black

theorem closed_cache_append (hash : Hash) (observed : ObjectObservations) (world : World)
    (roots : List ObjectRef) (cache : ReadCache) (rank : ObjectKey → Nat) (bound : Nat)
    (good : ClosedCache hash observed world roots cache rank bound)
    (reference : ObjectRef) (bytes : Bytes) (source : observed (objectKey reference) = .bytes bytes)
    (stored : Stored hash world reference) (reachable : Reachable world roots reference) :
    ClosedCache hash observed world roots (cache ++ [⟨objectKey reference, bytes, .gray⟩])
      rank bound := by
  constructor
  · intro entry member
    rcases List.mem_append.mp member with old | fresh
    · exact good.aligned entry old
    · have same := List.mem_singleton.mp fresh
      cases same
      exact source
  · intro entry member
    rcases List.mem_append.mp member with old | fresh
    · exact good.rooted entry old
    · have same := List.mem_singleton.mp fresh
      cases same
      exact ⟨reference, stored, reachable, rfl⟩
  · intro selected stored black
    obtain ⟨bounded, children⟩ := good.ranked selected stored
      ((black_append_gray cache (objectKey reference) (objectKey selected) bytes).mp black)
    refine ⟨bounded, ?_⟩
    intro child edge
    obtain ⟨stored, black, lower⟩ := children child edge
    exact ⟨stored, (black_append_gray _ _ _ _).mpr black, lower⟩

theorem closed_cache_finish (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) (cache : ReadCache)
    (rank : ObjectKey → Nat) (bound : Nat)
    (good : ClosedCache hash observed world roots cache rank bound)
    (reference : ObjectRef) (bytes : Bytes)
    (gray : cached cache (objectKey reference) = some ⟨objectKey reference, bytes, .gray⟩)
    (stored : Stored hash world reference)
    (children : ∀ child, Edge world reference child → Stored hash world child ∧
      Black cache (objectKey child)) :
    ClosedCache hash observed world roots (blacken cache (objectKey reference))
      (fun key => if key = objectKey reference then bound + 1 else rank key) (bound + 1) := by
  have absent : ¬ Black cache (objectKey reference) := gray_not_black _ _ _ gray rfl
  have different (key : ObjectKey) (black : Black cache key) : key ≠ objectKey reference := by
    intro same
    exact absent (same ▸ black)
  constructor
  · intro entry member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    by_cases same : original.key = objectKey reference <;>
      simpa only [same, ite_true, ite_false] using good.aligned original present
  · intro entry member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨selected, selectedStored, selectedReachable, key⟩ := good.rooted original present
    refine ⟨selected, selectedStored, selectedReachable, ?_⟩
    by_cases same : original.key = objectKey reference <;>
      simpa only [same, ite_true, ite_false] using key
  · intro selected selectedStored black
    rcases (blacken_black cache (objectKey reference) (objectKey selected) _ gray).mp black with
      old | fresh
    · have bounded := good.ranked selected selectedStored old
      refine ⟨?_, ?_⟩
      · simp only [different _ old, ite_false]
        omega
      · intro child edge
        obtain ⟨childStored, childBlack, lower⟩ := bounded.2 child edge
        refine ⟨childStored, (blacken_black _ _ _ _ gray).mpr (Or.inl childBlack), ?_⟩
        simpa only [different _ childBlack, different _ old, ite_false] using lower
    · have same := stored_same_key hash observed world law selected reference
        selectedStored stored fresh
      subst selected
      refine ⟨by simp, ?_⟩
      intro child edge
      obtain ⟨childStored, childBlack⟩ := children child edge
      have bounded := (good.ranked child childStored childBlack).1
      refine ⟨childStored, (blacken_black _ _ _ _ gray).mpr (Or.inl childBlack), ?_⟩
      simp only [different _ childBlack, ite_false, ite_true]
      omega

#print axioms closed_cache_finish

end FvapiProof.Store.Traversal
