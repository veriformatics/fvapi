import FvapiProof.Store.TraversalClosed

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiProof.Store.Formats

mutual
theorem visit_closed (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) (cache : ReadCache)
    (rank : ObjectKey → Nat) (bound : Nat)
    (good : ClosedCache hash observed world roots cache rank bound)
    (reference : ObjectRef) (reachable : Reachable world roots reference)
    (final : ReadCache) (value : ObjectValue) (reads : List ObjectKey)
    (trace : Visit hash observed cache reference (.ok (final, value)) reads) :
    ∃ nextRank nextBound, ClosedCache hash observed world roots final nextRank nextBound ∧
      Stored hash world reference ∧ Black final (objectKey reference) ∧ ValueAt world
        reference value := by
  cases trace with
  | @reuse cache reference entry value valid found black outcome =>
    have source := good.aligned entry (cached_member cache (objectKey reference) entry found)
    rw [cached_some_key cache (objectKey reference) entry found] at source
    have facts := read_stored hash observed world law reference entry.bytes source value outcome
    exact ⟨rank, bound, good, facts.1, ⟨entry, found, black⟩, facts.2⟩
  | @fresh cache final reference bytes value reads valid missing source outcome children =>
    have facts := read_stored hash observed world law reference bytes source value outcome
    have added := closed_cache_append hash observed world roots cache rank bound good
      reference bytes source facts.1 reachable
    have childReachable : ∀ child ∈ valueEdges value, Reachable world roots child := by
      intro child member
      exact Reachable.child reachable ((value_edges_at world reference value facts.2
        child).mpr member)
    obtain ⟨nextRank, nextBound, closed, selected⟩ := visit_list_closed hash observed world
      law roots
      (cache ++ [⟨objectKey reference, bytes, .gray⟩]) rank bound added (valueEdges value)
      childReachable final reads children
    have gray : cached (cache ++ [⟨objectKey reference, bytes, .gray⟩]) (objectKey reference) =
        some ⟨objectKey reference, bytes, .gray⟩ := by
      rw [cached_append, missing]
      simp [cached, List.find?]
    have retained := visit_list_cache_keeps hash observed _ _ _ _ children _ _ gray
    have finished := closed_cache_finish hash observed world law roots final nextRank nextBound
      closed reference bytes retained facts.1 (by
        intro child edge
        exact selected child ((value_edges_at world reference value facts.2 child).mp edge))
    refine ⟨_, nextBound + 1, finished, facts.1, ?_, facts.2⟩
    exact (blacken_black final _ _ _ retained).mpr (Or.inr rfl)
termination_by (reads.length, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have shape := congrArg List.length
        (show (_ : List ObjectKey) = _ :: reads from by assumption)
      simp only [List.length_cons] at shape
      omega

theorem visit_list_closed (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) (cache : ReadCache)
    (rank : ObjectKey → Nat) (bound : Nat)
    (good : ClosedCache hash observed world roots cache rank bound)
    (references : List ObjectRef)
    (reachable : ∀ reference ∈ references, Reachable world roots reference)
    (final : ReadCache) (reads : List ObjectKey)
    (trace : VisitList hash observed cache references (.ok final) reads) :
    ∃ nextRank nextBound, ClosedCache hash observed world roots final nextRank nextBound ∧
      ∀ reference ∈ references, Stored hash world reference ∧ Black final (objectKey
        reference) := by
  cases references with
  | nil => cases trace; exact ⟨rank, bound, good, by simp⟩
  | cons reference rest =>
    cases trace with
    | cons first remaining =>
      obtain ⟨midRank, midBound, middle, stored, black, _⟩ :=
        visit_closed hash observed world law roots cache rank bound good reference
          (reachable reference (by simp)) _ _ _ first
      obtain ⟨nextRank, nextBound, closed, selected⟩ :=
        visit_list_closed hash observed world law roots _ midRank midBound middle rest
          (fun ref found => reachable ref (by simp [found])) final _ remaining
      refine ⟨nextRank, nextBound, closed, ?_⟩
      intro selectedRef member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨stored, black_kept _ final
          (visit_list_cache_keeps hash observed _ final rest _ remaining) _ black⟩
      · exact selected selectedRef later
termination_by (reads.length, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have consumed := congrArg List.length
        (show (_ : List ObjectKey) = _ ++ _ from by assumption)
      have shape := congrArg List.length
        (show references = reference :: rest from by assumption)
      simp only [List.length_append] at consumed
      simp only [List.length_cons] at shape
      omega
end

theorem closed_reachable (hash : Hash) (observed : ObjectObservations) (world : World)
    (roots : List ObjectRef) (cache : ReadCache) (rank : ObjectKey → Nat) (bound : Nat)
    (good : ClosedCache hash observed world roots cache rank bound)
    (selected : ∀ reference ∈ roots, Stored hash world reference ∧ Black cache (objectKey
      reference))
    (reference : ObjectRef) (reachable : Reachable world roots reference) :
    Stored hash world reference ∧ Black cache (objectKey reference) := by
  induction reachable with
  | root member => exact selected _ member
  | @child parent child reachable edge ih =>
    have facts := (good.ranked parent ih.1 ih.2).2 child edge
    exact ⟨facts.1, facts.2.1⟩

noncomputable def cacheObjects (hash : Hash) (observed : ObjectObservations) (world : World)
    (roots : List ObjectRef) (cache : ReadCache) (rank : ObjectKey → Nat) (bound : Nat)
    (good : ClosedCache hash observed world roots cache rank bound) : List ObjectRef :=
  (cache.attach.map fun entry => Classical.choose (good.rooted entry.1 entry.2)).eraseDups

theorem cache_objects_exact (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) (cache : ReadCache)
    (rank : ObjectKey → Nat) (bound : Nat)
    (good : ClosedCache hash observed world roots cache rank bound)
    (selected : ∀ reference ∈ roots, Stored hash world reference ∧ Black cache (objectKey
      reference))
    (reference : ObjectRef) :
    reference ∈ cacheObjects hash observed world roots cache rank bound good ↔
      Reachable world roots reference := by
  simp only [cacheObjects, List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨entry, _, rfl⟩
    exact (Classical.choose_spec (good.rooted entry.1 entry.2)).2.1
  · intro reachable
    obtain ⟨stored, entry, found, black⟩ :=
      closed_reachable hash observed world roots cache rank bound good selected reference reachable
    have present := cached_member cache (objectKey reference) entry found
    let attached : { entry // entry ∈ cache } := ⟨entry, present⟩
    have chosen := Classical.choose_spec (good.rooted attached.1 attached.2)
    refine ⟨attached, by simp [attached], ?_⟩
    exact stored_same_key hash observed world law _ reference chosen.1 stored
      (chosen.2.2.trans (cached_some_key cache (objectKey reference) entry found))

theorem erase_dups_nodup {α : Type} [BEq α] [LawfulBEq α] (values : List α) :
    values.eraseDups.Nodup := by
  cases values with
  | nil => simp
  | cons head rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · intro member
      have found := List.mem_eraseDups.mp member
      simp at found
    · exact erase_dups_nodup _
termination_by values.length
decreasing_by
  simp_wf
  have length := List.length_filter_le (fun value => !(value == head)) rest
  omega

theorem success_closure (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) (final : ReadCache)
    (reads : List ObjectKey) (trace : VisitList hash observed [] roots (.ok final) reads) :
    ClosureValid hash world roots := by
  obtain ⟨rank, bound, good, selected⟩ := visit_list_closed hash observed world law roots []
    (fun _ => 0) 0 (closed_cache_empty hash observed world roots) roots
    (fun ref member => Reachable.root member) final reads trace
  refine ⟨cacheObjects hash observed world roots final rank bound good, ?_, ?_, ?_,
    (fun reference => rank (objectKey reference)), ?_⟩
  · exact erase_dups_nodup _
  · exact cache_objects_exact hash observed world law roots final rank bound good selected
  · intro reference member
    have reachable := (cache_objects_exact hash observed world law roots final rank bound good
      selected reference).mp member
    exact (closed_reachable hash observed world roots final rank bound good selected reference
      reachable).1
  · intro parent member child edge
    have reachable := (cache_objects_exact hash observed world law roots final rank bound good
      selected parent).mp member
    have facts := closed_reachable hash observed world roots final rank bound good selected parent
      reachable
    exact ((good.ranked parent facts.1 facts.2).2 child edge).2.2

#print axioms visit_closed
#print axioms visit_list_closed
#print axioms success_closure

end FvapiProof.Store.Traversal
