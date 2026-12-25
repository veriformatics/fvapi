import FvapiProof.Store.TraversalGray

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiProof.Store.Formats

structure RankedClosure (hash : Hash) (world : World) (roots : List ObjectRef)
    (rank : ObjectRef → Nat) : Prop where
  stored : ∀ reference, Reachable world roots reference → Stored hash world reference
  lower : ∀ parent, Reachable world roots parent →
    ∀ child, Edge world parent child → rank child < rank parent

mutual
theorem visit_rank_complete (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) (rank : ObjectRef → Nat)
    (closure : RankedClosure hash world roots rank) (cache : ReadCache)
    (finishRank : ObjectKey → Nat) (bound : Nat)
    (good : ClosedCache hash observed world roots cache finishRank bound)
    (limit : Nat) (above : GrayAbove hash world rank cache limit)
    (reference : ObjectRef) (reachable : Reachable world roots reference)
    (lower : rank reference < limit) :
    ∃ final value reads, Visit hash observed cache reference (.ok (final, value)) reads := by
  have stored := closure.stored reference reachable
  obtain ⟨bytes, value, source, reading, matched⟩ := stored_read hash observed world law
    reference stored
  cases found : cached cache (objectKey reference) with
  | some entry =>
    have original := good.aligned entry (cached_member cache (objectKey reference) entry found)
    rw [cached_some_key cache (objectKey reference) entry found] at original
    have sameBytes := SourceRead.bytes.inj (original.symm.trans source)
    have reading' : ObjectRead hash reference (.bytes entry.bytes) (.ok value) := by
      simpa only [sameBytes] using reading
    cases shade : entry.shade with
    | gray => have impossible := above reference stored ⟨entry, found, shade⟩; omega
    | black => exact ⟨cache, value, [], Visit.reuse stored.1 found shade reading'⟩
  | none =>
    have added := closed_cache_append hash observed world roots cache finishRank bound good
      reference bytes source stored reachable
    have newAbove := gray_above_append hash observed world law rank cache limit above
      reference stored lower bytes
    have childReachable : ∀ child ∈ valueEdges value, Reachable world roots child := by
      intro child member
      exact Reachable.child reachable ((value_edges_at world reference value matched
        child).mpr member)
    have childLower : ∀ child ∈ valueEdges value, rank child < rank reference := by
      intro child member
      exact closure.lower reference reachable child
        ((value_edges_at world reference value matched child).mpr member)
    obtain ⟨final, reads, children⟩ := visit_list_rank_complete hash observed world law roots rank
      closure (cache ++ [⟨objectKey reference, bytes, .gray⟩]) finishRank bound added
      (rank reference) newAbove (valueEdges value) childReachable childLower
    exact ⟨blacken final (objectKey reference), value, objectKey reference :: reads,
      Visit.fresh stored.1 found source reading children⟩
termination_by (limit, 0)
decreasing_by all_goals simp_wf; omega

theorem visit_list_rank_complete (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) (rank : ObjectRef → Nat)
    (closure : RankedClosure hash world roots rank) (cache : ReadCache)
    (finishRank : ObjectKey → Nat) (bound : Nat)
    (good : ClosedCache hash observed world roots cache finishRank bound)
    (limit : Nat) (above : GrayAbove hash world rank cache limit)
    (references : List ObjectRef)
    (reachable : ∀ reference ∈ references, Reachable world roots reference)
    (lower : ∀ reference ∈ references, rank reference < limit) :
    ∃ final reads, VisitList hash observed cache references (.ok final) reads := by
  cases references with
  | nil => exact ⟨cache, [], VisitList.nil⟩
  | cons reference rest =>
    obtain ⟨middle, value, firstReads, first⟩ := visit_rank_complete hash observed world law roots
      rank closure cache finishRank bound good limit above reference (reachable reference (by simp))
      (lower reference (by simp))
    obtain ⟨midRank, midBound, midGood, _⟩ := visit_closed hash observed world law roots cache
      finishRank bound good reference (reachable reference (by simp)) middle value firstReads first
    have midAbove : GrayAbove hash world rank middle limit := by
      intro ref stored gray
      exact above ref stored (visit_gray_reflect hash observed cache middle reference value
        firstReads first _ gray)
    obtain ⟨final, restReads, remaining⟩ := visit_list_rank_complete hash observed world law roots
      rank closure middle midRank midBound midGood limit midAbove rest
      (fun ref found => reachable ref (by simp [found])) (fun ref found => lower ref (by simp
        [found]))
    exact ⟨final, firstReads ++ restReads, VisitList.cons first remaining⟩
termination_by (limit, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have shape := congrArg List.length
        (show references = reference :: rest from by assumption)
      simp only [List.length_cons] at shape
      omega
end

theorem member_le_sum (values : List Nat) (value : Nat) (member : value ∈ values) : value ≤
  values.sum := by
  induction values with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · have bounded := ih later
      simp only [List.sum_cons]
      omega

theorem closure_success (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) (closure : ClosureValid hash
      world roots) :
    ∃ final reads, VisitList hash observed [] roots (.ok final) reads := by
  obtain ⟨objects, _, members, stored, rank, decreasing⟩ := closure
  have ranked : RankedClosure hash world roots rank := {
    stored := fun reference reachable => stored reference ((members reference).mpr reachable)
    lower := fun parent reachable child edge =>
      decreasing parent ((members parent).mpr reachable) child edge }
  exact visit_list_rank_complete hash observed world law roots rank ranked [] (fun _ => 0) 0
    (closed_cache_empty hash observed world roots) ((roots.map rank).sum + 1)
    (by simp [GrayAbove, Gray, cached]) roots (fun ref member => Reachable.root member) (by
      intro ref member
      have bounded := member_le_sum (roots.map rank) (rank ref)
        (List.mem_map.mpr ⟨ref, member, rfl⟩)
      omega)

theorem no_closure_error (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) (closure : ClosureValid hash
      world roots)
    (error : ReadError) (reads : List ObjectKey)
    (refused : VisitList hash observed [] roots (.error error) reads) : False := by
  obtain ⟨final, acceptedReads, accepted⟩ := closure_success hash observed world law roots closure
  have incompatible := (visit_list_deterministic hash observed [] roots (.error error) (.ok final)
    reads acceptedReads refused accepted).1
  cases incompatible

theorem closure_success_iff (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (roots : List ObjectRef) :
    ClosureValid hash world roots ↔ ∃ final reads, VisitList hash observed [] roots (.ok
      final) reads := by
  constructor
  · exact closure_success hash observed world law roots
  · rintro ⟨final, reads, accepted⟩
    exact success_closure hash observed world law roots final reads accepted

#print axioms visit_rank_complete
#print axioms visit_list_rank_complete
#print axioms closure_success_iff
#print axioms no_closure_error

end FvapiProof.Store.Traversal
