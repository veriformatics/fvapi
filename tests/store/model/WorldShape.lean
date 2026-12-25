import FvapiSpec.Store

namespace StoreWorldShape

open FvapiSpec.Store

private def digest : Digest := ⟨"0000000000000000000000000000000000000000000000000000000000000000"⟩
private def emptyRef : ObjectRef := .blob ⟨digest, 0⟩
private def byteRef : ObjectRef := .blob ⟨digest, 1⟩
private def hash : Hash := fun _ => digest
private def world : World := {
  bytes := fun ref => if ref = emptyRef then some []
    else if ref = byteRef then some [0] else none
  records := fun _ => none }

private theorem empty_stored : Stored hash world emptyRef := by
  refine ⟨?_, [], ?_, rfl, rfl, trivial⟩
  · unfold emptyRef ObjectRef.Valid BlobRef.Valid Hex
    decide
  · simp [world]

private theorem byte_stored : Stored hash world byteRef := by
  refine ⟨?_, [0], ?_, rfl, rfl, trivial⟩
  · unfold byteRef ObjectRef.Valid BlobRef.Valid Hex
    decide
  · simp [world, byteRef, emptyRef]

private theorem no_edge (parent child : ObjectRef) : ¬ Edge world parent child := by
  rintro ⟨ref, payload, _, impossible, _⟩
  simp [world] at impossible

theorem selected_closure : ClosureValid hash world [emptyRef, byteRef] := by
  refine ⟨[emptyRef, byteRef], by decide, ?_, ?_, fun _ => 0, ?_⟩
  · intro ref
    constructor
    · exact Reachable.root
    · intro reached
      cases reached with
      | root member => exact member
      | child _ edge => exact False.elim (no_edge _ _ edge)
  · intro ref member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact empty_stored
    · exact byte_stored
  · intro parent _ child edge
    exact False.elim (no_edge parent child edge)

theorem no_cache_world (cache : ReadCache) : ¬ CacheWorld cache world := by
  intro backed
  have same := (backed.1 emptyRef).trans (backed.1 byteRef).symm
  simp [world, emptyRef, byteRef] at same

#print axioms selected_closure
#print axioms no_cache_world

end StoreWorldShape
