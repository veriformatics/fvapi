import FvapiSpec.Store.Commands

namespace StoreResolveOnce

open FvapiSpec.Store

private def sampleId : String := "00000000000000000000000000000000"
private def empty : BlobRef := ⟨⟨String.ofList (List.replicate 64 '0')⟩, 0⟩
private def origin : Origin := ⟨"founder", sampleId, .miss,
  ⟨some "spec.synthetic", none, none⟩, none, none, 0, 1⟩
private def old : Row := ⟨"founder", sampleId, 1, origin, .queued, 1,
  some ⟨"synthetic statement", 1⟩, [], none, none, 1, 0⟩
private def state : State where
  store := sampleId
  founder := "founder"
  generation := 1
  counters := ⟨1, 1, 0, 1, 0⟩
private def context : Context := ⟨⟨"founder", "principal", "key", empty, empty⟩, 0, .null⟩
private def update : Update := ⟨context, sampleId, 1, "resolve", .beingProved,
  old.resolved, none, none, none⟩

/-- E-A33: an existing fact can be carried, but resolve cannot create it twice. -/
theorem second_resolve_rejected : ¬ UpdateStructure state ⟨0, []⟩ old update := by
  simp [UpdateStructure, old, update]

theorem resolve_requires_first {s : State} {facts : Facts} {old : Row} {u : Update}
    (valid : UpdateStructure s facts old u) (resolve : u.action = "resolve") :
    old.resolved = none := valid.2.2.2.2.2.2.2 resolve

#print axioms second_resolve_rejected
#print axioms resolve_requires_first

end StoreResolveOnce
