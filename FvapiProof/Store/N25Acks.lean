import FvapiProof.Store.Hist
import Fvapi.Store.Fixture

/-! Store walks SW-N25: the model + pure acknowledgment logs are newest-first `Hist`s. Every
operation the drivers apply projects to the frozen list operation on the chronological view: a keyed
completion's push (`ModelIO` `.completion`) and the pure drain's append of its NEW successes
(`DevRuntime` drain) = list append; an import (`DevRuntime` fixture import) = `Hist.ofList` of the
decoded list; readers (`getLast?` newest ticket, `length` count, `map` full chronological output)
= the list readers (`FvapiProof.Store.Hist` simp lemmas). -/
namespace FvapiProof.Store.N25Acks

open Fvapi.Store

theorem push_toList (h : Hist Acknowledgment) (a : Acknowledgment) :
    (h.pushMany [a]).toList = h.toList ++ [a] :=
  FvapiProof.Store.Hist.toList_pushMany h [a]

theorem append_toList (h : Hist Acknowledgment) (fresh : List Acknowledgment) :
    (h ++ fresh).toList = h.toList ++ fresh := by
  rw [FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]

theorem import_toList (decoded : List Acknowledgment) : (Hist.ofList decoded).toList = decoded :=
  FvapiProof.Store.Hist.toList_ofList decoded

theorem readers (h : Hist Acknowledgment) {β : Type} (f : Acknowledgment → β) :
    h.getLast? = h.toList.getLast? ∧ h.length = h.toList.length ∧ h.map f = h.toList.map f :=
  ⟨FvapiProof.Store.Hist.getLast?_eq h, FvapiProof.Store.Hist.length_eq h,
    FvapiProof.Store.Hist.map_eq h f⟩

#print axioms push_toList
#print axioms append_toList
#print axioms readers

end FvapiProof.Store.N25Acks
