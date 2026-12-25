import FvapiProof.Store.SurfaceAppend

namespace FvapiProof.Store.History

private abbrev ObjectSpan := Nat × Nat × Fvapi.Store.RecordRef .historyNode

private theorem directoryFoldPosition (children : List Fvapi.Store.Directory) (offset : Nat)
    (prior : List ObjectSpan) :
    (children.foldl (fun (acc : Nat × List ObjectSpan) child =>
      (acc.1 + child.blocks, acc.2 ++ Fvapi.Store.directoryObjects acc.1 child))
      (offset, prior)).1 = offset + (children.map Fvapi.Store.Directory.blocks).sum := by
  induction children generalizing offset prior with
  | nil => simp
  | cons head tail ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem directoryChildrenLast (children : List Fvapi.Store.Directory)
    (last : Fvapi.Store.Directory) (offset : Nat) (prior : List ObjectSpan) :
    ((children ++ [last]).foldl (fun (acc : Nat × List ObjectSpan) child =>
      (acc.1 + child.blocks, acc.2 ++ Fvapi.Store.directoryObjects acc.1 child))
      (offset, prior)).2 =
    (children.foldl (fun (acc : Nat × List ObjectSpan) child =>
      (acc.1 + child.blocks, acc.2 ++ Fvapi.Store.directoryObjects acc.1 child))
      (offset, prior)).2 ++
    Fvapi.Store.directoryObjects
      (offset + (children.map Fvapi.Store.Directory.blocks).sum) last := by
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, directoryFoldPosition]

theorem branchObjectsLast (reference : Fvapi.Store.RecordRef .historyNode)
    (stream : Fvapi.Store.Stream) (range : Fvapi.Store.Range) (level blocks : Nat)
    (children : List Fvapi.Store.Directory) (last : Fvapi.Store.Directory) (offset : Nat) :
    Fvapi.Store.directoryObjects offset
      (.branch reference stream range level blocks (children ++ [last])) =
    (offset, offset + blocks, reference) ::
      ((children.foldl (fun (acc : Nat × List ObjectSpan) child =>
        (acc.1 + child.blocks, acc.2 ++ Fvapi.Store.directoryObjects acc.1 child))
        (offset, [])).2 ++
      Fvapi.Store.directoryObjects
        (offset + (children.map Fvapi.Store.Directory.blocks).sum) last) := by
  simp only [Fvapi.Store.directoryObjects, directoryChildrenLast]

#print axioms directoryChildrenLast
#print axioms branchObjectsLast

end FvapiProof.Store.History
