import Fvapi

/-! Store walks SW-K1 native oracle (smoke tests): a root's live set against the frozen closure
visit = `LiveExact` as an executable check, and a live seal against the frozen seal from the same
`before`. -/
namespace Fvapi.Store.LiveCheck

/-- Key set = the frozen visit's reads; per key: the validated reference, its decoded references,
count = edge occurrences from the closure + the root mark, backing bytes = the candidate's;
totals + map sizes. -/
def exact (hash : Hash) (root : SealedRoot) : Bool := Id.run do
  let (loaded, reads) := visitList hash root.data.observe [] [.record root.reference]
  let .ok _ := loaded | return false
  let rootKey := objectKey (.record root.reference)
  let mut ok := true
  let mut occurrences : Std.HashMap ObjectKey Nat := {}
  let mut bytes := 0
  let mut edges := 0
  for key in reads do
    match root.live.find? key with
    | none => ok := false
    | some entry =>
      if objectKey entry.ref != key then ok := false
      match readObject hash entry.ref (root.data.observe key) with
      | .error _ => ok := false
      | .ok value => if valueEdges value != entry.edges then ok := false
      if root.live.backing.observe key != root.data.observe key then ok := false
      for ref in entry.edges do
        occurrences := occurrences.insert (objectKey ref) (occurrences.getD (objectKey ref) 0 + 1)
      bytes := bytes + entry.ref.bytes
      edges := edges + entry.edges.length
  for key in reads do
    let expected := occurrences.getD key 0 + if key == rootKey then 1 else 0
    if (root.live.find? key).map LiveEntry.count != some expected then ok := false
  return ok && root.live.map.size == reads.length && root.live.objects == reads.length &&
    root.live.backing.objectCount == reads.length && root.live.bytes == bytes &&
    root.live.edges == edges

/-- The live map's entries (address, reference, references, count) + totals: two live sets over
the same closure agree iff these do. -/
def rows (live : LiveSet) :
    List ((Bool × String) × ObjectRef × List ObjectRef × Nat) × Nat × Nat × Nat :=
  (live.map.toList.map fun (address, entry) => (address, entry.ref, entry.edges, entry.count),
    live.bytes, live.objects, live.edges)

/-- A live seal against the frozen seal over the same inputs: equal state, reference, CURRENT and
candidate objects; `fresh` = the frozen reads outside `inherited` (the previous live set), in
order; no frozen reads kept. -/
def agrees (inherited : ObjectKey → Bool) (frozen live : SealedRoot) : Bool :=
  Decidable.decide (frozen.state = live.state) && frozen.reference == live.reference &&
    frozen.current == live.current && frozen.data.cache == live.data.cache &&
    live.fresh == frozen.frozenSelected.filter (fun key => !inherited key) &&
    live.frozenSelected.isEmpty

end Fvapi.Store.LiveCheck
