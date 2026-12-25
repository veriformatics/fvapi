import Std.Data.DTreeMap.Internal.Operations
import Fvapi.Store.Cost

/-! E-A40 factory slice: allocation of `Std.TreeMap.insert` = compiled `Impl.insert`,
specialized per map (`Candidates.c`). Each node allocation there is the reuse-fail fallback of a
cell the branch consumes, plus one unconditional leaf node. The store's maps stay shared (the
driver holds the pre-command data): matching raises the refcounts of the matched node's fields, so
the path nodes and untouched subtrees are shared, while the recursive result is exclusive ⇒ a level
allocates 1 node, 2 in a double rotation or a three-node leaf-sibling case (the inner grandchild
counts as shared; it is fresh when the insert passed through it). An exclusive tree reuses more
cells ⇒ the twin bounds every sharing pattern. Claims (`FvapiProof/Store/CostTree.lean`): the
twin's tree = `insert!` (= `TreeMap.insert`); its nodes ≤ 2·height + 1 ≤ `insertBound` size on a
balanced tree. -/

namespace Fvapi.Store.Cost

open Std.DTreeMap.Internal

universe u v

variable {α : Type u} {β : α → Type v}

/-- One `Impl.inner` node: 5 boxed fields (size, key, value, left, right). -/
def treeNode : Charge := ctor 5

/-- Nodes the compiled `balanceL k v l r` allocates: `l` = the exclusive recursive result,
the matched node + `r` shared. -/
def balanceLNodes : Impl α β → Impl α β → Nat
  | .inner _ _ _ .leaf (.inner ..), .leaf => 2
  | .inner ls _ _ (.inner lls ..) (.inner lrs ..), .inner rs .. =>
    if delta * rs < ls ∧ ratio * lls ≤ lrs then 2 else 1
  | _, _ => 1

/-- Mirror of `balanceLNodes` for `balanceR k v l r` (`r` exclusive). -/
def balanceRNodes : Impl α β → Impl α β → Nat
  | .leaf, .inner _ _ _ (.inner ..) .leaf => 2
  | .inner ls .., .inner rs _ _ (.inner rls ..) (.inner rrs ..) =>
    if delta * ls < rs ∧ ratio * rrs ≤ rls then 2 else 1
  | _, _ => 1

/-- `(insert! k v t, nodes the compiled insert allocates on a shared t)`. -/
def insertTwin [Ord α] (k : α) (v : β k) : Impl α β → Impl α β × Nat
  | .leaf => (.inner 1 k v .leaf .leaf, 1)
  | .inner sz k' v' l r =>
    match compare k k' with
    | .lt =>
      let d := insertTwin k v l
      (Impl.balanceL! k' v' d.1 r, d.2 + balanceLNodes d.1 r)
    | .gt =>
      let d := insertTwin k v r
      (Impl.balanceR! k' v' l d.1, d.2 + balanceRNodes l d.1)
    | .eq => (.inner sz k v l r, 1)

/-- Height bound of a balanced tree of `n` nodes (δ = 3: `4^(h−1) ≤ 3^(h−1)·n`,
`FvapiProof/Store/TreeHeight.lean`). -/
def heightBound (n : Nat) : Nat := 5 * (Nat.log2 n / 2 + 1)

/-- Charge of one insert into a balanced map of `n` entries, from its size alone. -/
def insertBound (n : Nat) : Charge := times (2 * heightBound n + 1) treeNode

end Fvapi.Store.Cost
