import Fvapi.Store.ModelIO
import FvapiRef.Store.ModelIO

/-! Store walks SW-N22, step 1: one model interpreter body over `ModelStore σ`. The list instance's
methods are the frozen expressions verbatim, so `ModelIO` at `σ := Persistence` is the interpreter
the lane ran before the skeleton was shared (pinned to `1de98d5`), term for term. -/
namespace FvapiProof.Store.N22Skeleton

open Fvapi.Store Fvapi.Store.ModelIO

theorem listStore (p : Persistence) (id parent : Nat) (name : String) (op : PersistenceOp)
    (root : Nat) (path : String) (lock : Nat) :
    (ModelStore.fresh : Persistence) = freshParent ∧
      ModelStore.inode p id = p.live.inode id ∧
      ModelStore.binding p parent name = p.live.binding parent name ∧
      ModelStore.step p op = step p op ∧
      ModelStore.windowCount p = p.files.length + p.directories.length ∧
      ModelStore.liveBytes p = (p.live.inodes.map fun inode => inode.bytes.size).sum ∧
      ModelStore.source root p path = sourceFromImage root p.live path ∧
      ModelStore.root p = p.root ∧ ModelStore.selector p = p.selector ∧
      ModelStore.withLock p lock = { p with lock } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms listStore

end FvapiProof.Store.N22Skeleton
