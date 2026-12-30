import FvapiRef.Store.NativeCalls

/-! What the test programs over the reviewed kernel text share. -/
namespace tests.store.native

open FvapiSpec.StoreNative

export FvapiRef.Store.NativeCalls (kindOf callOf replyOf)

instance (k : Kernel) (call : Call) : Decidable (Legal k call) := by
  cases call <;> simp only [Legal] <;> infer_instance

def shown {α : Type} [Repr α] (value : α) : String :=
  ((repr value).pretty 1000000).take 160 |>.toString

end tests.store.native
