import Fvapi.Store.Packed
import FvapiProof.Bytes

/-! Runs of packed bytes compared in place (`Fvapi.Store.sameRun`). -/
namespace FvapiProof.Store.Runs

open Fvapi.Store
open FvapiProof.Bytes (size_toList toList_drop toList_drop_end)

/-- A run compared in place = its bytes are a prefix of the other's rest. -/
theorem sameRun_prefix (first second : Bytes) : ∀ (count i j : Nat), j + count ≤ second.size →
    sameRun first i second j count =
      ((second.data.toList.drop j).take count).isPrefixOf (first.data.toList.drop i)
  | 0, _, _, _ => by simp [sameRun]
  | count + 1, i, j, within => by
    have inside : j < second.size := by omega
    rw [toList_drop second j inside, List.take_succ_cons]
    by_cases held : i < first.size
    · rw [toList_drop first i held, sameRun]
      simp only [held, inside, and_self, ↓reduceDIte, List.isPrefixOf]
      by_cases same : first[i] = second[j]
      · simp only [same, beq_self_eq_true, ↓reduceIte, Bool.true_and]
        exact sameRun_prefix first second count (i + 1) (j + 1) (by omega)
      · have back : ¬ second[j] = first[i] := fun h => same h.symm
        simp [same, back]
    · rw [toList_drop_end first i (by omega), sameRun]
      simp [held]

end FvapiProof.Store.Runs
