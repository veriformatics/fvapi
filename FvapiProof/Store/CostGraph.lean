import Fvapi.Store.CostGraph
import FvapiProof.Store.CostJson

/-! E-A40 slice 2a: closed bounds for the DFS seam's charges. `List.toByteArray`'s growth
(capacity 2(cap + 1) from the shared empty array) costs ≤ 5 B per byte + 79 B: amortized 5 B per
push pays each doubling once its capacity reaches 42; the growths from 0, 2, 6, 14, 30 leave the
named deficit (`growthSlack`). -/
namespace FvapiProof.Store.CostGraph

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost FvapiProof.Store.Cost FvapiProof.Store.CostJson

@[simp] theorem add_others (a b : Charge) : (a + b).others = a.others + b.others := rfl
@[simp] theorem empty_others : ({} : Charge).others = 0 := rfl

/-- Twice the header deficit left by the growths from `cap` on, below capacity 42. -/
def growthSlack (cap : Nat) : Nat :=
  if cap < 42 then (42 - cap) + growthSlack (2 * (cap + 1)) else 0
termination_by 42 - cap

theorem growthSlack_zero : growthSlack 0 = 158 := by
  simp [growthSlack]

theorem toByteArrayCharge_go_bytes (n cap held : Nat) :
    2 * (toByteArrayCharge.go n cap held).bytes ≤
      10 * (n - held) + growthSlack cap + 5 * (2 * held - cap) := by
  rw [toByteArrayCharge.go]
  split
  · split
    · have := toByteArrayCharge_go_bytes n cap (held + 1)
      omega
    · have := toByteArrayCharge_go_bytes n (2 * (cap + 1)) (held + 1)
      rw [growthSlack]
      split
      · simp only [add_bytes]
        omega
      · simp only [add_bytes]
        have : growthSlack (2 * (cap + 1)) = 0 := by
          rw [growthSlack]
          split <;> omega
        omega
  · simp
termination_by n - held

theorem toByteArrayCharge_go_objects (n cap held : Nat) :
    (toByteArrayCharge.go n cap held).objects = 0 := by
  rw [toByteArrayCharge.go]
  split
  · split
    · exact toByteArrayCharge_go_objects n cap (held + 1)
    · simp only [add_objects]
      rw [toByteArrayCharge_go_objects n (2 * (cap + 1)) (held + 1)]
  · rfl
termination_by n - held

theorem toByteArrayCharge_go_others (n cap held : Nat) :
    (toByteArrayCharge.go n cap held).others ≤ n - held := by
  rw [toByteArrayCharge.go]
  split
  · split
    · have := toByteArrayCharge_go_others n cap (held + 1)
      omega
    · have := toByteArrayCharge_go_others n (2 * (cap + 1)) (held + 1)
      simp only [add_others]
      omega
  · simp
termination_by n - held

theorem toByteArrayCharge_bytes (n : Nat) : (toByteArrayCharge n).bytes ≤ 5 * n + 79 := by
  have h := toByteArrayCharge_go_bytes n 0 0
  rw [growthSlack_zero] at h
  unfold toByteArrayCharge
  omega

theorem toByteArrayCharge_objects (n : Nat) : (toByteArrayCharge n).objects = 0 :=
  toByteArrayCharge_go_objects n 0 0

theorem toByteArrayCharge_others (n : Nat) : (toByteArrayCharge n).others ≤ n := by
  have := toByteArrayCharge_go_others n 0 0
  unfold toByteArrayCharge
  omega

end FvapiProof.Store.CostGraph
