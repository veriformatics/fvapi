import Std.Data.DTreeMap.Internal.Balanced
import FvapiRef.Store.CostTree

/-! E-A40 factory slice: a balanced `Std` tree map (weight-balanced, δ = 3) of `n` nodes has
height ≤ `heightBound n` = 5·(⌊log₂ n / 2⌋ + 1), so an insert's path copy is logarithmic
(Std 4.35 states no height lemma). Integer form `4^(h−1) ≤ 3^(h−1)·n`: the lighter subtree keeps
≥ 1/4 of a node's weight, so each level costs a factor 4/3; `4·3⁵ ≤ 4⁵` turns it into the log
bound. -/

namespace FvapiProof.Store.TreeHeight

open Std.DTreeMap.Internal Fvapi.Store.Cost

universe u v

variable {α : Type u} {β : α → Type v}

/-- Nodes on the longest root-to-leaf path. -/
def height : Impl α β → Nat
  | .inner _ _ _ l r => max (height l) (height r) + 1
  | .leaf => 0

theorem delta_eq : delta = 3 := rfl

theorem size_pos {t : Impl α β} (hb : t.Balanced) (h : 1 ≤ height t) : 1 ≤ t.size := by
  cases t with
  | leaf => simp [height] at h
  | inner sz k v l r =>
    obtain ⟨-, -, -, hs⟩ := Impl.balanced_inner_iff.mp hb
    simp only [Impl.size_inner]
    omega

/-- One level: the taller child `a` (height `k`) and its sibling `b` under the root's balance. -/
theorem step {k sa sb sz : Nat} (hk : 1 ≤ k) (ih : 4 ^ (k - 1) ≤ 3 ^ (k - 1) * sa)
    (hpos : 1 ≤ sa) (hbal : sa + sb ≤ 1 ∨ (sa ≤ 3 * sb ∧ sb ≤ 3 * sa))
    (hsz : sz = sa + sb + 1) : 4 ^ k ≤ 3 ^ k * sz := by
  have e : k = (k - 1) + 1 := by omega
  rcases hbal with h | ⟨h₁, -⟩
  · have hsa : sa = 1 := by omega
    subst hsa
    have hk1 : k - 1 = 0 := by
      apply Classical.byContradiction
      intro hne
      have := Nat.pow_lt_pow_left (by decide : 3 < 4) hne
      omega
    rw [e, hk1]
    simp only [Nat.zero_add, Nat.pow_one]
    omega
  · rw [e, Nat.pow_succ, Nat.pow_succ]
    calc 4 ^ (k - 1) * 4 ≤ 3 ^ (k - 1) * sa * 4 := Nat.mul_le_mul_right 4 ih
      _ = 3 ^ (k - 1) * (4 * sa) := by rw [Nat.mul_assoc, Nat.mul_comm sa 4]
      _ ≤ 3 ^ (k - 1) * (3 * sz) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 ^ (k - 1) * 3 * sz := by rw [Nat.mul_assoc]

theorem pow_le_size : ∀ {t : Impl α β}, t.Balanced → 1 ≤ height t →
    4 ^ (height t - 1) ≤ 3 ^ (height t - 1) * t.size
  | .leaf, _, h => by simp [height] at h
  | .inner sz k v l r, hb, _ => by
    obtain ⟨hl, hr, hlr, hs⟩ := Impl.balanced_inner_iff.mp hb
    simp only [Impl.BalancedAtRoot, delta_eq] at hlr
    simp only [height, Impl.size_inner, Nat.add_sub_cancel]
    by_cases h0 : height l = 0 ∧ height r = 0
    · rw [h0.1, h0.2]
      simp only [Nat.max_self, Nat.pow_zero, Nat.one_mul]
      omega
    by_cases hlr' : height r ≤ height l
    · rw [Nat.max_eq_left hlr']
      have hpos : 1 ≤ height l := by omega
      exact step hpos (pow_le_size hl hpos) (size_pos hl hpos) hlr (by omega)
    · rw [Nat.max_eq_right (by omega)]
      have hpos : 1 ≤ height r := by omega
      exact step (sb := l.size) hpos (pow_le_size hr hpos) (size_pos hr hpos) (by omega)
        (by omega)

theorem pow5 : ∀ k : Nat, 4 ^ k * 3 ^ (5 * k) ≤ 4 ^ (5 * k)
  | 0 => by decide
  | k + 1 => by
    have ih := pow5 k
    have e₁ : 4 ^ (k + 1) * 3 ^ (5 * (k + 1)) = (4 ^ k * 3 ^ (5 * k)) * (4 * 3 ^ 5) := by
      rw [Nat.pow_succ, show 5 * (k + 1) = 5 * k + 5 by omega, Nat.pow_add]
      ac_rfl
    have e₂ : 4 ^ (5 * (k + 1)) = 4 ^ (5 * k) * 4 ^ 5 := by
      rw [show 5 * (k + 1) = 5 * k + 5 by omega, Nat.pow_add]
    rw [e₁, e₂]
    exact Nat.mul_le_mul ih (by decide)

theorem height_le {t : Impl α β} (hb : t.Balanced) : height t ≤ heightBound t.size := by
  unfold heightBound
  apply Classical.byContradiction
  intro hbad
  have hpos : 1 ≤ height t := by omega
  have hp := pow_le_size hb hpos
  -- k = ⌊log₂ n / 2⌋ + 1 ⇒ 2k > log₂ n ⇒ 4^k = 2^(2k) > n
  have hk : t.size < 4 ^ (Nat.log2 t.size / 2 + 1) := by
    have h₁ : t.size < 2 ^ (Nat.log2 t.size + 1) := Nat.lt_log2_self
    have h₂ : 2 ^ (Nat.log2 t.size + 1) ≤ 2 ^ (2 * (Nat.log2 t.size / 2 + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h₃ : (4 : Nat) ^ (Nat.log2 t.size / 2 + 1) = 2 ^ (2 * (Nat.log2 t.size / 2 + 1)) := by
      show (2 ^ 2) ^ (Nat.log2 t.size / 2 + 1) = _
      rw [← Nat.pow_mul]
    omega
  generalize Nat.log2 t.size / 2 + 1 = k at hk hbad
  obtain ⟨r, hr⟩ : ∃ r, height t - 1 = 5 * k + r := ⟨height t - 1 - 5 * k, by omega⟩
  rw [hr, Nat.pow_add, Nat.pow_add] at hp
  have h3r : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide) r
  have h₁ : 4 ^ (5 * k) * 4 ^ r ≤ 3 ^ (5 * k) * t.size * 4 ^ r :=
    calc 4 ^ (5 * k) * 4 ^ r ≤ 3 ^ (5 * k) * 3 ^ r * t.size := hp
      _ = 3 ^ (5 * k) * t.size * 3 ^ r := by ac_rfl
      _ ≤ 3 ^ (5 * k) * t.size * 4 ^ r := Nat.mul_le_mul_left _ h3r
  have h₂ : 4 ^ (5 * k) ≤ 3 ^ (5 * k) * t.size :=
    Nat.le_of_mul_le_mul_right h₁ (Nat.pow_pos (by decide))
  have h₃ : t.size * 3 ^ (5 * k) ≥ 4 ^ k * 3 ^ (5 * k) := by
    rw [Nat.mul_comm t.size]
    exact Nat.le_trans (pow5 k) h₂
  have h₄ : 4 ^ k ≤ t.size := Nat.le_of_mul_le_mul_right h₃ (Nat.pow_pos (by decide))
  omega

end FvapiProof.Store.TreeHeight
