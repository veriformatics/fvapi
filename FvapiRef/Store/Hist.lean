import Fvapi.Store.Hist

namespace Fvapi.Store

namespace Hist

variable {α β : Type}

theorem ext_iff' {h g : Hist α} : h = g ↔ h.newest = g.newest := ⟨congrArg Hist.newest, ext'⟩

@[specialize] def boundaryLoop (p : α → Bool) (index found : Nat) : List α → Nat
  | [] => found
  | x :: xs => boundaryLoop p (index - 1) (if p x then found else index - 1) xs

/-- `(toList.takeWhile p).length` without the prefix. -/
@[inline] def prefixWhileLength (h : Hist α) (p : α → Bool) : Nat :=
  boundaryLoop p h.length h.length h.newest

instance [DecidableEq α] (x : α) (h : Hist α) : Decidable (x ∈ h) :=
  inferInstanceAs (Decidable (x ∈ h.newest))

instance (h : Hist α) (p : α → Prop) [DecidablePred p] : Decidable (∀ x ∈ h, p x) :=
  inferInstanceAs (Decidable (∀ x ∈ h.newest, p x))

instance (h : Hist α) (p : α → Prop) [DecidablePred p] : Decidable (∃ x ∈ h, p x) :=
  inferInstanceAs (Decidable (∃ x ∈ h.newest, p x))

end Hist
end Fvapi.Store
