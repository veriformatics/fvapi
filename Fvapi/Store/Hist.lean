import Std

/-! Store histories: a persistent newest-first spine with O(1) push and an O(1) length (`size`,
store walks SW-K8: `List.length` over the spine made every suffix + length read walk all of OLD
history). Readers keep the chronological meaning `toList` without building it; `toList` is
noncomputable, so a compiled use fails to build (proofs reason through it,
`FvapiProof/Store/Hist.lean`). Higher-order readers are `@[inline]` and their loops
`@[specialize]`: a call site's predicate compiles into the loop, never a closure per element (Tier B
M4 T3/W5). -/
namespace Fvapi.Store

structure Hist (α : Type) where
  newest : List α := []
  size : Nat := 0
  size_eq : size = newest.length := by rfl

namespace Hist

variable {α β : Type}

theorem ext' {h g : Hist α} (eq : h.newest = g.newest) : h = g := by
  cases h with
  | mk xs n hn => cases g with
    | mk ys m hm => subst eq; subst hn; subst hm; rfl

theorem ext_iff' {h g : Hist α} : h = g ↔ h.newest = g.newest := ⟨congrArg Hist.newest, ext'⟩

instance [Repr α] : Repr (Hist α) := ⟨fun h n => reprPrec h.newest n⟩

instance [DecidableEq α] : DecidableEq (Hist α) := fun h g =>
  decidable_of_iff (h.newest = g.newest) ⟨ext', fun eq => congrArg Hist.newest eq⟩

def empty : Hist α := ⟨[], 0, rfl⟩

/-- One reverse (24·N) + one length pass. -/
def ofList (xs : List α) : Hist α := ⟨xs.reverse, xs.length, by simp⟩

noncomputable def toList (h : Hist α) : List α := h.newest.reverse

/-- `xs` (chronological) onto the newest end: O(|xs|), the old spine shared; an empty `xs` returns
`h` itself (no wrapper: `extend` pushes nine histories per call, most of them empty). -/
@[inline] def pushMany (h : Hist α) (xs : List α) : Hist α :=
  if xs.isEmpty then h
  else ⟨xs.reverseAux h.newest, h.size + xs.length, by
    rw [List.reverseAux_eq, List.length_append, List.length_reverse, h.size_eq, Nat.add_comm]⟩

instance : HAppend (Hist α) (List α) (Hist α) := ⟨pushMany⟩

@[inline] def length (h : Hist α) : Nat := h.size
@[inline] def isEmpty (h : Hist α) : Bool := h.newest.isEmpty
@[inline] def any (h : Hist α) (p : α → Bool) : Bool := h.newest.any p
@[inline] def all (h : Hist α) (p : α → Bool) : Bool := h.newest.all p
@[inline] def findNewest? (h : Hist α) (p : α → Bool) : Option α := h.newest.find? p

@[specialize] def oldest (p : α → Bool) (found : α) : List α → α
  | [] => found
  | x :: xs => oldest p (if p x then x else found) xs

@[specialize] def findScan (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if p x then some (oldest p x xs) else findScan p xs

/-- The oldest match (`List.find?` on the chronological view), one pass, no copy. -/
@[inline] def find? (h : Hist α) (p : α → Bool) : Option α := findScan p h.newest

@[specialize] def boundaryLoop (p : α → Bool) (index found : Nat) : List α → Nat
  | [] => found
  | x :: xs => boundaryLoop p (index - 1) (if p x then found else index - 1) xs

/-- `(toList.takeWhile p).length` without the prefix. -/
@[inline] def prefixWhileLength (h : Hist α) (p : α → Bool) : Nat :=
  boundaryLoop p h.length h.length h.newest

/-- Chronological outputs, one cons each (24·|out|). -/
@[inline] def map (h : Hist α) (f : α → β) : List β :=
  h.newest.foldl (fun acc x => f x :: acc) []

@[inline] def filter (h : Hist α) (p : α → Bool) : List α :=
  h.newest.foldl (fun acc x => if p x then x :: acc else acc) []

@[inline] def filterMapStep (f : α → Option β) (acc : List β) (x : α) : List β :=
  match f x with | none => acc | some y => y :: acc

@[inline] def filterMap (h : Hist α) (f : α → Option β) : List β :=
  h.newest.foldl (filterMapStep f) []

/-- Each `f x` copied once onto the accumulated suffix (24·Σ|f x|); no input temporary. -/
@[inline] def flatMap (h : Hist α) (f : α → List β) : List β :=
  h.newest.foldl (fun acc x => f x ++ acc) []

/-- The newest `count` elements, chronological: one cons each. -/
def dropLoop : Nat → List α → List α → List α
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | n + 1, x :: xs, acc => dropLoop n xs (x :: acc)

/-- `toList.drop n` = a charged suffix copy (24·(N − min(n, N))). -/
@[inline] def drop (h : Hist α) (n : Nat) : List α := dropLoop (h.length - n) h.newest []

/-- `toList.take n`: one reversed copy of the shared older tail (24·min(n, N)). -/
@[inline] def take (h : Hist α) (n : Nat) : List α := (h.newest.drop (h.length - n)).reverse

/-- The chronological prefix of length `n` as a history: the older tail, shared. -/
@[inline] def keepPrefix (h : Hist α) (n : Nat) : Hist α :=
  ⟨h.newest.drop (h.size - n), min n h.size, by
    rw [List.length_drop, ← h.size_eq]; omega⟩

/-- The kept elements as a history (filtering the spine keeps its order: no reverse); the count =
one pass over the output, no OLD scratch. -/
@[inline] def keep (h : Hist α) (p : α → Bool) : Hist α :=
  let out := h.newest.filter p
  ⟨out, out.length, rfl⟩

@[inline] def getLast? (h : Hist α) : Option α := h.newest.head?

def get? (h : Hist α) (i : Nat) : Option α :=
  if i < h.length then h.newest[h.length - 1 - i]? else none

instance : GetElem? (Hist α) Nat α (fun h i => i < h.length) where
  getElem h i hi := h.newest[h.length - 1 - i]'(by
    have := h.size_eq; simp only [length] at hi ⊢; omega)
  getElem? := get?
  getElem! h i := (get? h i).get!

instance : Membership α (Hist α) := ⟨fun h x => x ∈ h.newest⟩

instance [DecidableEq α] (x : α) (h : Hist α) : Decidable (x ∈ h) :=
  inferInstanceAs (Decidable (x ∈ h.newest))

instance (h : Hist α) (p : α → Prop) [DecidablePred p] : Decidable (∀ x ∈ h, p x) :=
  inferInstanceAs (Decidable (∀ x ∈ h.newest, p x))

instance (h : Hist α) (p : α → Prop) [DecidablePred p] : Decidable (∃ x ∈ h, p x) :=
  inferInstanceAs (Decidable (∃ x ∈ h.newest, p x))

end Hist
end Fvapi.Store
