import Fvapi.Store.Hist
import FvapiRef.Store.Hist

/-! Tier B C1 + M4 §3 W5 roots: every `Hist` primitive = its chronological `List` meaning,
unconditional (duplicates, any order, `n` past the end, `Nat` underflow included). -/
namespace FvapiProof.Store.Hist

open Fvapi.Store

variable {α β : Type}

theorem toList_def (h : Hist α) : h.toList = h.newest.reverse := rfl

@[simp] theorem toList_empty : (Hist.empty : Hist α).toList = [] := rfl

@[simp] theorem toList_ofList (xs : List α) : (Hist.ofList xs).toList = xs := by
  simp [Hist.toList, Hist.ofList]

@[simp] theorem ofList_toList (h : Hist α) : Hist.ofList h.toList = h := by
  apply Hist.ext'
  simp [Hist.toList, Hist.ofList]

theorem ext_toList {h g : Hist α} (eq : h.toList = g.toList) : h = g := by
  rw [← ofList_toList h, eq, ofList_toList]

@[simp] theorem append_eq (h : Hist α) (xs : List α) : h ++ xs = h.pushMany xs := rfl

@[simp] theorem pushMany_nil (h : Hist α) : h.pushMany [] = h := rfl

@[simp] theorem toList_pushMany (h : Hist α) (xs : List α) :
    (h.pushMany xs).toList = h.toList ++ xs := by
  unfold Hist.pushMany
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty]
  · simp [Hist.toList, List.reverseAux_eq]

@[simp] theorem ofList_append (xs ys : List α) :
    Hist.ofList (xs ++ ys) = (Hist.ofList xs).pushMany ys :=
  ext_toList (by simp)

@[simp] theorem length_eq (h : Hist α) : h.length = h.toList.length := by
  simp [Hist.length, Hist.toList, h.size_eq]

@[simp] theorem length_ofList (xs : List α) : (Hist.ofList xs).length = xs.length := by
  simp [Hist.length, Hist.ofList]

@[simp] theorem isEmpty_eq (h : Hist α) : h.isEmpty = h.toList.isEmpty := by
  cases h with
  | mk xs n hn => cases xs <;> simp [Hist.isEmpty, Hist.toList]

theorem mem_iff (x : α) (h : Hist α) : x ∈ h ↔ x ∈ h.toList := by
  show x ∈ h.newest ↔ x ∈ h.newest.reverse
  exact List.mem_reverse.symm

@[simp] theorem mem_toList (x : α) (h : Hist α) : x ∈ h.toList ↔ x ∈ h := (mem_iff x h).symm

@[simp] theorem mem_ofList (x : α) (xs : List α) : x ∈ Hist.ofList xs ↔ x ∈ xs := by
  rw [mem_iff, toList_ofList]

@[simp] theorem any_eq (h : Hist α) (p : α → Bool) : h.any p = h.toList.any p := by
  simp [Hist.any, Hist.toList]

@[simp] theorem all_eq (h : Hist α) (p : α → Bool) : h.all p = h.toList.all p := by
  simp [Hist.all, Hist.toList]

@[simp] theorem findNewest?_eq (h : Hist α) (p : α → Bool) :
    h.findNewest? p = h.toList.reverse.find? p := by
  simp [Hist.findNewest?, Hist.toList]

private theorem oldest_eq (p : α → Bool) (a : α) (xs : List α) :
    some (Hist.oldest p a xs) = (xs.reverse.find? p).or (some a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [Hist.oldest, List.reverse_cons, List.find?_append, List.find?_cons,
      List.find?_nil]
    cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte, ih]
    all_goals cases xs.reverse.find? p <;> rfl

private theorem findScan_eq (p : α → Bool) (xs : List α) :
    Hist.findScan p xs = xs.reverse.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Hist.findScan, List.reverse_cons, List.find?_append, List.find?_cons,
      List.find?_nil]
    cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simpa using ih
    · exact oldest_eq p x xs

@[simp] theorem find?_eq (h : Hist α) (p : α → Bool) : h.find? p = h.toList.find? p :=
  findScan_eq p h.newest

private theorem boundary_loop_eq (p : α → Bool) (xs : List α) (k found : Nat) :
    Hist.boundaryLoop p (xs.length + k) found xs =
      if (xs.reverse.takeWhile p).length = xs.length then found
      else k + (xs.reverse.takeWhile p).length := by
  induction xs generalizing k found with
  | nil => simp [Hist.boundaryLoop]
  | cons x xs ih =>
    have cut : xs.length + 1 + k - 1 = xs.length + k := by omega
    simp only [List.length_cons, Hist.boundaryLoop, cut, ih, List.reverse_cons,
      List.takeWhile_append, List.length_reverse]
    by_cases full : (xs.reverse.takeWhile p).length = xs.length
    · simp only [full, ↓reduceIte]
      cases hp : p x <;> simp [hp, List.takeWhile] <;> omega
    · have bound := (List.takeWhile_sublist (l := xs.reverse) p).length_le
      simp only [List.length_reverse] at bound
      have notFull : (xs.reverse.takeWhile p).length ≠ xs.length + 1 := by omega
      simp only [full, notFull, ↓reduceIte]

@[simp] theorem prefixWhileLength_eq (h : Hist α) (p : α → Bool) :
    h.prefixWhileLength p = (h.toList.takeWhile p).length := by
  have hs := h.size_eq
  unfold Hist.prefixWhileLength Hist.length
  rw [hs]
  change Hist.boundaryLoop p (h.newest.length + 0) h.newest.length h.newest = _
  rw [boundary_loop_eq]
  split <;> simp_all [Hist.toList]

@[simp] theorem map_eq (h : Hist α) (f : α → β) : h.map f = h.toList.map f := by
  simp [Hist.map, Hist.toList, List.foldl_flip_cons_eq_append, List.map_reverse]

private theorem filter_loop (xs : List α) (p : α → Bool) (acc : List α) :
    xs.foldl (fun a x => if p x then x :: a else a) acc = xs.reverse.filter p ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.filter_append, ih]
    cases h : p x <;> simp [h, List.append_assoc]

@[simp] theorem filter_eq (h : Hist α) (p : α → Bool) : h.filter p = h.toList.filter p := by
  simpa only [Hist.filter, Hist.toList, List.append_nil] using filter_loop h.newest p []

private theorem filterMap_loop (xs : List α) (f : α → Option β) (acc : List β) :
    xs.foldl (Hist.filterMapStep f) acc = xs.reverse.filterMap f ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.filterMap_append, ih]
    cases h : f x <;> simp [Hist.filterMapStep, h, List.append_assoc]

@[simp] theorem filterMap_eq (h : Hist α) (f : α → Option β) :
    h.filterMap f = h.toList.filterMap f := by
  simpa only [Hist.filterMap, Hist.toList, List.append_nil] using filterMap_loop h.newest f []

private theorem flatMap_loop (xs : List α) (f : α → List β) (acc : List β) :
    xs.foldl (fun a x => f x ++ a) acc = xs.reverse.flatMap f ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]

@[simp] theorem flatMap_eq (h : Hist α) (f : α → List β) : h.flatMap f = h.toList.flatMap f := by
  simpa only [Hist.flatMap, Hist.toList, List.append_nil] using flatMap_loop h.newest f []

private theorem dropLoop_eq (n : Nat) (xs acc : List α) :
    Hist.dropLoop n xs acc = (xs.take n).reverse ++ acc := by
  induction n generalizing xs acc with
  | zero => simp [Hist.dropLoop]
  | succ n ih =>
    cases xs with
    | nil => simp [Hist.dropLoop]
    | cons x xs =>
      simp [Hist.dropLoop, ih, List.take_succ_cons, List.reverse_cons, List.append_assoc]

@[simp] theorem drop_eq (h : Hist α) (n : Nat) : h.drop n = h.toList.drop n := by
  simp only [Hist.drop, Hist.length, h.size_eq, dropLoop_eq, List.append_nil, Hist.toList]
  exact List.drop_reverse.symm

@[simp] theorem take_eq (h : Hist α) (n : Nat) : h.take n = h.toList.take n := by
  simp only [Hist.take, Hist.length, h.size_eq, Hist.toList]
  exact List.take_reverse.symm

@[simp] theorem toList_keepPrefix (h : Hist α) (n : Nat) :
    (h.keepPrefix n).toList = h.toList.take n := by
  simp only [Hist.keepPrefix, Hist.toList, h.size_eq]
  exact List.take_reverse.symm

@[simp] theorem keepPrefix_ofList (xs : List α) (n : Nat) :
    (Hist.ofList xs).keepPrefix n = Hist.ofList (xs.take n) :=
  ext_toList (by simp)

@[simp] theorem toList_keep (h : Hist α) (p : α → Bool) :
    (h.keep p).toList = h.toList.filter p := by
  simp [Hist.keep, Hist.toList, List.filter_reverse]

@[simp] theorem getLast?_eq (h : Hist α) : h.getLast? = h.toList.getLast? := by
  simp [Hist.getLast?, Hist.toList, List.getLast?_reverse]

theorem get?_eq (h : Hist α) (i : Nat) : h.get? i = h.toList[i]? := by
  have hs := h.size_eq
  by_cases inside : i < h.length
  · have inside' : i < h.newest.length := by simpa [Hist.length, hs] using inside
    simp only [Hist.get?, inside, ↓reduceIte]
    simp only [Hist.length, hs, Hist.toList]
    exact (List.getElem?_reverse inside').symm
  · simp only [Hist.get?, inside, ↓reduceIte]
    exact (List.getElem?_eq_none
      (by simpa [Hist.toList, Hist.length, hs] using Nat.le_of_not_gt inside)).symm

@[simp] theorem getElem?_eq (h : Hist α) (i : Nat) : h[i]? = h.toList[i]? := get?_eq h i

end FvapiProof.Store.Hist
