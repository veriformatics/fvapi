import FvapiSpec.StoreModel
import FvapiProof.Store.Model.Basic

namespace FvapiProof.Store.Model

open FvapiSpec.Store

private theorem counterSound (old amount : Nat) :
    CounterOutcome old amount (FvapiSpec.StoreModel.counter old amount) := by
  by_cases invalid : Fvapi.Store.maxNumber < old
  · simp only [FvapiSpec.StoreModel.counter, Fvapi.Store.counter, ite_eq_left invalid,
      FvapiSpec.StoreModel.toError]
    exact CounterOutcome.invalid invalid
  · by_cases overflow : Fvapi.Store.maxNumber < old + amount
    · simp only [FvapiSpec.StoreModel.counter, Fvapi.Store.counter, ite_eq_right invalid,
        ite_eq_left overflow, FvapiSpec.StoreModel.toError]
      exact CounterOutcome.exhausted (Nat.le_of_not_gt invalid) overflow
    · simp only [FvapiSpec.StoreModel.counter, Fvapi.Store.counter, ite_eq_right invalid,
        ite_eq_right overflow]
      exact CounterOutcome.ok (Nat.le_of_not_gt invalid) (Nat.le_of_not_gt overflow)

theorem counterExact :
  ∀ old amount result, FvapiSpec.StoreModel.counter old amount = result ↔
      FvapiSpec.Store.CounterOutcome old amount result := by
  intro old amount result
  constructor
  · intro equality
    rw [← equality]
    exact counterSound old amount
  · intro relation
    rcases FvapiProof.Store.counterModelExact.1 old amount with ⟨value, _, unique⟩
    exact (unique _ (counterSound old amount)).symm.trans (unique _ relation)

private theorem allocationDeterministic {used : List String} {budget : Nat}
    {input remaining otherRemaining : List Entropy}
    {result otherResult : Except AllocationError String}
    (first : Allocate used budget input result remaining)
    (second : Allocate used budget input otherResult otherRemaining) :
    result = otherResult ∧ remaining = otherRemaining := by
  induction first generalizing otherResult otherRemaining with
  | empty positive => cases second; exact ⟨rfl, rfl⟩
  | unavailable positive => cases second; exact ⟨rfl, rfl⟩
  | fresh positive grammar unused =>
    cases second with
    | fresh _ _ _ => exact ⟨rfl, rfl⟩
    | exhausted _ used => exact False.elim (unused used)
    | collision _ _ used _ => exact False.elim (unused used)
  | exhausted grammar used =>
    cases second with
    | fresh _ _ unused => exact False.elim (unused used)
    | exhausted _ _ => exact ⟨rfl, rfl⟩
    | collision positive _ _ _ => omega
  | collision positive grammar used rest ih =>
    cases second with
    | fresh _ _ unused => exact False.elim (unused used)
    | exhausted _ _ => omega
    | collision _ _ _ next => exact ih next

private theorem entropyTail (head : Fvapi.Store.Entropy) (rest : List Fvapi.Store.Entropy)
    (valid : EntropyValid ((head :: rest).map FvapiSpec.StoreModel.toEntropy)) :
    EntropyValid (rest.map FvapiSpec.StoreModel.toEntropy) := by
  refine ⟨valid.1, ?_⟩
  intro event member
  exact valid.2 event (by simp only [List.map_cons, List.mem_cons]; exact Or.inr member)

private theorem allocationSound (budget : Nat) (used : List String)
    (input : List Fvapi.Store.Entropy) (positive : 0 < budget)
    (valid : EntropyValid (input.map FvapiSpec.StoreModel.toEntropy)) :
    Allocate used budget (input.map FvapiSpec.StoreModel.toEntropy)
      (FvapiSpec.StoreModel.allocation used budget input).1
      (FvapiSpec.StoreModel.allocation used budget input).2 := by
  induction budget generalizing used input with
  | zero => omega
  | succ budget ih =>
    cases input with
    | nil => exact Allocate.empty positive
    | cons head rest =>
      cases head with
      | unavailable => exact Allocate.unavailable positive
      | candidate candidate =>
        have grammar : Hex 32 candidate := valid.2 (.candidate candidate) (by
          simp [FvapiSpec.StoreModel.toEntropy])
        have spelling : ¬ (candidate.utf8ByteSize ≠ 32 ∨
            candidate.toList.all Fvapi.Store.lowerHex ≠ true) := by
          change ¬ (candidate.utf8ByteSize ≠ 32 ∨ candidate.toList.all lowerHex ≠ true)
          exact not_or_intro (not_not_intro grammar.1) (not_not_intro grammar.2)
        by_cases usedBefore : candidate ∈ used
        · by_cases last : budget = 0
          · subst budget
            simpa only [FvapiSpec.StoreModel.allocation, Fvapi.Store.allocate,
              Fvapi.Store.allocateWith, List.contains_iff_mem,
              FvapiSpec.StoreModel.toEntropy, List.map_cons, ite_eq_right spelling,
              ite_eq_left usedBefore, FvapiSpec.StoreModel.toAllocationError, ite_self] using
              Allocate.exhausted (rest := rest.map FvapiSpec.StoreModel.toEntropy)
                grammar usedBefore
          · have previous := ih used rest (by omega) (entropyTail (.candidate candidate) rest valid)
            simpa only [FvapiSpec.StoreModel.allocation, Fvapi.Store.allocate,
              Fvapi.Store.allocateWith, List.contains_iff_mem,
              FvapiSpec.StoreModel.toEntropy, List.map_cons, ite_eq_right spelling,
              ite_eq_left usedBefore, ite_eq_right last] using
              Allocate.collision (by omega) grammar usedBefore previous
        · simpa only [FvapiSpec.StoreModel.allocation, Fvapi.Store.allocate,
          Fvapi.Store.allocateWith, List.contains_iff_mem,
            FvapiSpec.StoreModel.toEntropy, List.map_cons, ite_eq_right spelling,
            ite_eq_right usedBefore] using
            Allocate.fresh (rest := rest.map FvapiSpec.StoreModel.toEntropy)
              positive grammar usedBefore

theorem allocationExact :
  ∀ used input result remaining,
      FvapiSpec.Store.EntropyValid (input.map FvapiSpec.StoreModel.toEntropy) →
      (FvapiSpec.StoreModel.allocation used 8 input = (result, remaining) ↔
        FvapiSpec.Store.Allocate used 8 (input.map FvapiSpec.StoreModel.toEntropy) result
          remaining) := by
  intro used input result remaining valid
  have sound := allocationSound 8 used input (by decide) valid
  constructor
  · intro equality
    rw [equality] at sound
    exact sound
  · intro relation
    rcases allocationDeterministic sound relation with ⟨resultEqual, remainingEqual⟩
    exact Prod.ext resultEqual remainingEqual

end FvapiProof.Store.Model
