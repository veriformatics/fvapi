import FvapiSpec.StoreModel

namespace FvapiProof.Store.Model

open FvapiSpec.Store Fvapi.Json

private theorem fittingMember (remaining : List Value) (limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) (n : Nat) :
    n ∈ Fvapi.Store.fittingPageLengths remaining limit budget encodedSize ↔
      0 < n ∧ n ≤ limit ∧ n ≤ remaining.length ∧
        encodedSize (remaining.take n) (decide (n < remaining.length)) ≤ budget := by
  simp only [Fvapi.Store.fittingPageLengths, List.mem_filter, List.mem_range',
    Nat.one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨index, indexBound, equality⟩, fits⟩
    have lower := Nat.min_le_left limit remaining.length
    have upper := Nat.min_le_right limit remaining.length
    exact ⟨by omega, by omega, by omega, fits⟩
  · rintro ⟨positive, limitBound, rangeBound, fits⟩
    have bound : n ≤ min limit remaining.length := Nat.le_min.mpr ⟨limitBound, rangeBound⟩
    exact ⟨⟨n - 1, by omega, by omega⟩, fits⟩

private theorem chosenLength (remaining : List Value) (limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) (nonempty : remaining ≠ [])
    (limitPositive : 0 < limit) :
    let n := Fvapi.Store.pageLength remaining limit budget encodedSize
    0 < n ∧ n ≤ limit ∧ n ≤ remaining.length ∧
      (if budget < encodedSize (remaining.take 1) (decide (1 < remaining.length)) then n = 1
       else encodedSize (remaining.take n) (decide (n < remaining.length)) ≤ budget ∧
         ∀ m, n < m → m ≤ limit → m ≤ remaining.length →
           budget < encodedSize (remaining.take m) (decide (m < remaining.length))) := by
  have positiveLength : 0 < remaining.length := by
    cases remaining <;> simp_all
  unfold Fvapi.Store.pageLength
  split
  · rename_i impossible
    have notEmpty : remaining.isEmpty = false := by cases remaining <;> simp_all
    simp only [notEmpty, Bool.false_eq_true, false_or] at impossible
    omega
  · split
    · simp_all
      constructor <;> omega
    · rename_i firstFits
      have oneMember : 1 ∈ Fvapi.Store.fittingPageLengths remaining limit budget encodedSize :=
        (fittingMember remaining limit budget encodedSize 1).mpr
          ⟨by decide, limitPositive, positiveLength, by omega⟩
      cases maximum : (Fvapi.Store.fittingPageLengths remaining limit budget encodedSize).max? with
      | none =>
        have empty := List.max?_eq_none_iff.mp maximum
        simp only [empty, List.not_mem_nil] at oneMember
      | some n =>
        simp only [Option.getD_some]
        rcases List.max?_eq_some_iff.mp maximum with ⟨member, greatest⟩
        rcases (fittingMember remaining limit budget encodedSize n).mp member with
          ⟨positive, limitBound, rangeBound, fits⟩
        refine ⟨positive, limitBound, rangeBound, fits, ?_⟩
        intro m greater mLimit mRange
        apply Nat.lt_of_not_ge
        intro mFits
        have mMember := (fittingMember remaining limit budget encodedSize m).mpr
          ⟨by omega, mLimit, mRange, mFits⟩
        have := greatest m mMember
        omega

theorem pageExact :
  ∀ collection position limit budget encodedSize,
      position ≤ collection.length → 0 < limit → limit ≤ 1000 → 0 < budget →
      FvapiSpec.Store.PageExact collection position limit budget encodedSize
        (FvapiSpec.StoreModel.page collection position limit budget encodedSize) := by
  intro collection position limit budget encodedSize positionBound limitPositive limitBound
    budgetPositive
  by_cases empty : collection.drop position = []
  · simp [FvapiSpec.StoreModel.page, FvapiSpec.StoreModel.toPage, Fvapi.Store.page,
      Fvapi.Store.pageLength, PageExact, empty, limitPositive, limitBound, budgetPositive,
      positionBound]
  · let n := Fvapi.Store.pageLength (collection.drop position) limit budget encodedSize
    rcases chosenLength (collection.drop position) limit budget encodedSize empty limitPositive with
      ⟨positive, nLimit, nRange, chosen⟩
    change PageExact collection position limit budget encodedSize
      ⟨(collection.drop position).take n,
        if n < (collection.drop position).length then some (position + n) else none,
        collection.length⟩
    refine ⟨limitPositive, limitBound, budgetPositive, positionBound, rfl, ?_⟩
    dsimp only
    rw [List.length_take, Nat.min_eq_left nRange]
    exact ⟨rfl, nLimit, nRange, rfl, fun impossible => False.elim (empty impossible),
      fun _ => ⟨positive, chosen⟩⟩

end FvapiProof.Store.Model
