import Fvapi.Store.Model

namespace Fvapi.Store

open Fvapi.Json

structure Page where
  items : List Value
  next : Option Nat
  total : Nat
  deriving Repr

def fittingPageLengths (remaining : List Value) (limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) : List Nat :=
  (List.range' 1 (min limit remaining.length)).filter fun candidate =>
    encodedSize (remaining.take candidate) (decide (candidate < remaining.length)) ≤ budget

/-- Owner size functions need not be monotone; take the greatest fitting complete prefix. -/
def pageLength (remaining : List Value) (limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) : Nat :=
  if remaining.isEmpty ∨ limit = 0 then 0
  else if budget < encodedSize (remaining.take 1) (decide (1 < remaining.length)) then 1
  else ((fittingPageLengths remaining limit budget encodedSize).max?).getD 1

/-- The longest candidate that fits, tried from `candidate` down. -/
def longestFitting (remaining : List Value) (budget : Nat)
    (encodedSize : List Value → Bool → Nat) : Nat → Nat
  | 0 => 1
  | candidate + 1 =>
    if encodedSize (remaining.take (candidate + 1)) (decide (candidate + 1 < remaining.length)) ≤
      budget then candidate + 1
    else longestFitting remaining budget encodedSize candidate

/-- `pageLength`: two sizes where the longest candidate fits, one more a step below it. -/
def pageLengthDown (remaining : List Value) (limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) : Nat :=
  if remaining.isEmpty ∨ limit = 0 then 0
  else if budget < encodedSize (remaining.take 1) (decide (1 < remaining.length)) then 1
  else longestFitting remaining budget encodedSize (min limit remaining.length)

private theorem longestFitting_eq (remaining : List Value) (budget : Nat)
    (encodedSize : List Value → Bool → Nat) (candidates : Nat) :
    (((List.range' 1 candidates).filter fun candidate =>
      encodedSize (remaining.take candidate) (decide (candidate < remaining.length)) ≤
        budget).max?).getD 1 = longestFitting remaining budget encodedSize candidates := by
  induction candidates with
  | zero => rfl
  | succ candidates ih =>
    rw [List.range'_1_concat, List.filter_append, longestFitting, Nat.add_comm 1 candidates]
    by_cases fits : encodedSize (remaining.take (candidates + 1))
        (decide (candidates + 1 < remaining.length)) ≤ budget
    · have greatest : (((List.range' 1 candidates).filter fun candidate =>
          decide (encodedSize (remaining.take candidate) (decide (candidate < remaining.length)) ≤
            budget)) ++ [candidates + 1]).max? = some (candidates + 1) := by
        rw [List.max?_eq_some_iff]
        refine ⟨by simp, fun other member => ?_⟩
        rcases List.mem_append.mp member with earlier | last
        · have := List.mem_range'_1.mp (List.mem_filter.mp earlier).1
          omega
        · simp only [List.mem_singleton] at last
          omega
      simp only [List.filter_cons, fits, decide_true, ↓reduceIte, List.filter_nil, greatest,
        Option.getD_some]
    · simp only [List.filter_cons, fits, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.append_nil, ih]

@[csimp] theorem pageLength_eq_down : @pageLength = @pageLengthDown := by
  funext remaining limit budget encodedSize
  unfold pageLength pageLengthDown fittingPageLengths
  rw [longestFitting_eq]

def page (collection : List Value) (position limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) : Page :=
  let remaining := collection.drop position
  let length := pageLength remaining limit budget encodedSize
  ⟨remaining.take length,
    if length < remaining.length then some (position + length) else none, collection.length⟩

end Fvapi.Store
