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

def page (collection : List Value) (position limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) : Page :=
  let remaining := collection.drop position
  let length := pageLength remaining limit budget encodedSize
  ⟨remaining.take length,
    if length < remaining.length then some (position + length) else none, collection.length⟩

end Fvapi.Store
