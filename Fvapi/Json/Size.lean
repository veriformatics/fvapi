import Fvapi.Json.Print

/-! SW-N26 count-only sizing: the bytes `print` would produce, computed without building them
(`FvapiProof.Json.Size.printSize_eq`: `printSize v = (print v).size`). -/

namespace Fvapi.Json

/-- Bytes `pushChar` appends for `c`. -/
def charSize (c : Char) : Nat :=
  if c = '"' then 2
  else if c = '\\' then 2
  else if c.val = 0x08 then 2
  else if c.val = 0x0C then 2
  else if c = '\n' then 2
  else if c = '\r' then 2
  else if c = '\t' then 2
  else if c.val < 0x20 ∨ c.val = 0x7F then 6
  else c.utf8Size

/-- Bytes `pushStr` appends for `s`, quotes included (a fold: no code-point list is built). -/
def strSize (s : String) : Nat := s.foldl (fun total c => total + charSize c) 2

/-- Bytes `pushInt` appends for `n`. -/
def intSize (n : Int) : Nat := (if n < 0 then 1 else 0) + (Nat.toDigits 10 n.natAbs).length

mutual
/-- Bytes `printTo` appends for `v`. -/
def printSize : Value → Nat
  | .null => 4
  | .bool true => 4
  | .bool false => 5
  | .int n => intSize n
  | .str s => strSize s
  | .arr xs => listSize xs + 2
  | .obj ms => membersSize ms + 2
/-- Bytes `printList` appends for `xs`. -/
def listSize : List Value → Nat
  | [] => 0
  | [v] => printSize v
  | v :: vs => printSize v + 1 + listSize vs
/-- Bytes `printMembers` appends for `ms`. -/
def membersSize : List (String × Value) → Nat
  | [] => 0
  | [(k, v)] => strSize k + 1 + printSize v
  | (k, v) :: ms => strSize k + 1 + printSize v + 1 + membersSize ms
end

end Fvapi.Json
