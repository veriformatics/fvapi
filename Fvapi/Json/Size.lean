import Fvapi.Json.Print

/-! SW-N26 count-only sizing: the bytes `print` would produce, computed without building them
(`FvapiProof.Json.Size.printSize_eq`: `printSize v = (print v).size`). -/

namespace Fvapi.Json

/-- Bytes `pushByte` appends for `b`. -/
@[inline] def byteSize (b : UInt8) : Nat :=
  if !escaped b then 1
  else if b == 0x22 || b == 0x5C || b == 0x08 || b == 0x0C || b == 0x0A || b == 0x0D ||
    b == 0x09 then 2
  else 6

/-- `total` + the bytes a string literal holds for the bytes of `s` from `i` on. -/
def bytesSize (s : String) (i total : Nat) : Nat :=
  if h : i < s.utf8ByteSize then bytesSize s (i + 1) (total + byteSize (s.getUTF8Byte ⟨i⟩ h))
  else total
termination_by s.utf8ByteSize - i

/-- Bytes `pushStr` appends for `s`, quotes included. -/
def strSize (s : String) : Nat := bytesSize s 0 2

/-- Decimal digits of `n`. -/
def natSize (n : Nat) : Nat := if n < 10 then 1 else natSize (n / 10) + 1

/-- Bytes `pushInt` appends for `n`. -/
def intSize (n : Int) : Nat := (if n < 0 then 1 else 0) + natSize n.natAbs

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
