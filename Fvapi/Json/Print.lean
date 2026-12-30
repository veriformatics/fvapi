import Fvapi.Json.Value

/-! Canonical text (`docs/contracts/U3-codecs.md` J4 = jq `-S -c` without its final LF on valid
values), proven equal to `FvapiSpec.Json.canonical` (`FvapiProof/Json.lean`). -/

namespace Fvapi.Json

/-- Lowercase hex digit of `n < 16`. -/
def hexByte (n : Nat) : UInt8 := if n < 10 then (0x30 + n).toUInt8 else (0x57 + n).toUInt8

/-- A byte that a string literal spells otherwise. UTF-8 bytes past ASCII are all ≥ 0x80 ⇒ the
question needs no scalar decoded. -/
@[inline] def escaped (b : UInt8) : Bool := b < 0x20 || b == 0x22 || b == 0x5C || b == 0x7F

/-- One byte inside a string literal: the seven short escapes, `\u00xx` for the other C0
controls + DEL, every other byte as it is. -/
def pushByte (out : ByteArray) (b : UInt8) : ByteArray :=
  if !escaped b then out.push b
  else if b == 0x22 || b == 0x5C then (out.push 0x5C).push b
  else if b == 0x08 then (out.push 0x5C).push 0x62
  else if b == 0x0C then (out.push 0x5C).push 0x66
  else if b == 0x0A then (out.push 0x5C).push 0x6E
  else if b == 0x0D then (out.push 0x5C).push 0x72
  else if b == 0x09 then (out.push 0x5C).push 0x74
  else
    out.push 0x5C |>.push 0x75 |>.push 0x30 |>.push 0x30 |>.push (hexByte (b.toNat / 16))
      |>.push (hexByte (b.toNat % 16))

/-- One scalar inside a string literal. -/
def pushChar (out : ByteArray) (c : Char) : ByteArray :=
  (String.utf8EncodeChar c).foldl pushByte out

/-- The bytes of a short string from `i` on, one by one: no copy of the string is made. -/
def pushBytes (out : ByteArray) (s : String) (i : Nat) : ByteArray :=
  if h : i < s.utf8ByteSize then pushBytes (pushByte out (s.getUTF8Byte ⟨i⟩ h)) s (i + 1)
  else out
termination_by s.utf8ByteSize - i

/-- The bytes of `s` from `start` on; `[start, i)` needs no escape + is copied as one run. -/
def pushRuns (out s : ByteArray) (start i : Nat) : ByteArray :=
  if h : i < s.size then
    if escaped s[i] then
      pushRuns (pushByte (s.copySlice start out out.size (i - start) false) s[i]) s (i + 1) (i + 1)
    else pushRuns out s start (i + 1)
  else s.copySlice start out out.size (i - start) false
termination_by s.size - i

/-- Below 24 bytes the byte loop costs less than the string's copy as an array. -/
def pushStr (out : ByteArray) (s : String) : ByteArray :=
  let out := out.push 0x22
  (if s.utf8ByteSize < 24 then pushBytes out s 0 else pushRuns out s.toUTF8 0 0).push 0x22

/-- The decimal digits of `n`, first digit first. -/
def pushNat (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 10 then out.push (0x30 + n).toUInt8
  else (pushNat out (n / 10)).push (0x30 + n % 10).toUInt8

/-- Shortest decimal, `-` only when negative. -/
def pushInt (out : ByteArray) (n : Int) : ByteArray :=
  pushNat (if n < 0 then out.push 0x2D else out) n.natAbs

mutual
/-- Appends the canonical text of `v`: no whitespace, members in stored order. Siblings loop
(self tail calls); only nesting recurses. -/
def printTo (out : ByteArray) : Value → ByteArray
  | .null => out.push 0x6E |>.push 0x75 |>.push 0x6C |>.push 0x6C
  | .bool true => out.push 0x74 |>.push 0x72 |>.push 0x75 |>.push 0x65
  | .bool false => out.push 0x66 |>.push 0x61 |>.push 0x6C |>.push 0x73 |>.push 0x65
  | .int n => pushInt out n
  | .str s => pushStr out s
  | .arr xs => (printList (out.push 0x5B) xs).push 0x5D
  | .obj ms => (printMembers (out.push 0x7B) ms).push 0x7D
def printList (out : ByteArray) : List Value → ByteArray
  | [] => out
  | [v] => printTo out v
  | v :: vs => printList ((printTo out v).push 0x2C) vs
def printMembers (out : ByteArray) : List (String × Value) → ByteArray
  | [] => out
  | [(k, v)] => printTo ((pushStr out k).push 0x3A) v
  | (k, v) :: ms => printMembers ((printTo ((pushStr out k).push 0x3A) v).push 0x2C) ms
end

/-- The canonical text of `v`. -/
def print (v : Value) : ByteArray := printTo .empty v

end Fvapi.Json
