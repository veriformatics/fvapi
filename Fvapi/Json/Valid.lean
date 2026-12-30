import Fvapi.Json.Value

/-! The profile's limits, and one walk that decides that a value is one the decoder can return
(`FvapiSpec.Json.Valid`; `FvapiProof/Json/Valid.lean`): what the parser read needs no second look,
and a built value's text decodes to the value itself. -/

namespace Fvapi.Json

/-- Largest integer magnitude: |n| ≤ 2^53 − 1 (`docs/api.md`). Inlined, the compiler would read the
literal's decimal text again at each digit parsed. -/
@[noinline] def maxInt : Nat := 2 ^ 53 - 1

/-- Largest string or key, in UTF-8 bytes. -/
def maxStringBytes : Nat := 65536

/-- Largest nesting depth, the root container counting 1. -/
def maxDepth : Nat := 32

mutual
/-- At most `depth` containers deep, integers + strings in range, every object's keys strictly
ascend. -/
def validIn (depth : Nat) : Value → Bool
  | .int n => n.natAbs ≤ maxInt
  | .str s => s.utf8ByteSize ≤ maxStringBytes
  | .arr xs => match depth with
    | 0 => false
    | depth + 1 => validList depth xs
  | .obj ms => match depth with
    | 0 => false
    | depth + 1 => validMembers depth none ms
  | _ => true
def validList (depth : Nat) : List Value → Bool
  | [] => true
  | v :: vs => validIn depth v && validList depth vs
/-- `before` = the key in front of these members. -/
def validMembers (depth : Nat) (before : Option String) : List (String × Value) → Bool
  | [] => true
  | (k, v) :: ms =>
    (match before with | none => true | some b => decide (b < k)) &&
      decide (k.utf8ByteSize ≤ maxStringBytes) && validIn depth v &&
        validMembers depth (some k) ms
end

/-- The decoder can return `v`. -/
def valid (v : Value) : Bool := validIn maxDepth v

end Fvapi.Json
