import FvapiProof.Json.Print
import Fvapi.Json.Size

/-! `printSize` = the canonical text's length = `(print v).size` (SW-N26 count-only sizing). -/

namespace FvapiProof.Json.Size

open Fvapi.Json FvapiSpec.Json

theorem byteSize_eq (b : UInt8) : byteSize b = (byteText b).length := by
  unfold byteSize byteText
  repeat' split
  all_goals simp_all

theorem bytesSize_eq (s : String) (i total : Nat) :
    bytesSize s i total = total + ((bytesAt s.toByteArray i).flatMap byteText).length := by
  fun_induction bytesSize s i total with
  | case1 i total h ih =>
    rw [ih, bytesAt_cons (b := s.toByteArray) (i := i) h, List.flatMap_cons, List.length_append,
      byteSize_eq, Nat.add_assoc]
    rfl
  | case2 i total h =>
    rw [bytesAt_nil (by exact Nat.le_of_not_lt h)]
    rfl

theorem strSize_eq (s : String) : strSize s = (strText s).length := by
  rw [strSize, bytesSize_eq, strText_bytes]
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

theorem natSize_eq (n : Nat) : natSize n = (Nat.toDigits 10 n).length := by
  fun_induction natSize n with
  | case1 n small => rw [Nat.toDigits_of_lt_base small]; rfl
  | case2 n large ih =>
    rw [ih, Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ n)]
    simp

theorem intSize_eq (n : Int) : intSize n = (intText n).length := by
  unfold intSize intText
  rw [natSize_eq]
  split <;> simp <;> omega

mutual
theorem printSize_canonical : (v : Value) → printSize v = (canonical v).length
  | .null => by simp [printSize, canonical]
  | .bool true => by simp [printSize, canonical]
  | .bool false => by simp [printSize, canonical]
  | .int n => by simp [printSize, canonical, intSize_eq]
  | .str s => by simp [printSize, canonical, strSize_eq]
  | .arr xs => by
    rw [printSize, listSize_canonical xs]
    simp only [canonical, List.length_cons, List.length_append, List.length_nil]
  | .obj ms => by
    rw [printSize, membersSize_canonical ms]
    simp only [canonical, List.length_cons, List.length_append, List.length_nil]
termination_by v => sizeOf v

theorem listSize_canonical : (xs : List Value) → listSize xs = (canonicalList xs).length
  | [] => by simp [listSize, canonicalList]
  | [v] => by simpa only [listSize, canonicalList] using printSize_canonical v
  | v :: w :: vs => by
    rw [listSize, listSize_canonical (w :: vs), printSize_canonical v]
    · simp only [canonicalList, List.length_cons, List.length_append]
      omega
    · simp
termination_by xs => sizeOf xs

theorem membersSize_canonical : (ms : List (String × Value)) →
    membersSize ms = (canonicalMembers ms).length
  | [] => by simp [membersSize, canonicalMembers]
  | [(k, v)] => by
    rw [membersSize, printSize_canonical v, strSize_eq]
    simp only [canonicalMembers, List.length_cons, List.length_append]
    omega
  | (k, v) :: p :: ms => by
    rw [membersSize, membersSize_canonical (p :: ms), printSize_canonical v, strSize_eq]
    · simp only [canonicalMembers, List.length_cons, List.length_append]
      omega
    · simp
termination_by ms => sizeOf ms
end

/-- The canonical text's byte count, computed without printing it. -/
theorem printSize_eq (v : Value) : printSize v = (print v).size := by
  rw [printSize_canonical, ← FvapiProof.Json.print_exact v, Array.length_toList]
  rfl

/-! ### Closed forms -/

/-- One member's printed size inside an object (key, colon, value). -/
def memberSize (m : String × Value) : Nat := strSize m.1 + 1 + printSize m.2

theorem listSize_closed : ∀ xs : List Value, listSize xs = (xs.map printSize).sum + (xs.length - 1)
  | [] => rfl
  | [v] => by simp [listSize]
  | v :: w :: vs => by
    have ih := listSize_closed (w :: vs)
    show printSize v + 1 + listSize (w :: vs) = _
    rw [ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem membersSize_closed : ∀ ms : List (String × Value),
    membersSize ms = (ms.map memberSize).sum + (ms.length - 1)
  | [] => rfl
  | [(k, v)] => by simp [membersSize, memberSize]
  | (k, v) :: m :: ms => by
    have ih := membersSize_closed (m :: ms)
    show strSize k + 1 + printSize v + 1 + membersSize (m :: ms) = _
    rw [ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons, memberSize]
    omega

/-- A code-built object's size: braces + its members' sizes + the commas between them (any
order: `Value.object` sorts, a permutation). -/
theorem printSize_object (ms : List (String × Value)) :
    printSize (Value.object ms) = 2 + (ms.map memberSize).sum + (ms.length - 1) := by
  have perm : (Value.sortMembers ms).Perm ms := List.mergeSort_perm _ _
  show membersSize (Value.sortMembers ms) + 2 = _
  rw [membersSize_closed, (perm.map memberSize).sum_nat, perm.length_eq]
  omega

theorem printSize_arr (xs : List Value) : printSize (.arr xs) = listSize xs + 2 := rfl

end FvapiProof.Json.Size
