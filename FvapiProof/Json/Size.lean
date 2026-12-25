import FvapiProof.Json.Print
import Fvapi.Json.Size

/-! `printSize` = the canonical text's length = `(print v).size` (SW-N26 count-only sizing). -/

namespace FvapiProof.Json.Size

open Fvapi.Json FvapiSpec.Json

theorem charSize_eq (c : Char) : charSize c = (escapeChar c).length := by
  unfold charSize escapeChar
  repeat' first
    | split
    | simp_all

theorem foldl_charSize (cs : List Char) (n : Nat) :
    cs.foldl (fun total c => total + charSize c) n = n + (cs.flatMap escapeChar).length := by
  induction cs generalizing n with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.flatMap_cons, List.length_append, charSize_eq]
    omega

theorem strSize_eq (s : String) : strSize s = (strText s).length := by
  simp only [strSize, String.foldl_eq_foldl_toList, foldl_charSize, strText, List.length_cons,
    List.length_append, List.length_nil]
  omega

theorem intSize_eq (n : Int) : intSize n = (intText n).length := by
  unfold intSize intText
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

end FvapiProof.Json.Size
