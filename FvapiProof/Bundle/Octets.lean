import Fvapi.Bundle.Archive
import FvapiSpec.Ustar

/-! An archive's bytes as lists of octets: where a field stands, what its digits say. -/
namespace FvapiProof.Bundle

open Fvapi.Bundle
open Fvapi.Bundle.Archive
open FvapiSpec.Ustar (Octets part text number octal value)

/-- The octets of `bytes`. -/
abbrev oct (bytes : ByteArray) : Octets := bytes.data.toList

theorem oct_append (first second : ByteArray) :
    oct (first ++ second) = oct first ++ oct second := by
  simp [oct]

theorem oct_zeros (count : Nat) : oct (zeros count) = List.replicate count 0 := by
  simp [oct, zeros]

theorem oct_push (bytes : ByteArray) (byte : UInt8) :
    oct (bytes.push byte) = oct bytes ++ [byte] := by
  simp [oct]

theorem oct_extract (bytes : ByteArray) (start stop : Nat) :
    oct (bytes.extract start stop) = ((oct bytes).drop start).take (stop - start) := by
  simp [oct, List.extract_eq_take_drop]

theorem oct_length (bytes : ByteArray) : (oct bytes).length = bytes.size := by
  simp [oct]

theorem oct_inj {first second : ByteArray} (same : oct first = oct second) : first = second :=
  ByteArray.ext (Array.toList_inj.mp same)

theorem oct_field (words : ByteArray) (length : Nat) :
    oct (Archive.field words length) = oct words ++ List.replicate (length - words.size) 0 := by
  rw [Archive.field, oct_append, oct_zeros]

/-! ## Places -/

theorem part_at {whole before here behind : Octets} {start length : Nat}
    (same : whole = before ++ (here ++ behind)) (first : before.length = start)
    (long : here.length = length) : part whole start length = here := by
  subst same; subst first; subst long
  simp [part]

theorem text_ended {words : Octets} (clean : ∀ octet ∈ words, octet ≠ 0) (count : Nat) :
    text (words ++ List.replicate count 0) = words := by
  have most : ∀ octet ∈ words, decide (octet ≠ 0) = true := fun octet member =>
    decide_eq_true (clean octet member)
  rw [text, List.takeWhile_append_of_pos most]
  cases count <;> simp [List.replicate_succ]

theorem text_zeros (count : Nat) : text (List.replicate count 0) = [] := by
  cases count <;> simp [text, List.replicate_succ]

/-! ## Numbers -/

theorem value_snoc (digits : Octets) (digit : UInt8) :
    value (digits ++ [digit]) = value digits * 8 + (digit.toNat - 48) := by
  simp [value, List.foldl_append]

theorem octal_length (digits number : Nat) :
    (oct (Archive.octal digits number)).length = digits := by
  induction digits generalizing number with
  | zero => simp [Archive.octal, oct]
  | succ digits step => rw [Archive.octal, oct_push, List.length_append, step]; rfl

theorem digit_value (number : Nat) : ((48 + number % 8).toUInt8).toNat = 48 + number % 8 := by
  have small : 48 + number % 8 < 256 := by omega
  simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem octal_value (digits number : Nat) :
    value (oct (Archive.octal digits number)) = number % 8 ^ digits := by
  induction digits generalizing number with
  | zero => simp [Archive.octal, oct, value, Nat.mod_one]
  | succ digits step =>
    rw [Archive.octal, oct_push, value_snoc, step, digit_value, Nat.pow_succ', Nat.mod_mul]
    omega

theorem octal_digits (digits number : Nat) :
    ∀ octet ∈ oct (Archive.octal digits number), octal octet = true := by
  induction digits generalizing number with
  | zero => simp [Archive.octal, oct]
  | succ digits step =>
    intro octet member
    rw [Archive.octal, oct_push, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact step _ _ member
    · simp only [FvapiSpec.Ustar.octal, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        digit_value]
      refine ⟨?_, ?_⟩ <;> simp <;> omega

/-- Octal digits with a zero byte or a space behind them say their number. -/
theorem number_octal {digits number_ : Nat} (some_ : 0 < digits) (small : number_ < 8 ^ digits)
    {next : UInt8} (ends : next = 0 ∨ next = 32) (behind : Octets) :
    number (oct (Archive.octal digits number_) ++ next :: behind) = some number_ := by
  have all := octal_digits digits number_
  have long := octal_length digits number_
  have says := octal_value digits number_
  rw [Nat.mod_eq_of_lt small] at says
  generalize oct (Archive.octal digits number_) = shown at all long says
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, shown = first :: rest := by
    cases shown with
    | nil => simp at long; omega
    | cons first rest => exact ⟨first, rest, rfl⟩
  have firstOctal := all first (.head _)
  have noSpace : first ≠ 32 := by rintro rfl; exact absurd firstOctal (by decide)
  have nextNone : octal next = false := by rcases ends with rfl | rfl <;> decide
  have digitsAre : ((first :: rest) ++ next :: behind).takeWhile octal = first :: rest := by
    rw [List.takeWhile_append_of_pos all, List.takeWhile_cons, nextNone]
    simp
  have restIs : ((first :: rest) ++ next :: behind).dropWhile octal = next :: behind := by
    rw [List.dropWhile_append_of_pos all, List.dropWhile_cons, nextNone]
    simp
  have spaces : ((first :: rest) ++ next :: behind).dropWhile (· = 32) =
      (first :: rest) ++ next :: behind := by
    rw [List.cons_append, List.dropWhile_cons]; simp [noSpace]
  simp only [number, spaces, digitsAre, restIs, ends, ite_true, says, reduceCtorEq, ite_false]

end FvapiProof.Bundle
