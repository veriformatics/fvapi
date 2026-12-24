import FvapiSelf.DigestAnswer
import FvapiProof.Json.Corollaries

/-! Proofs of the digest-answer claims. -/

namespace FvapiProof.DigestAnswer

open Fvapi.DigestAnswer
open FvapiSpec.DigestAnswer (table object status record WellFormed)

/-! ## What is printed -/

theorem text_table (c : Cause) : c.text = (table c).1 := by cases c <;> rfl
theorem code_table (c : Cause) : c.code = (table c).2.1 := by cases c <;> rfl
theorem exit_table (c : Cause) : c.exit = (table c).2.2 := by cases c <;> rfl

theorem value_object (a : Answer) : a.value = object a := by
  cases a with
  | digest text => rfl
  | failure c d => simp only [Answer.value, object, text_table, code_table]

theorem print_record (a : Answer) : a.print = record a := by
  rw [Answer.print, record, value_object]

theorem exit_status (a : Answer) : a.exit = status a := by
  cases a with
  | digest text => rfl
  | failure c d => exact exit_table c

theorem print_exact : FvapiSelf.DigestAnswer.PrintExact :=
  fun a => ⟨print_record a, exit_status a⟩

/-! ## Well-formed answers -/

theorem hex_iff (c : Char) :
    (('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) = true ↔ c ∈ "0123456789abcdef".toList := by
  have chars : "0123456789abcdef".toList = ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9',
    'a', 'b', 'c', 'd', 'e', 'f'] := by decide
  rw [chars]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le, Char.ext_iff, ← UInt32.toNat_inj]
  simp only [Char.reduceVal, UInt32.reduceToNat]
  omega

theorem printable_iff (c : Char) :
    (!isControl c) = true ↔ 32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 160 ≤ c.toNat) := by
  simp only [isControl, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

theorem wellFormed_iff (a : Answer) : a.wellFormed = true ↔ WellFormed a := by
  cases a with
  | digest text =>
    simp only [Answer.wellFormed, isDigest, WellFormed, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, hex_iff]
    constructor
    · rintro ⟨⟨size, start⟩, digits⟩
      refine ⟨text.toList.drop 4, ?_, by rw [List.length_drop, size], digits⟩
      rw [← start, List.take_append_drop]
    · rintro ⟨hex, eq, size, digits⟩
      have start : "sd1:".toList = ['s', 'd', '1', ':'] := by decide
      rw [start] at eq ⊢
      rw [eq]
      exact ⟨⟨by simp [size], rfl⟩, digits⟩
  | failure c d =>
    simp only [Answer.wellFormed, isDetail, WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, printable_iff]

theorem size_ofList (l : List Char) : (String.ofList l).utf8ByteSize ≤ 4 * l.length := by
  induction l with
  | nil => decide
  | cons c l ih =>
    have := Char.utf8Size_le_four c
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
      List.length_cons]
    omega

theorem clean (text : String) (c : Char)
    (h : c ∈ text.toList.map fun c => if isControl c then ' ' else c) :
    (!isControl c) = true := by
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 h
  by_cases control : isControl d = true
  · simp only [control, ↓reduceIte]
    decide
  · simp [control]

theorem detail_exact : FvapiSelf.DigestAnswer.DetailExact := by
  intro cause text
  rw [← wellFormed_iff]
  show isDetail (detail text) = true
  simp only [detail, isDetail, Bool.and_eq_true, List.all_eq_true]
  split
  · rename_i short
    exact ⟨decide_eq_true short,
      fun c h => clean text c (by simpa only [String.toList_ofList] using h)⟩
  · constructor
    · apply decide_eq_true
      rw [String.utf8ByteSize_append]
      have := size_ofList ((String.ofList (text.toList.map fun c =>
        if isControl c then ' ' else c)).toList.take 1000)
      have cut := List.length_take_le 1000 (String.ofList (text.toList.map fun c =>
        if isControl c then ' ' else c)).toList
      have dots : " …".utf8ByteSize = 4 := by decide
      omega
    · intro c h
      rw [String.toList_append, String.toList_ofList, String.toList_ofList, List.mem_append] at h
      rcases h with h | h
      · exact clean text c (List.mem_of_mem_take h)
      · have dots : " …".toList = [' ', '…'] := by decide
        rw [dots] at h
        rcases List.mem_cons.1 h with rfl | h
        · decide
        · rw [List.mem_singleton.1 h]
          decide

/-! ## What is read -/

theorem named_value (a : Answer) : named a.value = some a := by
  cases a with
  | digest text => rfl
  | failure c d => cases c <;> simp [named, Answer.value, Cause.all, Cause.text]

theorem valid_object (a : Answer) (h : WellFormed a) : FvapiSpec.Json.Valid (object a) := by
  cases a with
  | digest text =>
    obtain ⟨hex, eq, size, -⟩ := h
    have small := size_ofList text.toList
    rw [String.ofList_toList, eq, List.length_append, size] at small
    have start : "sd1:".toList.length = 4 := by decide
    rw [start] at small
    refine ⟨by simp [object, FvapiSpec.Json.intsFit, FvapiSpec.Json.intsFitMembers], ?_,
      by simp [object, FvapiSpec.Json.depth, FvapiSpec.Json.depthMembers, FvapiSpec.Json.maxDepth],
      by simp [object, FvapiSpec.Json.keysAscend, FvapiSpec.Json.keysAscendMembers]⟩
    simp only [object, FvapiSpec.Json.stringsFit, FvapiSpec.Json.stringsFitMembers,
      FvapiSpec.Json.maxStringBytes, Bool.and_eq_true, and_true]
    exact ⟨by decide, decide_eq_true (by omega)⟩
  | failure c d =>
    have small := h.1
    refine ⟨by simp [object, FvapiSpec.Json.intsFit, FvapiSpec.Json.intsFitMembers], ?_,
      by simp [object, FvapiSpec.Json.depth, FvapiSpec.Json.depthMembers, FvapiSpec.Json.maxDepth],
      by simp [object, FvapiSpec.Json.keysAscend, FvapiSpec.Json.keysAscendMembers]⟩
    simp only [object, FvapiSpec.Json.stringsFit, FvapiSpec.Json.stringsFitMembers,
      FvapiSpec.Json.maxStringBytes, Bool.and_eq_true, and_true]
    refine ⟨⟨by decide, ?_⟩, ⟨by decide, decide_eq_true (by omega)⟩, by decide, ?_⟩ <;>
      cases c <;> decide

theorem body (b : ByteArray) (x : UInt8) : (b.push x).extract 0 ((b.push x).size - 1) = b := by
  rw [ByteArray.size_push, Nat.add_sub_cancel]
  apply ByteArray.ext
  rw [ByteArray.data_extract, ByteArray.data_push]
  exact (Array.extract_push_of_le (as := b.data) (Nat.le_refl _)).trans Array.extract_size

theorem read_exact : FvapiSelf.DigestAnswer.ReadExact := by
  intro bytes exit a
  unfold Fvapi.DigestAnswer.read
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i holds
          have same := Option.some.inj h
          subst same
          exact ⟨holds.2.2 ▸ (print_record _).symm ▸ rfl, holds.2.1 ▸ exit_status _,
            (wellFormed_iff _).1 holds.1⟩
        · cases h
  · rintro ⟨rfl, rfl, wf⟩
    have whole : (record a).extract 0 ((record a).size - 1) = Fvapi.Json.print (object a) :=
      body _ _
    rw [whole, FvapiProof.Json.print_decode _ (valid_object a wf), ← value_object]
    simp only [named_value, (wellFormed_iff a).2 wf, exit_status, print_record, and_self,
      ↓reduceIte]

end FvapiProof.DigestAnswer

#print axioms FvapiProof.DigestAnswer.read_exact
#print axioms FvapiProof.DigestAnswer.print_exact
#print axioms FvapiProof.DigestAnswer.detail_exact
