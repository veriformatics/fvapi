import FvapiSpec.Check
import FvapiProof.Json.Corollaries
import FvapiProof.Json.Decode
import FvapiProof.Json.Print

/-! Claims Cuts + Prints of `FvapiSpec/Check.lean`: the input in chunks, the program's line. -/

namespace FvapiProof.Check

open Fvapi.Check FvapiKit

/-! ## Chunks -/

theorem list_number (bytes : List UInt8) :
    Chunk.list bytes.length (Fvapi.Check.number bytes) = bytes.map UInt8.toNat := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    have small : b.toNat < 256 := UInt8.toNat_lt b
    rw [List.length_cons, Fvapi.Check.number, Chunk.list, List.map_cons,
      show (b.toNat + 256 * Fvapi.Check.number rest) % 256 = b.toNat by omega,
      show (b.toNat + 256 * Fvapi.Check.number rest) / 256 = Fvapi.Check.number rest by omega, ih]

theorem chunks_bytes (bytes : List UInt8) :
    bytesOf (chunks bytes) = bytes.map UInt8.toNat := by
  induction bytes using chunks.induct with
  | case1 => rw [chunks]; rfl
  | case2 b rest ih =>
    rw [chunks, bytesOf, ih]
    show Chunk.list (b :: rest.take (chunkSize - 1)).length _ ++ _ = _
    rw [list_number, ← List.map_append, List.cons_append, List.take_append_drop]

theorem cuts : FvapiSpec.Check.Cuts := by
  intro bytes
  rw [input, chunks_bytes, List.map_map]
  have same_ : (Nat.toUInt8 ∘ UInt8.toNat) = id := by
    funext b; exact UInt8.ofNat_toNat
  rw [same_, List.map_id]

/-! ## Values -/

theorem codes_is (text : String) : codes text = FvapiSpec.Check.codes text := rfl

mutual
theorem kit_is (v : Fvapi.Json.Value) : kit v = FvapiSpec.Check.kit v := by
  cases v with
  | arr xs => rw [kit, FvapiSpec.Check.kit, kitList_is xs]
  | obj ms => rw [kit, FvapiSpec.Check.kit, kitMembers_is ms]
  | _ => rfl
theorem kitList_is (xs : List Fvapi.Json.Value) : kitList xs = FvapiSpec.Check.kitList xs := by
  cases xs with
  | nil => rfl
  | cons v vs => rw [kitList, FvapiSpec.Check.kitList, kit_is v, kitList_is vs]
theorem kitMembers_is (ms : List (String × Fvapi.Json.Value)) :
    kitMembers ms = FvapiSpec.Check.kitMembers ms := by
  cases ms with
  | nil => rfl
  | cons m ms => rw [kitMembers, FvapiSpec.Check.kitMembers, kit_is m.2, kitMembers_is ms]; rfl
end

theorem textOf_iff {numbers : List Nat} {text : String} :
    textOf numbers = some text ↔ numbers = codes text := by
  rw [textOf]
  constructor
  · intro h
    split at h
    · rename_i all
      cases h
      rw [codes, String.toList_ofList, List.map_map]
      conv => lhs; rw [← List.map_id numbers]
      refine List.map_congr_left fun n inside => ?_
      have valid : n.isValidChar := of_decide_eq_true (List.all_eq_true.mp all n inside)
      show n = (Char.ofNat n).toNat
      rw [Char.ofNat, dite_eq_left valid]
      exact (UInt32.toNat_ofNatLT ..).symm
    · cases h
  · rintro rfl
    have all : (codes text).all (fun n => decide n.isValidChar) = true := by
      rw [List.all_eq_true]
      intro n inside
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp inside
      exact decide_eq_true c.valid
    rw [ite_eq_left all, codes, List.map_map]
    have same_ : (Char.ofNat ∘ Char.toNat) = id := by funext c; exact Char.ofNat_toNat c
    rw [same_, List.map_id, String.ofList_toList]

mutual
theorem plain_kit (v : Fvapi.Json.Value) : plain (kit v) = some v := by
  cases v with
  | str s => rw [kit, plain, textOf_iff.mpr rfl]; rfl
  | arr xs => rw [kit, plain, plainList_kit xs]; rfl
  | obj ms => rw [kit, plain, plainMembers_kit ms]; rfl
  | _ => rfl
theorem plainList_kit (xs : List Fvapi.Json.Value) : plainList (kitList xs) = some xs := by
  cases xs with
  | nil => rfl
  | cons v vs => rw [kitList, plainList, plain_kit v, plainList_kit vs]
theorem plainMembers_kit (ms : List (String × Fvapi.Json.Value)) :
    plainMembers (kitMembers ms) = some ms := by
  cases ms with
  | nil => rfl
  | cons m ms =>
    obtain ⟨k, v⟩ := m
    rw [kitMembers, plainMembers, textOf_iff.mpr rfl, plain_kit v, plainMembers_kit ms]
end

mutual
theorem kit_plain {v : FvapiKit.Value} {w : Fvapi.Json.Value} (h : plain v = some w) :
    v = kit w := by
  cases v with
  | str s =>
    rw [plain, Option.map_eq_some_iff] at h
    obtain ⟨text, is, rfl⟩ := h
    rw [kit, textOf_iff.mp is]
  | arr xs =>
    rw [plain, Option.map_eq_some_iff] at h
    obtain ⟨list, is, rfl⟩ := h
    rw [kit, kitList_plain is]
  | obj ms =>
    rw [plain, Option.map_eq_some_iff] at h
    obtain ⟨list, is, rfl⟩ := h
    rw [kit, kitMembers_plain is]
  | _ => cases h; rfl
theorem kitList_plain {xs : List FvapiKit.Value} {ws : List Fvapi.Json.Value}
    (h : plainList xs = some ws) : xs = kitList ws := by
  cases xs with
  | nil => cases h; rfl
  | cons v vs =>
    rw [plainList] at h
    split at h
    · rename_i one rest
      cases h
      rw [kitList, ← kit_plain one, ← kitList_plain rest]
    · cases h
theorem kitMembers_plain {ms : List (List Nat × FvapiKit.Value)}
    {ws : List (String × Fvapi.Json.Value)} (h : plainMembers ms = some ws) :
    ms = kitMembers ws := by
  cases ms with
  | nil => cases h; rfl
  | cons m ms =>
    obtain ⟨k, v⟩ := m
    rw [plainMembers] at h
    split at h
    · rename_i key one rest
      cases h
      rw [kitMembers, ← textOf_iff.mp key, ← kit_plain one, ← kitMembers_plain rest]
    · cases h
end

/-! ## The line -/

theorem push_words (text : ByteArray) (b : UInt8) :
    (text.push b).data.toList = text.data.toList ++ [b] := by
  rw [ByteArray.data_push, Array.toList_push]

theorem push_cut (text : ByteArray) (b : UInt8) :
    (text.push b).extract 0 ((text.push b).size - 1) = text := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, ByteArray.data_push, ByteArray.size_push, Nat.add_sub_cancel]
  show (text.data.push b).extract 0 text.data.size = text.data
  simp

/-- The value that a line is the text of. -/
def framed (verdict : Verdict) (output : Fvapi.Json.Value) : Fvapi.Json.Value :=
  .obj [("output", output), ("verdict", .str (word verdict))]

theorem reads_iff (text : ByteArray) (value : Fvapi.Json.Value) :
    reads text value = true ↔ Fvapi.Json.decode text = .ok value := by
  rw [reads]
  split
  · rename_i again is; rw [is, decide_eq_true_eq, Except.ok.injEq]
  · rename_i is; rw [is]; simp

theorem line_iff (verdict : Verdict) (output : Fvapi.Json.Value) (line : ByteArray) :
    FvapiSpec.Check.Line verdict output line ↔
      line = (Fvapi.Json.print (framed verdict output)).push 0x0A ∧
        Fvapi.Json.decode (Fvapi.Json.print (framed verdict output)) =
          .ok (framed verdict output) := by
  have same_ : FvapiSpec.Check.said output verdict = framed verdict output := by
    cases verdict <;> rfl
  rw [FvapiSpec.Check.Line, same_, ← FvapiProof.Json.print_exact, ← push_words]
  constructor
  · rintro ⟨valid, text⟩
    exact ⟨ByteArray.ext (Array.toList_inj.mp text), FvapiProof.Json.print_decode _ valid⟩
  · rintro ⟨rfl, reads⟩
    exact ⟨FvapiProof.Json.decode_valid _ _ reads, rfl⟩

theorem written_iff (verdict : Verdict) (value : FvapiKit.Value) (line : ByteArray) :
    written (verdict, value) = some line ↔
      ∃ output, value = kit output ∧ FvapiSpec.Check.Line verdict output line := by
  simp only [line_iff]
  rw [written]
  constructor
  · intro h
    cases is : plain value with
    | none => rw [is] at h; cases h
    | some output =>
      rw [is] at h
      change (if reads (Fvapi.Json.print (framed verdict output)) (framed verdict output) then
        some _
        else none) = _ at h
      split at h
      · rename_i back
        cases h
        exact ⟨output, kit_plain is, rfl, (reads_iff _ _).mp back⟩
      · cases h
  · rintro ⟨output, rfl, rfl, back⟩
    rw [plain_kit]
    show (if reads (Fvapi.Json.print (framed verdict output)) (framed verdict output) then some _
      else none) = _
    rw [ite_eq_left ((reads_iff _ _).mpr back)]; rfl

theorem meant_iff (verdict : Verdict) (output whole : Fvapi.Json.Value) :
    meant whole = some (verdict, output) ↔ whole = framed verdict output := by
  constructor
  · intro h
    unfold meant at h
    split at h
    · split at h
      · rename_i yes; subst yes; cases h; rfl
      · split at h
        · rename_i no; subst no; cases h; rfl
        · cases h
    · cases h
  · rintro rfl
    cases verdict <;> rfl

theorem taken_iff (verdict : Verdict) (output : Fvapi.Json.Value) (line : ByteArray) :
    taken line = some (verdict, output) ↔ FvapiSpec.Check.Line verdict output line := by
  simp only [line_iff]
  constructor
  · intro h
    unfold taken at h
    dsimp only at h
    split at h
    · cases h
    · rename_i whole reads
      split at h
      · rename_i same_
        cases (meant_iff _ _ _).mp h
        refine ⟨same_, ?_⟩
        rw [same_, push_cut] at reads
        exact reads
      · cases h
  · rintro ⟨rfl, reads⟩
    unfold taken
    dsimp only
    rw [push_cut, reads]
    show (if _ = _ then meant _ else none) = _
    rw [ite_eq_left rfl]
    exact (meant_iff _ _ _).mpr rfl

theorem prints : FvapiSpec.Check.Prints := by
  intro verdict value line
  have same_ : kit = FvapiSpec.Check.kit := funext kit_is
  rw [← same_]
  exact ⟨written_iff verdict value line, fun output => taken_iff verdict output line⟩

#print axioms cuts
#print axioms prints

end FvapiProof.Check
