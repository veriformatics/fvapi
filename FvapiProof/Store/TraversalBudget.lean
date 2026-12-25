import Fvapi.Store.Traversal
import FvapiProof.Store.Formats.Bounds
import FvapiProof.Store.Formats.Cache

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats

/-- Finite proof witness only; executable traversal never constructs this list. -/
def asciiWords : Nat → List (List Char)
  | 0 => [[]]
  | depth + 1 => [] :: (List.range 128).flatMap fun code =>
      (asciiWords depth).map (Char.ofNat code :: ·)

theorem ascii_words_length (depth : Nat) : (asciiWords depth).length ≤ 256 ^ depth := by
  induction depth with
  | zero => simp [asciiWords]
  | succ depth ih =>
    have length : (asciiWords (depth + 1)).length = 1 + 128 * (asciiWords depth).length := by
      simp only [asciiWords, List.length_cons, List.length_flatMap, List.length_map,
        List.map_const', List.length_range, List.sum_replicate_nat, Nat.add_comm]
    have positive : 0 < 256 ^ depth := Nat.pow_pos (by decide)
    have scaled := Nat.mul_le_mul_left 128 ih
    rw [length, Nat.pow_succ]
    omega

theorem ascii_words_mem (depth : Nat) (chars : List Char) (length : chars.length ≤ depth)
    (ascii : ∀ char ∈ chars, char.toNat < 128) : chars ∈ asciiWords depth := by
  induction depth generalizing chars with
  | zero =>
    have empty : chars = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty, asciiWords]
  | succ depth ih =>
    cases chars with
    | nil => simp [asciiWords]
    | cons char rest =>
      have first := ascii char (by simp)
      have tail := ih rest (by simpa using Nat.le_of_succ_le_succ length)
        (fun value found => ascii value (by simp [found]))
      simp only [asciiWords, List.mem_cons, List.mem_flatMap, List.mem_map]
      right
      refine ⟨char.toNat, List.mem_range.mpr first, rest, tail, ?_⟩
      simp

def keyUniverse : List ObjectKey :=
  [Space.blob, .record].flatMap fun space =>
    (asciiWords 64).map fun chars => ⟨space, ⟨String.ofList chars⟩⟩

def KeyValid (key : ObjectKey) : Prop := Hex 64 key.digest.hex

theorem valid_key_mem (key : ObjectKey) (valid : KeyValid key) : key ∈ keyUniverse := by
  have length : key.digest.hex.toList.length ≤ 64 := by
    have bound := FvapiProof.Store.Formats.string_chars_le_bytes key.digest.hex
    exact valid.1 ▸ bound
  have words := ascii_words_mem 64 key.digest.hex.toList length (by
    intro char member
    exact FvapiProof.Store.Formats.hex_ascii char (List.all_eq_true.mp valid.2 char member))
  unfold keyUniverse
  apply List.mem_flatMap.mpr
  refine ⟨key.space, ?_, List.mem_map.mpr ⟨key.digest.hex.toList, words, ?_⟩⟩
  · cases key.space <;> simp
  · cases key with
    | mk space digest => cases digest; simp

theorem space_words_length (depth : Nat) :
    ([Space.blob, .record].flatMap fun space =>
      (asciiWords depth).map fun chars => (⟨space, ⟨String.ofList chars⟩⟩ : ObjectKey)).length =
        2 * (asciiWords depth).length := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_map,
    List.length_nil, Nat.add_zero]
  omega

set_option exponentiation.threshold 1024 in
theorem key_choices_length : keyUniverse.length ≤ 2 ^ 513 := by
  rw [keyUniverse, space_words_length]
  calc
    2 * (asciiWords 64).length ≤ 2 * 256 ^ 64 := Nat.mul_le_mul_left 2 (ascii_words_length 64)
    _ = 2 ^ 513 := by
      have power : 256 ^ 64 = 2 ^ 512 := by
        calc
          256 ^ 64 = (2 ^ 8) ^ 64 := rfl
          _ = 2 ^ (8 * 64) := (Nat.pow_mul 2 8 64).symm
          _ = 2 ^ 512 := rfl
      rw [power]

theorem nodup_subset_length {α : Type} [BEq α] [LawfulBEq α]
    (values choices : List α) (unique : values.Nodup)
    (subset : ∀ value ∈ values, value ∈ choices) : values.length ≤ choices.length := by
  induction values generalizing choices with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp unique
    have present := subset first (by simp)
    have tail := ih (choices.erase first) unique (by
      intro value found
      apply (List.mem_erase_of_ne (a := value) (b := first) (by
        intro same
        subst value
        exact absent found)).mpr
      exact subset value (by simp [found]))
    have erased := List.length_erase_of_mem present
    have positive : 0 < choices.length := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

theorem fresh_key_bound (keys : List ObjectKey) (unique : keys.Nodup)
    (valid : ∀ key ∈ keys, KeyValid key) : keys.length ≤ 2 ^ 513 := by
  exact Nat.le_trans (nodup_subset_length keys keyUniverse unique
    (fun key found => valid_key_mem key (valid key found))) key_choices_length

theorem fresh_key_budget (keys : List ObjectKey) (unique : keys.Nodup)
    (valid : ∀ key ∈ keys, KeyValid key) :
    keys.length < Fvapi.Store.addressKeyBudget := by
  have bound := fresh_key_bound keys unique valid
  simp only [Fvapi.Store.addressKeyBudget]
  omega

#print axioms fresh_key_bound
#print axioms fresh_key_budget

end FvapiProof.Store.Traversal
