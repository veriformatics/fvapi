import Fvapi.Serve.Core
import FvapiProof.Http.Head
import FvapiProof.Json.Corollaries
import FvapiSpec.Serve

/-! Who may ask (domain Serve, claims `Keys`, `Grants`). -/
namespace FvapiProof.Serve

open Fvapi.Http Fvapi.Json Fvapi.Serve FvapiSpec.Serve

/-! ## Characters -/

theorem hex_bounds {c : Char} (hex : hexDigit c) : 48 ≤ c.toNat ∧ c.toNat ≤ 102 := by
  simp only [hexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Char.le_def,
    UInt32.le_iff_toNat_le] at hex
  have zero : '0'.val.toNat = 48 := rfl
  have nine : '9'.val.toNat = 57 := rfl
  have a : 'a'.val.toNat = 97 := rfl
  have f : 'f'.val.toNat = 102 := rfl
  have : c.toNat = c.val.toNat := rfl
  omega

theorem hex_small {n : Nat} {text : String} (hex : Hex n text) :
    ∀ c ∈ text.toList, c.toNat < 256 := by
  intro c h
  have := hex_bounds (List.all_eq_true.mp hex.2 c h)
  omega

theorem hex_size {n : Nat} {text : String} (hex : Hex n text) : text.utf8ByteSize ≤ 4 * n := by
  have : ∀ l : List Char, (String.ofList l).utf8ByteSize ≤ 4 * l.length := by
    intro l
    induction l with
    | nil => decide
    | cons c l ih =>
      have := Char.utf8Size_le_four c
      rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
        List.length_cons]
      omega
  have := this text.toList
  rwa [String.ofList_toList, hex.1] at this

theorem chars_ascii {text : String} (small : ∀ c ∈ text.toList, c.toNat < 256) :
    charsOf (ascii text) = text.toList := by
  simp only [charsOf, ascii, List.map_map]
  conv => rhs; rw [← List.map_id text.toList]
  refine List.map_congr_left fun c h => ?_
  change Char.ofNat (c.toNat.toUInt8).toNat = c
  rw [UInt8.toNat_ofNat_of_lt' (small c h), Char.ofNat_toNat]

private theorem encode_small : ∀ value : Fin 128,
    String.utf8EncodeChar (Char.ofNat value.val) = [value.val.toUInt8] := by
  decide

/-- Hex digits are one byte each. -/
theorem hex_utf8 {n : Nat} {text : String} (hex : Hex n text) :
    text.toUTF8.data.toList = ascii text := by
  have each : ∀ c ∈ text.toList, String.utf8EncodeChar c = [c.toNat.toUInt8] := fun c h => by
    have bounds := hex_bounds (List.all_eq_true.mp hex.2 c h)
    have one := encode_small ⟨c.toNat, by omega⟩
    simpa only [Char.ofNat_toNat] using one
  have all : ∀ chars : List Char, (∀ c ∈ chars, String.utf8EncodeChar c = [c.toNat.toUInt8]) →
      chars.flatMap String.utf8EncodeChar = chars.map fun c => c.toNat.toUInt8 := by
    intro chars
    induction chars with
    | nil => exact fun _ => rfl
    | cons c rest ih =>
      intro each
      rw [List.flatMap_cons, List.map_cons, each c List.mem_cons_self,
        ih fun d h => each d (List.mem_cons_of_mem _ h)]
      rfl
  change text.toByteArray.data.toList = _
  rw [← String.utf8Encode_toList, List.utf8Encode, List.toList_data_toByteArray, all _ each]
  rfl

/-! ## The key -/

theorem key_chars {key : Key} (fine : key.Fine) : charsOf key.text =
    "fvapi_".toList ++ (key.id.toList ++ ("_".toList ++ key.secret.toList)) := by
  rw [Key.text, chars_ascii]
  · simp only [String.toList_append, List.append_assoc]
  · intro c h
    simp only [String.toList_append, List.mem_append] at h
    have fixed : (∀ c ∈ "fvapi_".toList, c.toNat < 256) ∧ ∀ c ∈ "_".toList, c.toNat < 256 := by
      decide
    rcases h with ((h | h) | h) | h
    · exact fixed.1 c h
    · exact hex_small fine.1 c h
    · exact fixed.2 c h
    · exact hex_small fine.2 c h

theorem keyRead_iff {text : Bytes} {key : Key} :
    Key.read text = some key ↔ key.Fine ∧ text = key.text := by
  constructor
  · intro is
    simp only [Key.read] at is
    split at is
    · rename_i fine
      simp only [Option.some.injEq] at is
      subst is
      exact ⟨fine.1, fine.2.symm⟩
    · simp at is
  · rintro ⟨fine, rfl⟩
    have id : ((charsOf key.text).drop 6).take 12 = key.id.toList := by
      rw [key_chars fine, List.drop_left' (show "fvapi_".toList.length = 6 from rfl),
        List.take_left' fine.1.1]
    have secret : (charsOf key.text).drop 19 = key.secret.toList := by
      rw [key_chars fine, ← List.append_assoc, ← List.append_assoc, List.drop_left' (by
        simp only [List.length_append, fine.1.1]
        rfl)]
    simp only [Key.read, id, secret, String.ofList_toList]
    rw [ite_eq_left ⟨fine, trivial⟩]

/-! ## The file -/

theorem founder_valid {founder : Founder} (fine : founder.Fine) : valid founder.value = true := by
  obtain ⟨caller, store, id, digest, created⟩ := fine
  have caller := hex_size caller
  have store := hex_size store
  have id := hex_size id
  have digest := hex_size digest
  have number : (founder.created : Int).natAbs ≤ maxInt := by
    have : maxInt = 9007199254740991 := rfl
    omega
  have most : maxStringBytes = 65536 := rfl
  have form : "fvapi.keys.v1".utf8ByteSize ≤ maxStringBytes := by decide
  have names : "caller_id".utf8ByteSize ≤ maxStringBytes ∧
      "created_ms".utf8ByteSize ≤ maxStringBytes ∧ "format".utf8ByteSize ≤ maxStringBytes ∧
      "id".utf8ByteSize ≤ maxStringBytes ∧ "key_sha256".utf8ByteSize ≤ maxStringBytes ∧
      "store_id".utf8ByteSize ≤ maxStringBytes := by decide
  have order : "caller_id" < "created_ms" ∧ "created_ms" < "format" ∧ "format" < "id" ∧
      "id" < "key_sha256" ∧ "key_sha256" < "store_id" := by decide
  have deep : maxDepth = 31 + 1 := rfl
  simp only [valid, Founder.value, deep, validIn, validMembers, Bool.and_eq_true,
    decide_eq_true_eq, Bool.true_and, names, order, form, number, and_true, true_and]
  omega

theorem founderRead_iff {text : ByteArray} {founder : Founder} :
    Founder.read text = some founder ↔ founder.Fine ∧ text = founder.text := by
  constructor
  · intro is
    unfold Founder.read at is
    split at is
    · simp at is
    · simp only at is
      split at is
      · rename_i fine
        simp only [Option.some.injEq] at is
        subst is
        exact ⟨fine.1, fine.2.symm⟩
      · simp at is
  · rintro ⟨fine, rfl⟩
    have read : decode founder.text = .ok founder.value := Json.decode_print (founder_valid fine)
    have back : (⟨(textOf? founder.value "caller_id").getD "",
        (textOf? founder.value "store_id").getD "", (textOf? founder.value "id").getD "",
        (textOf? founder.value "key_sha256").getD "",
        (((founder.value.get? "created_ms").bind Value.asInt?).getD 0).toNat⟩ : Founder) =
          founder := by
      simp [textOf?, Value.get?, Founder.value, Value.asStr?, Value.asInt?]
    unfold Founder.read
    rw [read]
    simp only [back]
    rw [ite_eq_left ⟨fine, trivial⟩]

/-! ## The grant -/

theorem key_first (key : Key) : ∃ rest, key.text = 102 :: rest := by
  refine ⟨key.text.drop 1, ?_⟩
  simp [Key.text, ascii]

theorem shown_iff {head : Head} {key : Key} : shown head = some key ↔ Shows head key := by
  constructor
  · intro is
    unfold shown at is
    split at is
    · rename_i value values
      simp only at is
      split at is
      · rename_i form
        obtain ⟨fine, rest⟩ := keyRead_iff.mp is
        refine ⟨fine, value.take 6, (value.drop 6).takeWhile (· = 32), ?_, form.1, ?_, ?_⟩
        · rw [values, ← rest, List.append_assoc, List.takeWhile_append_dropWhile,
            List.take_append_drop]
        · have first := form.2
          cases tail : value.drop 6 with
          | nil => simp [tail] at first
          | cons b tail' =>
            simp only [tail, List.head?_cons, Option.some.injEq] at first
            simp [first]
        · have := Http.all_takeWhile (fun b : UInt8 => decide (b = 32)) (value.drop 6)
          rw [List.all_eq_true] at this
          exact fun b h => of_decide_eq_true (this b h)
      · simp at is
    · simp at is
  · rintro ⟨fine, scheme, spaces, values, bearer, some, all⟩
    have six : scheme.length = 6 := by
      have := congrArg List.length bearer
      simpa [lower, ascii] using this
    obtain ⟨rest, first⟩ := key_first key
    have stops := (Http.run_stops (p := fun b : UInt8 => decide (b = 32)) (a := spaces)
      (List.all_eq_true.mpr fun b h => decide_eq_true (all b h)) (b := 102) (by decide) rest).2
    have head : (spaces ++ key.text).head? = Option.some 32 := by
      cases spaces with
      | nil => exact absurd rfl some
      | cons b _ => simp [all b List.mem_cons_self]
    unfold shown
    rw [values, List.append_assoc]
    simp only [List.take_left' six, List.drop_left' six]
    rw [ite_eq_left ⟨bearer, head⟩, first, stops, ← first]
    exact keyRead_iff.mpr ⟨fine, rfl⟩

theorem grant_iff {hash : Fvapi.Store.Hash} {house : String × String} {file : Option ByteArray}
    {head : Head} {founder : Founder} :
    grant hash house file head = some founder ↔ Granted hash house file head founder := by
  constructor
  · intro is
    unfold grant at is
    split at is
    · rename_i key founder' shows' read
      split at is
      · rename_i same
        simp only [Option.some.injEq] at is
        subst is
        obtain ⟨text, there, read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨fine, rfl⟩ := founderRead_iff.mp read
        exact ⟨there, fine, same.1, key, shown_iff.mp shows', same.2.1.symm, same.2.2⟩
      · simp at is
    · simp at is
  · rintro ⟨there, fine, running, key, shows', id, digest⟩
    unfold grant
    rw [shown_iff.mpr shows', there]
    simp only [Option.bind_some, founderRead_iff.mpr ⟨fine, rfl⟩]
    rw [ite_eq_left ⟨running, id.symm, digest⟩]

end FvapiProof.Serve
