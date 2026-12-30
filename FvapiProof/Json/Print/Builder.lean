import FvapiProof.Json.Decode.Utf8
import Init.Data.Nat.ToString

namespace FvapiProof.Json

open Fvapi.Json FvapiSpec.Json

@[simp] theorem bytes_push (out : ByteArray) (b : UInt8) :
    (out.push b).data.toList = out.data.toList ++ [b] := by
  simp

/-- What a string literal holds for one byte. -/
def byteText (b : UInt8) : Bytes :=
  if !escaped b then [b]
  else if b == 0x22 || b == 0x5C then [0x5C, b]
  else if b == 0x08 then [0x5C, 0x62]
  else if b == 0x0C then [0x5C, 0x66]
  else if b == 0x0A then [0x5C, 0x6E]
  else if b == 0x0D then [0x5C, 0x72]
  else if b == 0x09 then [0x5C, 0x74]
  else [0x5C, 0x75, 0x30, 0x30, hexByte (b.toNat / 16), hexByte (b.toNat % 16)]

theorem pushByte_exact (out : ByteArray) (b : UInt8) :
    (pushByte out b).data.toList = out.data.toList ++ byteText b := by
  unfold pushByte byteText
  repeat' split
  all_goals simp [List.append_assoc]

theorem foldl_pushByte (bs : Bytes) (out : ByteArray) :
    (bs.foldl pushByte out).data.toList = out.data.toList ++ bs.flatMap byteText := by
  induction bs generalizing out with
  | nil => simp
  | cons b bs ih => simp [ih, pushByte_exact, List.append_assoc]

theorem flatMap_plain {bs : Bytes} (plain : ∀ b ∈ bs, escaped b = false) :
    bs.flatMap byteText = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, ih fun x h => plain x (List.mem_cons_of_mem _ h)]
    simp [byteText, plain b (List.mem_cons_self ..)]

private theorem high_plain {b : UInt8} (high : 0x80 ≤ b) : escaped b = false := by
  have ne (x : UInt8) (low : ¬ 0x80 ≤ x) : (b == x) = false := by
    rw [beq_eq_false_iff_ne]
    rintro rfl
    exact low high
  have ge : ¬ b < 0x20 := by
    change ¬ b.toNat < 32
    change 128 ≤ b.toNat at high
    omega
  simp [escaped, ge, ne 0x22 (by decide), ne 0x5C (by decide), ne 0x7F (by decide)]

private theorem escape_ascii : ∀ n : Fin 128,
    escapeChar (Char.ofNat n.val) = byteText n.val.toUInt8 := by decide

theorem escapeChar_bytes (c : Char) :
    escapeChar c = (String.utf8EncodeChar c).flatMap byteText := by
  by_cases small : c.val ≤ 0x7F
  · have low : c.toNat < 128 := by
      change c.val.toNat ≤ 127 at small
      change c.val.toNat < 128
      omega
    have one : String.utf8EncodeChar c = [c.val.toUInt8] :=
      String.utf8EncodeChar_eq_singleton (by simp [Char.utf8Size, small])
    have same := escape_ascii ⟨c.toNat, low⟩
    rw [Char.ofNat_toNat] at same
    rw [same, one, List.flatMap_singleton]
    rfl
  · have ne (d : Char) (low : d.val ≤ 0x7F) : c ≠ d := by
      rintro rfl
      exact small low
    have nv (v : UInt32) (low : v ≤ 0x7F) : c.val ≠ v := by
      intro same
      rw [same] at small
      exact small low
    have ge : ¬ (c.val < 0x20 ∨ c.val = 0x7F) := by
      rintro (lt | same)
      · apply small
        change c.val.toNat ≤ 127
        change c.val.toNat < 32 at lt
        omega
      · exact nv 0x7F (by decide) same
    rw [flatMap_plain fun b member => ?_]
    · unfold escapeChar
      simp only [ne '"' (by decide), ne '\\' (by decide), ne '\n' (by decide),
        ne '\r' (by decide), ne '\t' (by decide), nv 0x08 (by decide), nv 0x0C (by decide), ge,
        ↓reduceIte]
    · rcases utf8EncodeChar_byte_cases member with ⟨low, _⟩ | ⟨_, high⟩
      · exact absurd low small
      · exact high_plain high

theorem pushChar_exact (out : ByteArray) (c : Char) :
    (pushChar out c).data.toList = out.data.toList ++ escapeChar c := by
  rw [pushChar, foldl_pushByte, escapeChar_bytes]

theorem foldl_pushChar (cs : List Char) (out : ByteArray) :
    (cs.foldl pushChar out).data.toList = out.data.toList ++ cs.flatMap escapeChar := by
  induction cs generalizing out with
  | nil => simp
  | cons c cs ih => simp [ih, pushChar_exact, List.append_assoc]

/-- A string's literal, byte by byte. -/
theorem strText_bytes (s : String) :
    strText s = 0x22 :: (bytesAt s.toByteArray 0).flatMap byteText ++ [0x22] := by
  have bytes : bytesAt s.toByteArray 0 = s.toList.flatMap String.utf8EncodeChar := by
    rw [← String.utf8Encode_toList]
    simp [bytesAt, List.utf8Encode]
  rw [bytes, strText, List.flatMap_assoc]
  simp only [funext escapeChar_bytes]

theorem pushBytes_exact (out : ByteArray) (s : String) (i : Nat) :
    (pushBytes out s i).data.toList =
      out.data.toList ++ (bytesAt s.toByteArray i).flatMap byteText := by
  fun_induction pushBytes out s i with
  | case1 out i h ih =>
    rw [ih, pushByte_exact, bytesAt_cons (b := s.toByteArray) (i := i) h, List.flatMap_cons,
      List.append_assoc]
    rfl
  | case2 out i h =>
    rw [bytesAt_nil (by exact Nat.le_of_not_lt h)]
    simp

theorem copySlice_exact (out s : ByteArray) (start count : Nat) :
    (s.copySlice start out out.size count false).data.toList =
      out.data.toList ++ (bytesAt s start).take count := by
  change (out.data.extract 0 out.data.size ++ s.data.extract start (start + count) ++
    out.data.extract (out.data.size + min count (s.data.size - start)) out.data.size).toList = _
  have rest : out.data.extract (out.data.size + min count (s.data.size - start)) out.data.size =
      #[] := Array.extract_eq_empty_of_le (by omega)
  rw [Array.extract_size, rest, Array.append_empty, Array.toList_append, Array.toList_extract,
    List.extract_eq_take_drop, Nat.add_sub_cancel_left]

private theorem bytesAt_split (s : ByteArray) {start i : Nat} (le : start ≤ i) :
    bytesAt s start = (bytesAt s start).take (i - start) ++ bytesAt s i := by
  conv => lhs; rw [← List.take_append_drop (i - start) (bytesAt s start)]
  rw [bytesAt, bytesAt, List.drop_drop, Nat.add_sub_cancel' le]

theorem pushRuns_exact (out s : ByteArray) (start i : Nat) (le : start ≤ i)
    (plain : ∀ b ∈ (bytesAt s start).take (i - start), escaped b = false) :
    (pushRuns out s start i).data.toList =
      out.data.toList ++ (bytesAt s start).flatMap byteText := by
  fun_induction pushRuns out s start i with
  | case1 out start i h stop ih =>
    rw [ih (Nat.le_refl _) (by simp), pushByte_exact, copySlice_exact]
    conv => rhs; rw [bytesAt_split s le]
    rw [List.flatMap_append, flatMap_plain plain, bytesAt_cons h, List.flatMap_cons]
    simp only [List.append_assoc]
  | case2 out start i h go ih =>
    refine ih (by omega) fun b member => ?_
    rw [Nat.sub_add_comm le, List.take_add_one, List.mem_append] at member
    rcases member with old | last
    · exact plain b old
    · rw [bytesAt, List.getElem?_drop, Nat.add_sub_cancel' le] at last
      simp only [Array.getElem?_toList, Option.mem_toList] at last
      have : b = s[i] := by
        have at' : s.data[i]? = some s[i] := Array.getElem?_eq_getElem h
        rw [at'] at last
        exact (Option.some.inj last).symm
      rw [this]
      simpa using go
  | case3 out start i h =>
    rw [copySlice_exact]
    conv => rhs; rw [bytesAt_split s le]
    rw [List.flatMap_append, flatMap_plain plain, bytesAt_nil (Nat.le_of_not_lt h)]
    simp only [List.flatMap_nil, List.append_nil]

theorem pushStr_exact (out : ByteArray) (s : String) :
    (pushStr out s).data.toList = out.data.toList ++ strText s := by
  rw [strText_bytes]
  unfold pushStr
  dsimp only
  split
  · simp [pushBytes_exact, List.append_assoc]
  · simp [pushRuns_exact, List.append_assoc]

private theorem digit_byte : ∀ d : Fin 10,
    (Nat.digitChar d.val).toNat.toUInt8 = (0x30 + d.val).toUInt8 := by decide

theorem pushNat_exact (out : ByteArray) (n : Nat) :
    (pushNat out n).data.toList =
      out.data.toList ++ (Nat.toDigits 10 n).map fun c => c.toNat.toUInt8 := by
  fun_induction pushNat out n with
  | case1 n small =>
    rw [Nat.toDigits_of_lt_base small, bytes_push]
    simp only [List.map_cons, List.map_nil, digit_byte ⟨n, small⟩]
  | case2 n large ih =>
    rw [bytes_push, ih, Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ n)]
    simp only [List.map_append, List.map_cons, List.map_nil,
      digit_byte ⟨n % 10, Nat.mod_lt _ (by decide)⟩, List.append_assoc]

theorem pushInt_exact (out : ByteArray) (n : Int) :
    (pushInt out n).data.toList = out.data.toList ++ intText n := by
  unfold pushInt intText
  rw [pushNat_exact]
  split <;> simp [List.append_assoc]

mutual
theorem printTo_exact (out : ByteArray) : (v : Value) →
    (printTo out v).data.toList = out.data.toList ++ canonical v
  | .null => by simp [printTo, canonical, List.append_assoc]
  | .bool true => by simp [printTo, canonical, List.append_assoc]
  | .bool false => by simp [printTo, canonical, List.append_assoc]
  | .int n => by simp [printTo, canonical, pushInt_exact]
  | .str s => by simp [printTo, canonical, pushStr_exact]
  | .arr xs => by
    rw [printTo, bytes_push, printList_exact (out.push 0x5B) xs]
    simp [canonical, List.append_assoc]
  | .obj ms => by
    rw [printTo, bytes_push, printMembers_exact (out.push 0x7B) ms]
    simp [canonical, List.append_assoc]
termination_by v => sizeOf v

theorem printList_exact (out : ByteArray) : (xs : List Value) →
    (printList out xs).data.toList = out.data.toList ++ canonicalList xs
  | [] => by simp [printList, canonicalList]
  | [v] => by simpa only [printList, canonicalList] using printTo_exact out v
  | v :: w :: vs => by
    rw [printList, printList_exact ((printTo out v).push 0x2C) (w :: vs),
      bytes_push, printTo_exact out v]
    all_goals simp [canonicalList, List.append_assoc]
termination_by xs => sizeOf xs

theorem printMembers_exact (out : ByteArray) : (ms : List (String × Value)) →
    (printMembers out ms).data.toList = out.data.toList ++ canonicalMembers ms
  | [] => by simp [printMembers, canonicalMembers]
  | [(k, v)] => by
    rw [printMembers, printTo_exact ((pushStr out k).push 0x3A) v]
    simp [canonicalMembers, pushStr_exact, List.append_assoc]
  | (k, v) :: p :: ms => by
    rw [printMembers,
      printMembers_exact ((printTo ((pushStr out k).push 0x3A) v).push 0x2C) (p :: ms),
      bytes_push, printTo_exact ((pushStr out k).push 0x3A) v]
    all_goals simp [canonicalMembers, pushStr_exact, List.append_assoc]
termination_by ms => sizeOf ms
end

end FvapiProof.Json
