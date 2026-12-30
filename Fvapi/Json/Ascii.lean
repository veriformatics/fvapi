/-! Checks of a text over its UTF-8 bytes, in place (cost close C10): `String.toList` makes a cell
a character, `String.all` decodes one. -/
namespace Fvapi.Json

/-- Every byte of `s` from `i` on passes. -/
@[specialize] def bytesFrom (test : UInt8 → Bool) (s : String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then
    test (s.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff] using h)) &&
      bytesFrom test s (i + 1)
  else true
termination_by s.utf8ByteSize - i
decreasing_by omega

/-- Every character passes `test`, a test that no character past ASCII passes. -/
@[inline] def asciiAll (test : Char → Bool) (s : String) : Bool :=
  bytesFrom (fun b => b < 0x80 && test (Char.ofUInt8 b)) s 0

/-- No character is one of the two ASCII characters. -/
@[inline] def without (first second : UInt8) (s : String) : Bool :=
  bytesFrom (fun b => b != first && b != second) s 0

/-- `test` on the byte at `i`, an ASCII one; `false` past the end. -/
@[inline] def asciiAt (test : Char → Bool) (s : String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff] using h)
    b < 0x80 && test (Char.ofUInt8 b)
  else false

/-! ### The bytes of a text -/

theorem bytesFrom_eq (test : UInt8 → Bool) (s : String) (i : Nat) :
    bytesFrom test s i = (s.toByteArray.data.toList.drop i).all test := by
  fun_induction bytesFrom test s i with
  | case1 i h ih =>
    have inside : i < s.toByteArray.data.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons inside, List.all_cons, ih]
    rfl
  | case2 i h =>
    rw [List.drop_eq_nil_of_le (by simpa using h)]
    rfl

theorem bytes_text (s : String) :
    s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
  rw [← String.utf8Encode_toList]
  simp [List.utf8Encode]

/-- An ASCII character is its own byte; each byte of another one has its high bit. -/
theorem encode_cases (c : Char) :
    (c.val < 0x80 ∧ String.utf8EncodeChar c = [c.toUInt8]) ∨
      (0x80 ≤ c.val ∧ String.utf8EncodeChar c ≠ [] ∧
        ∀ b ∈ String.utf8EncodeChar c, 0x80 ≤ b) := by
  have high : ∀ x y : UInt8, 0x80 ≤ y → 0x80 ≤ x ||| y := fun x y h => by
    rw [UInt8.le_iff_toNat_le, UInt8.toNat_or]
    exact Nat.le_trans (UInt8.le_iff_toNat_le.mp h) Nat.right_le_or
  rw [String.utf8EncodeChar_eq_utf8EncodeCharFast]
  unfold String.utf8EncodeCharFast
  dsimp only
  by_cases ascii : c.val ≤ 0x7f
  · refine .inl ⟨?_, by rw [ite_eq_left ascii]; rfl⟩
    rw [UInt32.lt_iff_toNat_lt]
    rw [UInt32.le_iff_toNat_le] at ascii
    exact Nat.lt_succ_of_le ascii
  · refine .inr ⟨?_, ?_, ?_⟩
    · rw [UInt32.le_iff_toNat_le]
      rw [UInt32.le_iff_toNat_le] at ascii
      exact Nat.lt_of_not_le ascii
    · rw [ite_eq_right ascii]
      split
      · simp
      · split <;> simp
    · rw [ite_eq_right ascii]
      intro b member
      split at member
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> exact high _ _ (by decide)
      · split at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        · rcases member with rfl | rfl | rfl <;> exact high _ _ (by decide)
        · rcases member with rfl | rfl | rfl | rfl <;> exact high _ _ (by decide)

theorem ascii_byte {c : Char} (low : c.val < 0x80) :
    c.toUInt8 < 0x80 ∧ Char.ofUInt8 c.toUInt8 = c := by
  rw [UInt32.lt_iff_toNat_lt] at low
  have small : c.val.toNat < 128 := low
  have same : c.toUInt8.toNat = c.val.toNat := by
    change c.val.toUInt8.toNat = c.val.toNat
    rw [UInt32.toNat_toUInt8]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by rw [UInt8.lt_iff_toNat_lt, same]; exact small, Char.ext (UInt32.toNat.inj ?_)⟩
  change c.toUInt8.toUInt32.toNat = c.val.toNat
  rw [UInt8.toNat_toUInt32, same]

/-- What a byte test says of one character. -/
theorem encode_test (test : Char → Bool) (narrow : ∀ c, 0x80 ≤ c.val → test c = false)
    (c : Char) :
    ((String.utf8EncodeChar c).all fun b => b < 0x80 && test (Char.ofUInt8 b)) = test c ∧
      ((String.utf8EncodeChar c).head?.map fun b => b < 0x80 && test (Char.ofUInt8 b)) =
        some (test c) ∧
      ((String.utf8EncodeChar c).getLast?.map fun b => b < 0x80 && test (Char.ofUInt8 b)) =
        some (test c) := by
  rcases encode_cases c with ⟨low, bytes⟩ | ⟨wide, some, bytes⟩
  · obtain ⟨small, same⟩ := ascii_byte low
    rw [bytes]
    simp [small, same]
  · have refused : ∀ b ∈ String.utf8EncodeChar c,
        (decide (b < 0x80) && test (Char.ofUInt8 b)) = false := fun b member => by
      have outside : ¬ b < 0x80 := UInt8.not_lt.mpr (bytes b member)
      simp [outside]
    rw [narrow c wide]
    refine ⟨?_, ?_, ?_⟩
    · cases text : String.utf8EncodeChar c with
      | nil => exact absurd text some
      | cons b rest => rw [List.all_cons, refused b (by simp [text]), Bool.false_and]
    · cases found : (String.utf8EncodeChar c).head? with
      | none => exact absurd (List.head?_eq_none_iff.mp found) some
      | some b => rw [Option.map_some, refused b (List.mem_of_mem_head? found)]
    · cases found : (String.utf8EncodeChar c).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp found) some
      | some b => rw [Option.map_some, refused b (List.mem_of_getLast? found)]

theorem asciiAll_eq (test : Char → Bool) (narrow : ∀ c, 0x80 ≤ c.val → test c = false)
    (s : String) : asciiAll test s = s.toList.all test := by
  unfold asciiAll
  rw [bytesFrom_eq, List.drop_zero, bytes_text, List.all_flatMap]
  exact congrArg _ (funext fun c => (encode_test test narrow c).1)

theorem asciiAt_eq (test : Char → Bool) (s : String) (i : Nat) :
    asciiAt test s i = ((s.toByteArray.data.toList[i]?.map fun b =>
      b < 0x80 && test (Char.ofUInt8 b)).getD false) := by
  unfold asciiAt
  split
  · rename_i h
    have inside : i < s.toByteArray.data.toList.length := by simpa using h
    rw [List.getElem?_eq_getElem inside]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by simpa using h)]
    rfl

theorem asciiAt_head (test : Char → Bool) (narrow : ∀ c, 0x80 ≤ c.val → test c = false)
    (s : String) : asciiAt test s 0 = (s.toList.head?.map test).getD false := by
  rw [asciiAt_eq, bytes_text, ← List.head?_eq_getElem?]
  cases s.toList with
  | nil => rfl
  | cons c rest =>
    have law := (encode_test test narrow c).2.1
    cases found : (String.utf8EncodeChar c).head? with
    | none => rw [found] at law; cases law
    | some b =>
      rw [List.flatMap_cons, List.head?_append, found]
      rw [found] at law
      simpa using law

theorem asciiAt_last (test : Char → Bool) (narrow : ∀ c, 0x80 ≤ c.val → test c = false)
    (s : String) :
    asciiAt test s (s.utf8ByteSize - 1) = (s.toList.getLast?.map test).getD false := by
  have size : s.utf8ByteSize = s.toByteArray.data.toList.length := by simp
  rw [asciiAt_eq, size, bytes_text, ← List.getLast?_eq_getElem?]
  rcases List.eq_nil_or_concat s.toList with empty | ⟨front, c, whole⟩
  · rw [empty]
    rfl
  · have law := (encode_test test narrow c).2.2
    rw [whole]
    cases found : (String.utf8EncodeChar c).getLast? with
    | none => rw [found] at law; cases law
    | some b =>
      rw [found] at law
      simpa [List.flatMap_append, List.getLast?_append, found] using law

theorem without_eq (first second : Char) (one : first.val < 0x80) (two : second.val < 0x80)
    (s : String) : without first.toUInt8 second.toUInt8 s = true ↔
      first ∉ s.toList ∧ second ∉ s.toList := by
  unfold without
  rw [bytesFrom_eq, List.drop_zero, bytes_text, List.all_flatMap, List.all_eq_true]
  have each : ∀ c, ((String.utf8EncodeChar c).all fun b =>
      b != first.toUInt8 && b != second.toUInt8) = true ↔ c ≠ first ∧ c ≠ second := by
    intro c
    obtain ⟨lowOne, sameOne⟩ := ascii_byte one
    obtain ⟨lowTwo, sameTwo⟩ := ascii_byte two
    rcases encode_cases c with ⟨low, bytes⟩ | ⟨wide, _, bytes⟩
    · obtain ⟨_, same⟩ := ascii_byte low
      rw [bytes]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine and_congr (not_congr ⟨fun h => ?_, fun h => by rw [h]⟩)
        (not_congr ⟨fun h => ?_, fun h => by rw [h]⟩)
      · rw [← same, h, sameOne]
      · rw [← same, h, sameTwo]
    · have distinct : ∀ d : Char, d.val < 0x80 → c ≠ d := fun d small same =>
        absurd small (UInt32.not_lt.mpr (same ▸ wide))
      refine ⟨fun _ => ⟨distinct _ one, distinct _ two⟩, fun _ => List.all_eq_true.mpr ?_⟩
      intro b member
      have outside := bytes b member
      have apart : ∀ y : UInt8, y < 0x80 → b ≠ y := fun y small same =>
        absurd small (UInt8.not_lt.mpr (same ▸ outside))
      rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
      exact ⟨apart _ lowOne, apart _ lowTwo⟩
  constructor
  · intro all
    exact ⟨fun member => ((each _).mp (all _ member)).1 rfl,
      fun member => ((each _).mp (all _ member)).2 rfl⟩
  · rintro ⟨noFirst, noSecond⟩ c member
    exact (each c).mpr ⟨fun same => noFirst (same ▸ member), fun same => noSecond (same ▸ member)⟩

end Fvapi.Json
