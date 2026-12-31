import FvapiProof.Kit.Run

/-! The kit's reader inside a text: characters as UTF-8, escapes, the end of it. -/

namespace FvapiProof.Kit

open FvapiKit FvapiSpec.Json FvapiSpec.Check

/-! ## A character as it stands -/

theorem begun_one {b : Nat} (low : 32 ≤ b) (top : b ≤ 127) (s : List Nat) :
    begun b s = some (.text (b :: s)) := by
  rw [begun, within_yes low top]; rfl

theorem begun_two {b : Nat} (low : 194 ≤ b) (top : b ≤ 223) (s : List Nat) :
    begun b s = some (.tail 1 128 191 (Nat.sub b 192) s) := by
  rw [begun, within_no (.inr (by omega)), within_yes low top]; rfl

theorem begun_three {b : Nat} (low : 225 ≤ b) (top : b ≤ 239) (other : b ≠ 237) (s : List Nat) :
    begun b s = some (.tail 2 128 191 (Nat.sub b 224) s) := by
  rw [begun, within_no (.inr (by omega)), within_no (.inr (by omega)), beq_no (by omega),
    beq_no other, within_yes low top]; rfl

theorem begun_four {b : Nat} (low : 241 ≤ b) (top : b ≤ 243) (s : List Nat) :
    begun b s = some (.tail 3 128 191 (Nat.sub b 240) s) := by
  rw [begun, within_no (.inr (by omega)), within_no (.inr (by omega)), beq_no (by omega),
    beq_no (by omega), within_no (.inr (by omega)), beq_no (by omega), within_yes low top]; rfl

theorem step_text {b : Nat} {s : List Nat} {mode : Mode} (quote : b ≠ 34) (back : b ≠ 92)
    (one : begun b s = some mode) (stack : List Frame) :
    step b (.text s) stack = some (mode, stack) := by
  show cond (b.beq 34) _ (cond (b.beq 92) _ _) = _
  rw [beq_no quote, beq_no back, one]; rfl

theorem step_last {b low top n : Nat} {s : List Nat} (least : low ≤ b) (most : b ≤ top)
    (stack : List Frame) :
    step b (.tail 1 low top n s) stack = some (.text ((n * 64 + (b - 128)) :: s), stack) := by
  show cond (within low b top) _ _ = _
  rw [within_yes least most]; rfl

theorem step_tail {b low top n left : Nat} {s : List Nat} (least : low ≤ b) (most : b ≤ top)
    (stack : List Frame) :
    step b (.tail (left + 2) low top n s) stack =
      some (.tail (left + 1) 128 191 (n * 64 + (b - 128)) s, stack) := by
  show cond (within low b top) _ _ = _
  rw [within_yes least most]; rfl

theorem small_byte {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt' h

/-- `String.utf8EncodeChar` by the character's number. -/
def encoded (v : Nat) : Bytes :=
  if v ≤ 0x7f then [.ofNat v]
  else if v ≤ 0x7ff then [.ofNat (v / 64 % 0x20 + 0xc0), .ofNat (v % 0x40 + 0x80)]
  else if v ≤ 0xffff then
    [.ofNat (v / 4096 % 0x10 + 0xe0), .ofNat (v / 64 % 0x40 + 0x80), .ofNat (v % 0x40 + 0x80)]
  else
    [.ofNat (v / 262144 % 0x08 + 0xf0), .ofNat (v / 4096 % 0x40 + 0x80),
      .ofNat (v / 64 % 0x40 + 0x80), .ofNat (v % 0x40 + 0x80)]

theorem encoded_is (c : Char) : String.utf8EncodeChar c = encoded c.toNat := rfl

theorem raw_feed {c : Char} (low : 0x20 ≤ c.val) (quote : c ≠ '"') (back : c ≠ '\\')
    (s : List Nat) (cs : Bytes) (stack : List Frame) :
    feed (String.utf8EncodeChar c ++ cs) (.text s) stack =
      feed cs (.text (c.toNat :: s)) stack := by
  have least : 32 ≤ c.toNat := UInt32.le_iff_toNat_le.mp low
  have quote : c.toNat ≠ 34 := fun same => quote (Char.toNat_inj.mp same)
  have back : c.toNat ≠ 92 := fun same => back (Char.toNat_inj.mp same)
  have valid : c.toNat < 0xD800 ∨ 0xDFFF < c.toNat ∧ c.toNat < 0x110000 := c.valid
  rw [encoded_is, encoded]
  generalize c.toNat = v at *
  split
  · rename_i one
    refine feed_step ?_ cs
    rw [small_byte (by omega)]
    exact step_text quote back (begun_one least one s) stack
  · split
    · rename_i not_one two
      show feed (_ :: _ :: cs) _ _ = _
      rw [feed_step (mode' := .tail 1 128 191 (v / 64 % 0x20) s) (stack' := stack),
        feed_step (mode' := .text (v :: s)) (stack' := stack)]
      · rw [small_byte (by omega), step_last (by omega) (by omega)]
        have : v / 64 % 0x20 * 64 + (v % 0x40 + 0x80 - 128) = v := by omega
        rw [this]
      · rw [small_byte (by omega)]
        refine step_text (by omega) (by omega) ?_ stack
        rw [begun_two (by omega) (by omega)]
        exact congrArg (fun n => some (Mode.tail 1 128 191 n s)) (Nat.add_sub_cancel ..)
    · split
      · rename_i not_one not_two three
        show feed (_ :: _ :: _ :: cs) _ _ = _
        have code : (v / 4096 % 0x10 * 64 + (v / 64 % 0x40 + 0x80 - 128)) * 64 +
            (v % 0x40 + 0x80 - 128) = v := by omega
        have last : ∀ rest, feed (UInt8.ofNat (v % 0x40 + 0x80) :: rest)
            (.tail 1 128 191 (v / 4096 % 0x10 * 64 + (v / 64 % 0x40 + 0x80 - 128)) s) stack =
              feed rest (.text (v :: s)) stack := fun rest => feed_step (by
          rw [small_byte (by omega), step_last (by omega) (by omega), code]) rest
        by_cases first : v / 4096 % 0x10 = 0
        · rw [first, feed_step (mode' := .tail 2 160 191 0 s) (stack' := stack),
            feed_step (mode' := .tail 1 128 191 (v / 4096 % 0x10 * 64 +
              (v / 64 % 0x40 + 0x80 - 128)) s) (stack' := stack), last]
          · rw [small_byte (by omega), step_tail (by omega) (by omega), first]
          · rfl
        · by_cases high : v / 4096 % 0x10 = 13
          · rw [high, feed_step (mode' := .tail 2 128 159 13 s) (stack' := stack),
              feed_step (mode' := .tail 1 128 191 (v / 4096 % 0x10 * 64 +
                (v / 64 % 0x40 + 0x80 - 128)) s) (stack' := stack), last]
            · rw [small_byte (by omega), step_tail (by omega) (by omega), high]
            · rfl
          · rw [feed_step (mode' := .tail 2 128 191 (v / 4096 % 0x10) s) (stack' := stack),
              feed_step (mode' := .tail 1 128 191 (v / 4096 % 0x10 * 64 +
                (v / 64 % 0x40 + 0x80 - 128)) s) (stack' := stack), last]
            · rw [small_byte (by omega), step_tail (by omega) (by omega)]
            · rw [small_byte (by omega)]
              refine step_text (by omega) (by omega) ?_ stack
              rw [begun_three (by omega) (by omega) (by omega)]
              exact congrArg (fun n => some (Mode.tail 2 128 191 n s)) (Nat.add_sub_cancel ..)
      · rename_i not_one not_two not_three
        show feed (_ :: _ :: _ :: _ :: cs) _ _ = _
        have code : ((v / 262144 % 0x08 * 64 + (v / 4096 % 0x40 + 0x80 - 128)) * 64 +
            (v / 64 % 0x40 + 0x80 - 128)) * 64 + (v % 0x40 + 0x80 - 128) = v := by omega
        have last : ∀ rest, feed (UInt8.ofNat (v / 64 % 0x40 + 0x80) ::
            UInt8.ofNat (v % 0x40 + 0x80) :: rest)
            (.tail 2 128 191 (v / 262144 % 0x08 * 64 + (v / 4096 % 0x40 + 0x80 - 128)) s) stack =
              feed rest (.text (v :: s)) stack := fun rest => by
          rw [feed_step (mode' := .tail 1 128 191 ((v / 262144 % 0x08 * 64 +
              (v / 4096 % 0x40 + 0x80 - 128)) * 64 + (v / 64 % 0x40 + 0x80 - 128)) s)
              (stack' := stack), feed_step (mode' := .text (v :: s)) (stack' := stack)]
          · rw [small_byte (by omega), step_last (by omega) (by omega), code]
          · rw [small_byte (by omega), step_tail (by omega) (by omega)]
        by_cases first : v / 262144 % 0x08 = 0
        · rw [first, feed_step (mode' := .tail 3 144 191 0 s) (stack' := stack),
            feed_step (mode' := .tail 2 128 191 (v / 262144 % 0x08 * 64 +
              (v / 4096 % 0x40 + 0x80 - 128)) s) (stack' := stack), last]
          · rw [small_byte (by omega), step_tail (by omega) (by omega), first]
          · rfl
        · by_cases high : v / 262144 % 0x08 = 4
          · rw [high, feed_step (mode' := .tail 3 128 143 4 s) (stack' := stack),
              feed_step (mode' := .tail 2 128 191 (v / 262144 % 0x08 * 64 +
                (v / 4096 % 0x40 + 0x80 - 128)) s) (stack' := stack), last]
            · rw [small_byte (by omega), step_tail (by omega) (by omega), high]
            · rfl
          · rw [feed_step (mode' := .tail 3 128 191 (v / 262144 % 0x08) s) (stack' := stack),
              feed_step (mode' := .tail 2 128 191 (v / 262144 % 0x08 * 64 +
                (v / 4096 % 0x40 + 0x80 - 128)) s) (stack' := stack), last]
            · rw [small_byte (by omega), step_tail (by omega) (by omega)]
            · rw [small_byte (by omega)]
              refine step_text (by omega) (by omega) ?_ stack
              rw [begun_four (by omega) (by omega)]
              exact congrArg (fun n => some (Mode.tail 3 128 191 n s)) (Nat.add_sub_cancel ..)

/-! ## Escapes -/

theorem hex_step {b : UInt8} {d : Nat} (digit : hexVal b = some d) (left n high : Nat)
    (s : List Nat)
    (stack : List Frame) :
    step b.toNat (.hex (left + 2) n high s) stack =
      some (.hex (left + 1) (n * 16 + d) high s, stack) := by
  show (match FvapiKit.hexDigit b.toNat with
    | none => none
    | some d => _) = _
  rw [hex_is, digit]; rfl

theorem hex_last {b : UInt8} {d : Nat} (digit : hexVal b = some d) (n high : Nat) (s : List Nat)
    (stack : List Frame) :
    step b.toNat (.hex 1 n high s) stack = (coded (n * 16 + d) high s).map (·, stack) := by
  show (match FvapiKit.hexDigit b.toNat with
    | none => none
    | some d => _) = _
  rw [hex_is, digit]; rfl

theorem hex_feed {cs rest : Bytes} {n : Nat} (h : Hex4 cs n rest) {high : Nat} {s : List Nat}
    {mode : Mode} (one : coded n high s = some mode) (stack : List Frame) :
    feed cs (.hex 4 0 high s) stack = feed rest mode stack := by
  cases h with
  | @mk _ _ _ _ _ va _ _ _ a b c d =>
    rw [feed_step (hex_step a 2 0 high s stack), feed_step (hex_step b 1 _ high s stack),
      feed_step (hex_step c 0 _ high s stack), show 0 * 16 + va = va by omega]
    exact feed_step (by rw [hex_last d, one]; rfl) _

theorem hexVal_small {b : UInt8} {d : Nat} (h : hexVal b = some d) : d < 16 :=
  every_byte (P := fun b => ∀ d ∈ hexVal b, d < 16) (by decide +kernel) b d h

theorem hex4_small {cs rest : Bytes} {n : Nat} (h : Hex4 cs n rest) : n < 65536 := by
  cases h with
  | mk a b c d =>
    have := hexVal_small a; have := hexVal_small b
    have := hexVal_small c; have := hexVal_small d
    omega

theorem char_number {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  rw [Char.ofNat, dite_eq_left h]
  exact UInt32.toNat_ofNatLT ..

theorem escape_feed {cs rest : Bytes} {c : Char} (h : Escape cs c rest) (s : List Nat)
    (stack : List Frame) :
    feed cs (.escape s) stack = feed rest (.text (c.toNat :: s)) stack := by
  cases h with
  | @unit cs rest n hex plain =>
    have small := hex4_small hex
    show feed cs (.hex 4 0 0 s) stack = _
    refine hex_feed hex ?_ stack
    show cond (within 55296 n 56319) _ (cond (within 56320 n 57343) _ _) = _
    rw [within_no (by omega), within_no (by omega), char_number (by unfold Nat.isValidChar; omega)]
    rfl
  | @pair cs cs' rest hi lo first second low top low' top' =>
    show feed cs (.hex 4 0 0 s) stack = _
    rw [hex_feed (mode := .pair hi s) first]
    · show feed cs' (.hex 4 0 hi s) stack = _
      refine hex_feed second ?_ stack
      show cond (Nat.beq hi 0) _ (cond (within 56320 lo 57343) _ _) = _
      rw [beq_no (by omega), within_yes low' top', char_number (by unfold Nat.isValidChar; omega)]
      exact congrArg (fun n => some (Mode.text (n :: s))) (Nat.add_assoc ..).symm
    · show cond (within 55296 hi 56319) _ _ = _
      rw [within_yes low top]; rfl
  | _ => rfl

/-! ## A text to its end -/

theorem body_feed {cs rest : Bytes} {chs : List Char} (h : StrBody cs chs rest) (s : List Nat)
    (stack : List Frame) :
    feed cs (.text s) stack = match whole (s.reverse ++ chs.map Char.toNat) stack with
      | none => none
      | some (mode, stack) => feed rest mode stack := by
  induction h generalizing s with
  | close =>
    rw [List.map_nil, List.append_nil]; rfl
  | raw low quote back _ ih =>
    rw [raw_feed low quote back, ih, List.reverse_cons, List.append_assoc]; rfl
  | esc escape _ ih =>
    show feed _ (.escape s) stack = _
    rw [escape_feed escape, ih, List.reverse_cons, List.append_assoc]; rfl

end FvapiProof.Kit
