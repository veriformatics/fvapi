import FvapiProof.Kit.Sound

/-! What the kit's reader reads is a text of the grammar: its characters, one step back, the whole
claim. -/

namespace FvapiProof.Kit

open FvapiKit FvapiSpec.Json FvapiSpec.Check

/-! ## Characters from their bytes -/

theorem byte_of {n : Nat} {b : UInt8} (h : n = b.toNat) : UInt8.ofNat n = b := by
  subst h; exact UInt8.ofNat_toNat

theorem char_two {b c : UInt8} (low : 194 ≤ b.toNat) (top : b.toNat ≤ 223) (low' : 128 ≤ c.toNat)
    (top' : c.toNat ≤ 191) : ∃ x : Char, String.utf8EncodeChar x = [b, c] ∧ 128 ≤ x.toNat := by
  have number := char_number (n := (b.toNat - 192) * 64 + (c.toNat - 128))
    (by unfold Nat.isValidChar; omega)
  refine ⟨_, ?_, by rw [number]; omega⟩
  rw [encoded_is, number, encoded, ite_eq_right (by omega), ite_eq_left (by omega),
    byte_of (b := b) (by omega), byte_of (b := c) (by omega)]

theorem char_three {b c d : UInt8} (low : 224 ≤ b.toNat) (top : b.toNat ≤ 239)
    (low' : 128 ≤ c.toNat) (top' : c.toNat ≤ 191) (long : b.toNat = 224 → 160 ≤ c.toNat)
    (half : b.toNat = 237 → c.toNat ≤ 159) (low'' : 128 ≤ d.toNat) (top'' : d.toNat ≤ 191) :
    ∃ x : Char, String.utf8EncodeChar x = [b, c, d] ∧ 128 ≤ x.toNat := by
  have number := char_number
    (n := ((b.toNat - 224) * 64 + (c.toNat - 128)) * 64 + (d.toNat - 128))
    (by unfold Nat.isValidChar; omega)
  refine ⟨_, ?_, by rw [number]; omega⟩
  rw [encoded_is, number, encoded, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), byte_of (b := b) (by omega), byte_of (b := c) (by omega),
    byte_of (b := d) (by omega)]

theorem char_four {b c d e : UInt8} (low : 240 ≤ b.toNat) (top : b.toNat ≤ 244)
    (low' : 128 ≤ c.toNat) (top' : c.toNat ≤ 191) (long : b.toNat = 240 → 144 ≤ c.toNat)
    (most : b.toNat = 244 → c.toNat ≤ 143) (low'' : 128 ≤ d.toNat) (top'' : d.toNat ≤ 191)
    (low₃ : 128 ≤ e.toNat) (top₃ : e.toNat ≤ 191) :
    ∃ x : Char, String.utf8EncodeChar x = [b, c, d, e] ∧ 128 ≤ x.toNat := by
  have number := char_number (n := (((b.toNat - 240) * 64 + (c.toNat - 128)) * 64 +
      (d.toNat - 128)) * 64 + (e.toNat - 128)) (by unfold Nat.isValidChar; omega)
  refine ⟨_, ?_, by rw [number]; omega⟩
  rw [encoded_is, number, encoded, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), byte_of (b := b) (by omega), byte_of (b := c) (by omega),
    byte_of (b := d) (by omega), byte_of (b := e) (by omega)]

theorem raw_in {x : Char} (low : 32 ≤ x.toNat) (quote : x.toNat ≠ 34) (back : x.toNat ≠ 92)
    {stack : List Frame} {cs : Bytes} (h : InText stack cs) :
    InText stack (String.utf8EncodeChar x ++ cs) := by
  obtain ⟨chs, r, body, behind⟩ := h
  exact ⟨x :: chs, r, .raw (UInt32.le_iff_toNat_le.mpr low) (fun same => quote (same ▸ rfl))
    (fun same => back (same ▸ rfl)) body, behind⟩

theorem begun_means {b : UInt8} {s : List Nat} {mode : Mode} {stack : List Frame} {cs : Bytes}
    (quote : b.toNat ≠ 34) (back : b.toNat ≠ 92) (one : begun b.toNat s = some mode)
    (h : Means mode stack cs) : InText stack (b :: cs) := by
  rw [begun] at one
  cases plain : within 32 b.toNat 127 with
  | true =>
    rw [plain] at one; cases one
    have range := within_iff.mp plain
    have number := char_number (n := b.toNat) (by unfold Nat.isValidChar; omega)
    have text : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
      rw [encoded_is, number, encoded, ite_eq_left (by omega), byte_of rfl]
    have := raw_in (x := Char.ofNat b.toNat) (by omega) (by omega) (by omega) h
    rwa [text] at this
  | false =>
  rw [plain] at one
  cases two : within 194 b.toNat 223 with
  | true =>
    rw [two] at one; cases one
    have range := within_iff.mp two
    obtain ⟨r, ⟨c, t, rfl, low, top, rfl⟩, inside⟩ := h (by decide)
    obtain ⟨x, text, big⟩ := char_two range.1 range.2 low top
    have := raw_in (x := x) (by omega) (by omega) (by omega) inside
    rwa [text] at this
  | false =>
  rw [two] at one
  have three (low top n : Nat) (h : Means (.tail 2 low top n s) stack cs) (first : 224 ≤ b.toNat)
      (last : b.toNat ≤ 239) (low_ : 128 ≤ low) (top_ : top ≤ 191)
      (long : b.toNat = 224 → 160 ≤ low)
      (half : b.toNat = 237 → top ≤ 159) : InText stack (b :: cs) := by
    obtain ⟨r, ⟨c, t, rfl, low', top', d, t', rfl, low'', top'', rfl⟩, inside⟩ := h (by decide)
    obtain ⟨x, text, big⟩ := char_three (b := b) (c := c) (d := d) first last (by omega) (by omega)
      (by omega) (by omega) low'' top''
    have := raw_in (x := x) (by omega) (by omega) (by omega) inside
    rwa [text] at this
  have four (low top n : Nat) (h : Means (.tail 3 low top n s) stack cs) (first : 240 ≤ b.toNat)
      (last : b.toNat ≤ 244) (low_ : 128 ≤ low) (top_ : top ≤ 191)
      (long : b.toNat = 240 → 144 ≤ low)
      (most : b.toNat = 244 → top ≤ 143) : InText stack (b :: cs) := by
    obtain ⟨r, ⟨c, t, rfl, low', top', d, t', rfl, low'', top'', e, u, rfl, low₃, top₃, rfl⟩,
      inside⟩ := h (by decide)
    obtain ⟨x, text, big⟩ := char_four (b := b) (c := c) (d := d) (e := e) first last (by omega)
      (by omega) (by omega) (by omega) low'' top'' low₃ top₃
    have := raw_in (x := x) (by omega) (by omega) (by omega) inside
    rwa [text] at this
  cases e0 : b.toNat.beq 224 with
  | true =>
    rw [e0] at one; cases one
    have := Nat.eq_of_beq_eq_true e0
    exact three _ _ _ h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | false =>
  rw [e0] at one
  cases ed : b.toNat.beq 237 with
  | true =>
    rw [ed] at one; cases one
    have := Nat.eq_of_beq_eq_true ed
    exact three _ _ _ h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | false =>
  rw [ed] at one
  have not_e0 : b.toNat ≠ 224 := fun same => by rw [same] at e0; cases e0
  have not_ed : b.toNat ≠ 237 := fun same => by rw [same] at ed; cases ed
  cases e : within 225 b.toNat 239 with
  | true =>
    rw [e] at one; cases one
    have range := within_iff.mp e
    exact three _ _ _ h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | false =>
  rw [e] at one
  cases f0 : b.toNat.beq 240 with
  | true =>
    rw [f0] at one; cases one
    have := Nat.eq_of_beq_eq_true f0
    exact four _ _ _ h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | false =>
  rw [f0] at one
  cases f : within 241 b.toNat 243 with
  | true =>
    rw [f] at one; cases one
    have range := within_iff.mp f
    exact four _ _ _ h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | false =>
  rw [f] at one
  cases f4 : b.toNat.beq 244 with
  | true =>
    rw [f4] at one; cases one
    have := Nat.eq_of_beq_eq_true f4
    exact four _ _ _ h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | false => rw [f4] at one; cases one

/-! ## Escapes -/

theorem hexes_four {cs r : Bytes} {n : Nat} (h : Hexes 4 0 cs n r) : Hex4 cs n r := by
  obtain ⟨a, _, va, rfl, ha, b, _, vb, rfl, hb, c, _, vc, rfl, hc, d, _, vd, rfl, hd, rfl, rfl⟩ := h
  rw [show 0 * 16 + va = va by omega]
  exact .mk ha hb hc hd

theorem coded_means {n high : Nat} {s : List Nat} {mode : Mode} {stack : List Frame} {cs : Bytes}
    (one : coded n high s = some mode) (h : Means mode stack cs) : Coded high n stack cs := by
  rw [coded] at one
  by_cases none_ : high = 0
  · subst none_
    change cond (within 55296 n 56319) _ (cond (within 56320 n 57343) _ _) = _ at one
    rw [Coded, ite_eq_left rfl]
    cases first : within 55296 n 56319 with
    | true =>
      rw [first] at one; cases one
      have range := within_iff.mp first
      exact .inr ⟨range.1, range.2, h (by omega)⟩
    | false =>
      rw [first] at one
      cases second : within 56320 n 57343 with
      | true => rw [second] at one; cases one
      | false =>
        rw [second] at one; cases one
        have not_first : ¬ (55296 ≤ n ∧ n ≤ 56319) := fun range => by
          rw [within_iff.mpr range] at first; cases first
        have not_second : ¬ (56320 ≤ n ∧ n ≤ 57343) := fun range => by
          rw [within_iff.mpr range] at second; cases second
        exact .inl ⟨by omega, h⟩
  · rw [beq_no none_] at one
    change cond (within 56320 n 57343) _ _ = _ at one
    rw [Coded, ite_eq_right none_]
    cases second : within 56320 n 57343 with
    | true =>
      rw [second] at one; cases one
      have range := within_iff.mp second
      exact ⟨range.1, range.2, h⟩
    | false => rw [second] at one; cases one

theorem escaped_means {b : UInt8} {s : List Nat} {mode : Mode} {stack : List Frame} {cs : Bytes}
    (one : escaped b.toNat s = some mode) (h : Means mode stack cs) :
    ∃ c r, Escape (b :: cs) c r ∧ InText stack r := by
  rw [escaped] at one
  cases quote : b.toNat.beq 34 with
  | true =>
    rw [quote] at one; cases one
    cases byte_eq (c := 0x22) quote; exact ⟨_, _, .quote, h⟩
  | false =>
  rw [quote] at one
  cases back : b.toNat.beq 92 with
  | true =>
    rw [back] at one; cases one
    cases byte_eq (c := 0x5C) back; exact ⟨_, _, .backslash, h⟩
  | false =>
  rw [back] at one
  cases slash : b.toNat.beq 47 with
  | true =>
    rw [slash] at one; cases one
    cases byte_eq (c := 0x2F) slash; exact ⟨_, _, .slash, h⟩
  | false =>
  rw [slash] at one
  cases newline : b.toNat.beq 110 with
  | true =>
    rw [newline] at one; cases one
    cases byte_eq (c := 0x6E) newline; exact ⟨_, _, .newline, h⟩
  | false =>
  rw [newline] at one
  cases tab : b.toNat.beq 116 with
  | true =>
    rw [tab] at one; cases one
    cases byte_eq (c := 0x74) tab; exact ⟨_, _, .tab, h⟩
  | false =>
  rw [tab] at one
  cases ret : b.toNat.beq 114 with
  | true =>
    rw [ret] at one; cases one
    cases byte_eq (c := 0x72) ret; exact ⟨_, _, .ret, h⟩
  | false =>
  rw [ret] at one
  cases bs : b.toNat.beq 98 with
  | true =>
    rw [bs] at one; cases one
    cases byte_eq (c := 0x62) bs; exact ⟨_, _, .backspace, h⟩
  | false =>
  rw [bs] at one
  cases feed_ : b.toNat.beq 102 with
  | true =>
    rw [feed_] at one; cases one
    cases byte_eq (c := 0x66) feed_; exact ⟨_, _, .formfeed, h⟩
  | false =>
  rw [feed_] at one
  cases unit : b.toNat.beq 117 with
  | true =>
    rw [unit] at one; cases one
    cases byte_eq (c := 0x75) unit
    obtain ⟨n, r, hexes, code⟩ := h (by decide)
    rw [Coded, ite_eq_left rfl] at code
    rcases code with ⟨plain, inside⟩ | ⟨low, top, t, rfl, second, r', hexes', low', top', inside⟩
    · exact ⟨_, r, .unit (hexes_four hexes) plain, inside⟩
    · exact ⟨_, r', .pair (hexes_four hexes) (hexes_four hexes') low top low' top', inside⟩
  | false => rw [unit] at one; cases one

/-! ## One step back -/

theorem whole_means {s : List Nat} {mode : Mode} {stack stack' : List Frame} {cs : Bytes}
    (one : whole s stack = some (mode, stack')) (h : Means mode stack' cs) : Spoken stack cs := by
  match stack, one with
  | [], one => cases one; exact h
  | .arr _ :: _, one => cases one; exact h
  | .mem _ _ :: _, one => cases one; exact h
  | .obj done :: rest, one =>
    rw [whole] at one
    cases again : done.any fun member => same member.1 s with
    | true => rw [again] at one; cases one
    | false => rw [again] at one; cases one; exact h _ _ _ rfl

theorem step_means {b : UInt8} {mode mode' : Mode} {stack stack' : List Frame} {cs : Bytes}
    (one : step b.toNat mode stack = some (mode', stack')) (h : Means mode' stack' cs) :
    Means mode stack (b :: cs) := by
  cases mode with
  | value =>
    intro free
    change cond (blank b.toNat) _ (begins b.toNat stack) = _ at one
    cases white : blank b.toNat with
    | true =>
      rw [white] at one; cases one
      obtain ⟨a, v, r, white', value, close⟩ := h free
      exact ⟨a, v, r, skip_more white white', value, close⟩
    | false =>
      rw [white] at one
      obtain ⟨v, r, value, close⟩ := begins_means one h free
      exact ⟨b :: cs, v, r, stands white cs, value, close⟩
  | first =>
    intro done rest same_; subst same_
    change cond (blank b.toNat) _ (cond (b.toNat.beq 93) _ (begins b.toNat _)) = _ at one
    cases white : blank b.toNat with
    | true =>
      rw [white] at one; cases one
      obtain ⟨r, close, h⟩ := h _ _ rfl
      exact ⟨r, close, h.imp (skip_more white) fun ⟨a, xs, white', elems⟩ =>
        ⟨a, xs, skip_more white white', elems⟩⟩
    | false =>
      rw [white] at one
      cases close : b.toNat.beq 93 with
      | true =>
        rw [close] at one; cases one
        cases byte_eq (c := 0x5D) close
        exact ⟨cs, h, .inl (stands rfl cs)⟩
      | false =>
        rw [close] at one
        obtain ⟨v, r, value, close⟩ := begins_means one h (free_arr _ _)
        obtain ⟨r', xs, open_, elems⟩ := elems_of value close
        exact ⟨r', open_, .inr ⟨b :: cs, xs, stands white cs, elems⟩⟩
  | after v => exact ends_means one h
  | key closes =>
    intro done rest same_; subst same_
    change cond (blank b.toNat) _ (cond (b.toNat.beq 34) _
      (cond (closes && b.toNat.beq 125) _ _)) = _ at one
    cases white : blank b.toNat with
    | true =>
      rw [white] at one; cases one
      obtain ⟨r, close, h⟩ := h _ _ rfl
      exact ⟨r, close, h.imp (fun ⟨yes, white'⟩ => ⟨yes, skip_more white white'⟩)
        fun ⟨a, ms, white', members⟩ => ⟨a, ms, skip_more white white', members⟩⟩
    | false =>
      rw [white] at one
      cases quote : b.toNat.beq 34 with
      | true =>
        rw [quote] at one; cases one
        cases byte_eq (c := 0x22) quote
        obtain ⟨chs, r, body, behind⟩ := h
        obtain ⟨r', ms, close, members⟩ := members_of (.mk body) behind
        exact ⟨r', close, .inr ⟨_, ms, stands rfl cs, members⟩⟩
      | false =>
        rw [quote] at one
        cases both : closes && b.toNat.beq 125 with
        | true =>
          rw [both] at one; cases one
          have both := Bool.and_eq_true_iff.mp both
          cases byte_eq (c := 0x7D) both.2
          exact ⟨cs, h, .inl ⟨both.1, stands rfl cs⟩⟩
        | false => rw [both] at one; cases one
  | colon =>
    intro key done rest same_; subst same_
    change cond (blank b.toNat) _ (cond (b.toNat.beq 58) _ _) = _ at one
    cases white : blank b.toNat with
    | true =>
      rw [white] at one; cases one
      obtain ⟨a, b', v, c, colon, white', value, close⟩ := h _ _ _ rfl
      exact ⟨a, b', v, c, skip_more white colon, white', value, close⟩
    | false =>
      rw [white] at one
      cases colon : b.toNat.beq 58 with
      | true =>
        rw [colon] at one; cases one
        cases byte_eq (c := 0x3A) colon
        obtain ⟨a, v, c, white', value, close⟩ := h (free_mem _ _ _)
        exact ⟨cs, a, v, c, stands rfl cs, white', value, close⟩
      | false => rw [colon] at one; cases one
  | text s =>
    change cond (b.toNat.beq 34) _ (cond (b.toNat.beq 92) _ _) = _ at one
    cases quote : b.toNat.beq 34 with
    | true =>
      rw [quote] at one
      cases byte_eq (c := 0x22) quote
      exact ⟨[], cs, .close, whole_means one h⟩
    | false =>
      rw [quote] at one
      cases back : b.toNat.beq 92 with
      | true =>
        rw [back] at one; cases one
        cases byte_eq (c := 0x5C) back
        obtain ⟨c, r, escape, chs, r', body, behind⟩ := h
        exact ⟨c :: chs, r', .esc escape body, behind⟩
      | false =>
        rw [back] at one
        cases next : begun b.toNat s with
        | none => rw [next] at one; cases one
        | some mode =>
          rw [next] at one; cases one
          exact begun_means (fun same_ => by rw [same_] at quote; cases quote)
            (fun same_ => by rw [same_] at back; cases back) next h
  | escape s =>
    change (escaped b.toNat s).map _ = _ at one
    cases next : escaped b.toNat s with
    | none => rw [next] at one; cases one
    | some mode => rw [next] at one; cases one; exact escaped_means next h
  | hex left n high s =>
    intro more
    change (match FvapiKit.hexDigit b.toNat with
      | none => none
      | some d => cond (Nat.beq left 1) _ _) = _ at one
    rw [hex_is] at one
    cases digit : hexVal b with
    | none => rw [digit] at one; cases one
    | some d =>
      rw [digit] at one
      change cond (Nat.beq left 1) _ _ = _ at one
      match left, more, one with
      | 1, _, one =>
        change (coded _ _ _).map _ = _ at one
        cases next : coded (Nat.add (Nat.mul n 16) d) high s with
        | none => rw [next] at one; cases one
        | some mode =>
          rw [next] at one; cases one
          exact ⟨_, cs, ⟨b, cs, d, rfl, digit, rfl, rfl⟩, coded_means next h⟩
      | left + 2, _, one =>
        cases one
        obtain ⟨m, r, hexes, code⟩ := h (Nat.succ_ne_zero left)
        exact ⟨m, r, ⟨b, cs, d, rfl, digit, hexes⟩, code⟩
  | pair high s =>
    intro some_
    change cond (b.toNat.beq 92) _ _ = _ at one
    cases back : b.toNat.beq 92 with
    | true =>
      rw [back] at one; cases one
      cases byte_eq (c := 0x5C) back
      obtain ⟨t, rfl, second⟩ := h some_
      exact ⟨t, rfl, second⟩
    | false => rw [back] at one; cases one
  | pairU high s =>
    intro some_
    change cond (b.toNat.beq 117) _ _ = _ at one
    cases unit : b.toNat.beq 117 with
    | true =>
      rw [unit] at one; cases one
      cases byte_eq (c := 0x75) unit
      obtain ⟨m, r, hexes, code⟩ := h (by decide)
      rw [Coded, ite_eq_right some_] at code
      exact ⟨cs, rfl, m, r, hexes, code⟩
    | false => rw [unit] at one; cases one
  | tail left low top n s =>
    intro more
    change cond (within low b.toNat top) (cond (Nat.beq left 1) _ _) _ = _ at one
    cases inside : within low b.toNat top with
    | false => rw [inside] at one; cases one
    | true =>
      rw [inside] at one
      have range := within_iff.mp inside
      match left, more, one with
      | 1, _, one => cases one; exact ⟨cs, ⟨b, cs, rfl, range.1, range.2, rfl⟩, h⟩
      | left + 2, _, one =>
        cases one
        obtain ⟨r, tail, inside⟩ := h (Nat.succ_ne_zero left)
        exact ⟨r, ⟨b, cs, rfl, range.1, range.2, tail⟩, inside⟩
  | minus =>
    intro free
    change cond (within 49 b.toNat 57) _ _ = _ at one
    cases digit : within 49 b.toNat 57 with
    | false => rw [digit] at one; cases one
    | true =>
      rw [digit] at one; cases one
      obtain ⟨low, top, is, sum, small⟩ := opening_of digit
      rw [sum] at h
      obtain ⟨n, r, most, digits, close⟩ := h (by rw [maxInt]; omega)
      exact ⟨_, r, .neg low top (digits_more is digits) most, close⟩
  | zero => exact ends_means one h
  | digits negative n =>
    intro small
    change cond (within 48 b.toNat 57)
      (cond (Nat.ble (Nat.add (Nat.mul n 10) (Nat.sub b.toNat 48)) 9007199254740991) _ _)
      (ends b.toNat (number negative n) stack) = _ at one
    rw [digit_is] at one
    cases digit : isDigit b with
    | true =>
      rw [digit] at one
      have sum : Nat.add (Nat.mul n 10) (Nat.sub b.toNat 48) = 10 * n + (b - 0x30).toNat := by
        rw [digit_value b digit]
        show n * 10 + _ = _
        rw [Nat.mul_comm]
      rw [sum] at one
      cases fits : Nat.ble (10 * n + (b - 0x30).toNat) 9007199254740991 with
      | false => rw [fits] at one; cases one
      | true =>
        rw [fits] at one; cases one
        obtain ⟨m, r, most, digits, close⟩ := h (Nat.le_of_ble_eq_true fits)
        exact ⟨m, r, most, .inr (digits_more digit digits), close⟩
    | false =>
      rw [digit] at one
      exact ⟨n, b :: cs, small, .inl ⟨rfl, rfl, fun c same_ => by cases same_; exact digit⟩,
        ends_means one h⟩
  | word word v =>
    match word, one with
    | [], one => cases one
    | c :: rest, one =>
      change cond (b.toNat.beq c) _ _ = _ at one
      cases same_ : b.toNat.beq c with
      | false => rw [same_] at one; cases one
      | true =>
        rw [same_] at one
        have same_ : Nat.toUInt8 c = b := byte_of (Nat.eq_of_beq_eq_true same_).symm
        match rest, one with
        | [], one => cases one; exact ⟨cs, by rw [← same_]; rfl, h⟩
        | d :: rest, one =>
          cases one
          obtain ⟨r, rfl, close⟩ := h
          exact ⟨r, by rw [← same_]; rfl, close⟩

theorem finish_means {mode : Mode} {stack : List Frame} {out : FvapiKit.Value}
    (one : finish mode stack = some out) : Means mode stack [] := by
  have over : Ws [] [] := .stop fun _ same_ => by cases same_
  cases stack with
  | cons => cases one
  | nil =>
    cases mode with
    | after v => exact over
    | digits negative n =>
      exact fun small => ⟨n, [], small, .inl ⟨rfl, rfl, fun _ same_ => by cases same_⟩, over⟩
    | zero => exact over
    | _ => cases one

theorem feed_means {cs : Bytes} {mode : Mode} {stack : List Frame} {out : FvapiKit.Value}
    (h : feed cs mode stack = some out) : Means mode stack cs := by
  induction cs generalizing mode stack with
  | nil => exact finish_means h
  | cons b cs ih =>
    rw [feed_cons] at h
    split at h
    · cases h
    · rename_i one; exact step_means one (ih h)

/-- H1. -/
theorem reads : Reads := by
  intro bytes value
  constructor
  · intro h
    obtain ⟨a, v, b, white, value_, white'⟩ :=
      feed_means (mode := .value) (stack := []) h (by rintro ⟨_, _, same_⟩; cases same_)
    have text : Text bytes v := ⟨a, b, white, value_, white'⟩
    rw [read_text text] at h
    split at h
    · rename_i good; cases h; exact ⟨v, rfl, text, good.1, good.2⟩
    · cases h
  · rintro ⟨v, rfl, text, deep, keys⟩
    rw [read_text text, ite_eq_left ⟨deep, keys⟩]

#print axioms reads

end FvapiProof.Kit
