import FvapiSpec.Check

/-! The kit's reader on a text of the grammar: what it makes of each part (`FvapiSpec.Check.Reads`,
from right to left). -/

namespace FvapiProof.Kit

open FvapiKit FvapiSpec.Json FvapiSpec.Check

abbrev Tree := Fvapi.Json.Value

/-- The reader on bytes. -/
def feed (cs : Bytes) (mode : Mode) (stack : List Frame) : Option FvapiKit.Value :=
  readFrom (cs.map UInt8.toNat) mode stack

theorem feed_cons (b : UInt8) (cs : Bytes) (mode : Mode) (stack : List Frame) :
    feed (b :: cs) mode stack = match step b.toNat mode stack with
      | none => none
      | some (mode, stack) => feed cs mode stack := rfl

theorem feed_step {b : UInt8} {mode mode' : Mode} {stack stack' : List Frame}
    (one : step b.toNat mode stack = some (mode', stack')) (cs : Bytes) :
    feed (b :: cs) mode stack = feed cs mode' stack' := by
  rw [feed_cons, one]

theorem feed_stop {b : UInt8} {mode : Mode} {stack : List Frame}
    (one : step b.toNat mode stack = none) (cs : Bytes) : feed (b :: cs) mode stack = none := by
  rw [feed_cons, one]

/-! ## Bytes -/

theorem every_byte {P : UInt8 → Prop} (all : ∀ n : Fin 256, P (UInt8.ofFin n)) (b : UInt8) : P b :=
  UInt8.ofFin_toFin b ▸ all b.toFin

theorem blank_is (b : UInt8) : blank b.toNat = isWs b :=
  every_byte (P := fun b => blank b.toNat = isWs b) (by decide +kernel) b

theorem digit_is (b : UInt8) : within 48 b.toNat 57 = isDigit b :=
  every_byte (P := fun b => within 48 b.toNat 57 = isDigit b) (by decide +kernel) b

theorem digit_value (b : UInt8) (digit : isDigit b = true) :
    Nat.sub b.toNat 48 = (b - 0x30).toNat :=
  every_byte (P := fun b => isDigit b = true → Nat.sub b.toNat 48 = (b - 0x30).toNat)
    (by decide +kernel) b digit

theorem hex_is (b : UInt8) : FvapiKit.hexDigit b.toNat = hexVal b :=
  every_byte (P := fun b => FvapiKit.hexDigit b.toNat = hexVal b) (by decide +kernel) b

theorem within_yes {low b top : Nat} (h : low ≤ b) (h' : b ≤ top) : within low b top = true := by
  rw [within, Nat.ble_eq_true_of_le h, Nat.ble_eq_true_of_le h']; rfl

theorem within_no {low b top : Nat} (h : b < low ∨ top < b) : within low b top = false := by
  rw [within, Bool.and_eq_false_iff]
  rcases h with h | h
  · exact .inl (Bool.eq_false_iff.mpr fun yes => by have := Nat.le_of_ble_eq_true yes; omega)
  · exact .inr (Bool.eq_false_iff.mpr fun yes => by have := Nat.le_of_ble_eq_true yes; omega)

theorem within_iff {low b top : Nat} : within low b top = true ↔ low ≤ b ∧ b ≤ top := by
  rw [within, Bool.and_eq_true]
  exact ⟨fun h => ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩,
    fun h => ⟨Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2⟩⟩

theorem beq_no {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun yes => h (Nat.eq_of_beq_eq_true yes)

theorem beq_yes (a : Nat) : Nat.beq a a = true := Nat.beq_refl a

/-! ## White space -/

theorem ws_feed {cs rest : Bytes} (h : Ws cs rest) {mode : Mode} {stack : List Frame}
    (skip : ∀ b, blank b = true → step b mode stack = some (mode, stack)) :
    feed cs mode stack = feed rest mode stack := by
  induction h with
  | stop => rfl
  | skip white _ ih => rw [feed_step (skip _ (by rw [blank_is]; exact white))]; exact ih

theorem skip_value (stack : List Frame) (b : Nat) (h : blank b = true) :
    step b .value stack = some (.value, stack) := by
  show cond (blank b) _ _ = _; rw [h]; rfl

theorem skip_first (stack : List Frame) (b : Nat) (h : blank b = true) :
    step b .first stack = some (.first, stack) := by
  show cond (blank b) _ _ = _; rw [h]; rfl

theorem skip_after (v : FvapiKit.Value) (stack : List Frame) (b : Nat) (h : blank b = true) :
    step b (.after v) stack = some (.after v, stack) := by
  show cond (blank b) _ _ = _; rw [h]; rfl

theorem skip_key (closes : Bool) (stack : List Frame) (b : Nat) (h : blank b = true) :
    step b (.key closes) stack = some (.key closes, stack) := by
  show cond (blank b) _ _ = _; rw [h]; rfl

theorem skip_colon (stack : List Frame) (b : Nat) (h : blank b = true) :
    step b .colon stack = some (.colon, stack) := by
  show cond (blank b) _ _ = _; rw [h]; rfl

/-! ## Numbers -/

theorem digits_step {d : UInt8} (digit : isDigit d = true) (negative : Bool) {acc : Nat}
    (small : 10 * acc + (d - 0x30).toNat ≤ maxInt) (stack : List Frame) (cs : Bytes) :
    feed (d :: cs) (.digits negative acc) stack =
      feed cs (.digits negative (10 * acc + (d - 0x30).toNat)) stack := by
  apply feed_step
  have sum : Nat.add (Nat.mul acc 10) (Nat.sub d.toNat 48) = 10 * acc + (d - 0x30).toNat := by
    rw [digit_value d digit]
    show acc * 10 + _ = _
    rw [Nat.mul_comm]
  have fits : Nat.ble (10 * acc + (d - 0x30).toNat) 9007199254740991 = true :=
    Nat.ble_eq_true_of_le small
  rw [step, digit_is, digit, sum, fits]; rfl

theorem run_most {acc n : Nat} {cs rest : Bytes} (h : DigitRun acc cs n rest) : acc ≤ n := by
  induction h with
  | last => omega
  | more _ _ ih => omega

theorem run_ends {acc n : Nat} {cs rest : Bytes} (h : DigitRun acc cs n rest) :
    ∀ b ∈ rest.head?, isDigit b = false := by
  induction h with
  | last _ stop => exact stop
  | more _ _ ih => exact ih

theorem run_feed {acc n : Nat} {cs rest : Bytes} (h : DigitRun acc cs n rest) (small : n ≤ maxInt)
    (negative : Bool) (stack : List Frame) :
    feed cs (.digits negative acc) stack = feed rest (.digits negative n) stack := by
  induction h with
  | last digit _ => exact digits_step digit negative small stack _
  | more digit run ih =>
    rw [digits_step digit negative (Nat.le_trans (run_most run) small)]
    exact ih small

/-- A number ends with the byte behind it: from there on it is a whole value. -/
theorem digits_after {rest : Bytes} (stop : ∀ b ∈ rest.head?, isDigit b = false) (negative : Bool)
    (n : Nat) (stack : List Frame) :
    feed rest (.digits negative n) stack = feed rest (.after (number negative n)) stack := by
  cases rest with
  | nil => cases stack <;> rfl
  | cons b rest =>
    have one : step b.toNat (.digits negative n) stack =
        step b.toNat (.after (number negative n)) stack := by
      show cond (within 48 b.toNat 57) _ _ = _
      rw [digit_is, stop b rfl]; rfl
    rw [feed_cons, feed_cons, one]

theorem zero_after (rest : Bytes) (stack : List Frame) :
    feed rest .zero stack = feed rest (.after (.int 0)) stack := by
  cases rest with
  | nil => cases stack <;> rfl
  | cons b rest => rfl

/-- What is so of a byte from `1` to `9`. -/
theorem opening (d : UInt8) (low : 0x31 ≤ d) (top : d ≤ 0x39) :
    blank d.toNat = false ∧ d.toNat.beq 34 = false ∧ within 49 d.toNat 57 = true ∧
      isDigit d = true ∧ 1 ≤ (d - 0x30).toNat :=
  every_byte (P := fun d => 0x31 ≤ d → d ≤ 0x39 → blank d.toNat = false ∧
    d.toNat.beq 34 = false ∧ within 49 d.toNat 57 = true ∧ isDigit d = true ∧
      1 ≤ (d - 0x30).toNat) (by decide +kernel) d low top

theorem first_digit {d : UInt8} {cs rest : Bytes} {n : Nat} (run : DigitRun 0 (d :: cs) n rest)
    (small : n ≤ maxInt) (negative : Bool) (stack : List Frame) :
    feed cs (.digits negative (d - 0x30).toNat) stack =
      feed rest (.after (number negative n)) stack := by
  have stop := run_ends run
  cases run with
  | last _ _ =>
    rw [Nat.mul_zero, Nat.zero_add] at *
    exact digits_after stop _ _ _
  | more _ run =>
    rw [Nat.mul_zero, Nat.zero_add] at run
    rw [run_feed run small, digits_after stop]

theorem int_feed {cs rest : Bytes} {n : Int} (h : IntLit cs n rest) (stack : List Frame) :
    feed cs .value stack = feed rest (.after (.int n)) stack := by
  cases h with
  | zero => exact zero_after _ _
  | @pos d cs _ n low top run small =>
    obtain ⟨white, quote, nonzero, digit, _⟩ := opening d low top
    have one : step d.toNat .value stack = some (.digits false (d - 0x30).toNat, stack) := by
      rw [step, white, ← digit_value d digit]
      show begins d.toNat stack = _
      rw [begins, quote, nonzero]; rfl
    rw [feed_step one, first_digit run small]; rfl
  | @neg d cs _ n low top run small =>
    obtain ⟨white, quote, nonzero, digit, least⟩ := opening d low top
    have one : step d.toNat .minus stack = some (.digits true (d - 0x30).toNat, stack) := by
      rw [step, nonzero, ← digit_value d digit]; rfl
    have sign : feed (0x2D :: d :: cs) .value stack = feed (d :: cs) .minus stack := rfl
    have most : 1 ≤ n := by
      cases run with
      | last _ _ => omega
      | more _ run => have := run_most run; omega
    rw [sign, feed_step one, first_digit run small]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl

end FvapiProof.Kit
