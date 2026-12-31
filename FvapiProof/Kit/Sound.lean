import FvapiProof.Kit.Whole

/-! What the kit's reader reads is a text of the grammar: from the end of the document back to its
start, each step puts one byte before what is there. No value is spoken of here: `read_text` knows
the value of each text. -/

namespace FvapiProof.Kit

open FvapiKit FvapiSpec.Json FvapiSpec.Check

/-! ## What the rest of a document is, by the place that the reader is at -/

/-- Behind a whole value: the ends of all that stands open. -/
def Closes : List Frame → Bytes → Prop
  | [], cs => Ws cs []
  | .arr _ :: stack, cs => ∃ r, Closes stack r ∧ (Ws cs (0x5D :: r) ∨
      ∃ a b xs, Ws cs (0x2C :: a) ∧ Ws a b ∧ Elems b xs r)
  | .mem _ _ :: stack, cs => ∃ r, Closes stack r ∧ (Ws cs (0x7D :: r) ∨
      ∃ a b ms, Ws cs (0x2C :: a) ∧ Ws a b ∧ Members b ms r)
  /- No value ends there: the reader never comes to it. -/
  | .obj _ :: _, _ => True

/-- Behind a key of the object that stands open on this stack. -/
def AfterKey (stack : List Frame) (cs : Bytes) : Prop :=
  ∃ a b v c, Ws cs (0x3A :: a) ∧ Ws a b ∧ ValueP b v c ∧ Closes (.mem [] [] :: stack) c

/-- Behind the last quote of a text. -/
def Spoken : List Frame → Bytes → Prop
  | .obj _ :: stack, cs => AfterKey stack cs
  | stack, cs => Closes stack cs

def InText (stack : List Frame) (cs : Bytes) : Prop :=
  ∃ chs r, StrBody cs chs r ∧ Spoken stack r

/-- So many hex digits, their number behind the digits before them. -/
def Hexes : (left n : Nat) → Bytes → Nat → Bytes → Prop
  | 0, n, cs, m, r => m = n ∧ r = cs
  | left + 1, n, cs, m, r =>
    ∃ b t d, cs = b :: t ∧ hexVal b = some d ∧ Hexes left (n * 16 + d) t m r

/-- The four digits of the second half of a pair, what is behind them. -/
def Second (stack : List Frame) (cs : Bytes) : Prop :=
  ∃ low r, Hexes 4 0 cs low r ∧ 0xDC00 ≤ low ∧ low ≤ 0xDFFF ∧ InText stack r

/-- Behind the four digits of an escape. -/
def Coded (high m : Nat) (stack : List Frame) (r : Bytes) : Prop :=
  if high = 0 then
    ((m < 0xD800 ∨ 0xDFFF < m) ∧ InText stack r) ∨
      0xD800 ≤ m ∧ m ≤ 0xDBFF ∧ ∃ t, r = 0x5C :: 0x75 :: t ∧ Second stack t
  else 0xDC00 ≤ m ∧ m ≤ 0xDFFF ∧ InText stack r

/-- So many further bytes of a character. -/
def Tail : (left low top : Nat) → Bytes → Bytes → Prop
  | 0, _, _, cs, r => r = cs
  | left + 1, low, top, cs, r =>
    ∃ b t, cs = b :: t ∧ low ≤ b.toNat ∧ b.toNat ≤ top ∧ Tail left 128 191 t r

/-- Digits behind those that make `acc`, maybe none. -/
def Digits (acc : Nat) (cs : Bytes) (n : Nat) (r : Bytes) : Prop :=
  (n = acc ∧ r = cs ∧ ∀ b ∈ cs.head?, isDigit b = false) ∨ DigitRun acc cs n r

/-- What the rest of a document is where the reader ends well from here. A state that the reader
never comes to says nothing. -/
def Means : Mode → List Frame → Bytes → Prop
  | .value, stack, cs => ¬ Keyed stack → ∃ a v b, Ws cs a ∧ ValueP a v b ∧ Closes stack b
  | .first, stack, cs => ∀ done rest, stack = .arr done :: rest → ∃ r, Closes rest r ∧
      (Ws cs (0x5D :: r) ∨ ∃ a xs, Ws cs a ∧ Elems a xs r)
  | .after _, stack, cs => Closes stack cs
  | .key closes, stack, cs => ∀ done rest, stack = .obj done :: rest → ∃ r, Closes rest r ∧
      (closes = true ∧ Ws cs (0x7D :: r) ∨ ∃ a ms, Ws cs a ∧ Members a ms r)
  | .colon, stack, cs => ∀ key done rest, stack = .mem key done :: rest → AfterKey rest cs
  | .text _, stack, cs => InText stack cs
  | .escape _, stack, cs => ∃ c r, Escape cs c r ∧ InText stack r
  | .hex left n high _, stack, cs => left ≠ 0 → ∃ m r, Hexes left n cs m r ∧ Coded high m stack r
  | .pair high _, stack, cs => high ≠ 0 → ∃ t, cs = 0x5C :: 0x75 :: t ∧ Second stack t
  | .pairU high _, stack, cs => high ≠ 0 → ∃ t, cs = 0x75 :: t ∧ Second stack t
  | .tail left low top _ _, stack, cs => left ≠ 0 → ∃ r, Tail left low top cs r ∧ InText stack r
  | .minus, stack, cs => ¬ Keyed stack → ∃ n r, IntLit (0x2D :: cs) n r ∧ Closes stack r
  | .zero, stack, cs => Closes stack cs
  | .digits _ n, stack, cs => n ≤ maxInt → ∃ m r, m ≤ maxInt ∧ Digits n cs m r ∧ Closes stack r
  | .word word _, stack, cs => ∃ r, cs = word.map Nat.toUInt8 ++ r ∧ Closes stack r

/-! ## Parts put together -/

theorem skip_more {b : UInt8} {cs r : Bytes} (white : blank b.toNat = true) (h : Ws cs r) :
    Ws (b :: cs) r := .skip (by rw [← blank_is]; exact white) h

theorem stands {b : UInt8} (black : blank b.toNat = false) (cs : Bytes) : Ws (b :: cs) (b :: cs) :=
  .stop fun c same => by
    cases same
    rw [← blank_is]; exact black

theorem closes_more {b : UInt8} (white : blank b.toNat = true) {stack : List Frame} {cs : Bytes}
    (h : Closes stack cs) : Closes stack (b :: cs) := by
  cases stack with
  | nil => exact skip_more white h
  | cons frame rest =>
    cases frame with
    | arr done =>
      obtain ⟨r, open_, h⟩ := h
      exact ⟨r, open_, h.imp (skip_more white) fun ⟨a, b, xs, comma, more⟩ =>
        ⟨a, b, xs, skip_more white comma, more⟩⟩
    | mem key done =>
      obtain ⟨r, open_, h⟩ := h
      exact ⟨r, open_, h.imp (skip_more white) fun ⟨a, b, ms, comma, more⟩ =>
        ⟨a, b, ms, skip_more white comma, more⟩⟩
    | obj done => trivial

/-- A value in an array + what is behind it = the elements from there on. -/
theorem elems_of {a b : Bytes} {v : Tree} {done : List FvapiKit.Value} {stack : List Frame}
    (value : ValueP a v b) (h : Closes (.arr done :: stack) b) :
    ∃ r xs, Closes stack r ∧ Elems a xs r := by
  obtain ⟨r, open_, h⟩ := h
  rcases h with close | ⟨_, _, xs, comma, white, more⟩
  · exact ⟨r, [v], open_, .last value close⟩
  · exact ⟨r, v :: xs, open_, .cons value comma white more⟩

theorem members_of {cs a : Bytes} {key : String} {stack : List Frame} (text : StrLit cs key a)
    (h : AfterKey stack a) : ∃ r ms, Closes stack r ∧ Members cs ms r := by
  obtain ⟨_, _, v, _, colon, white, value, r, open_, h⟩ := h
  rcases h with close | ⟨_, _, ms, comma, white', more⟩
  · exact ⟨r, [(key, v)], open_, .last text colon white value close⟩
  · exact ⟨r, (key, v) :: ms, open_, .cons text colon white value comma white' more⟩

theorem byte_eq {b c : UInt8} (h : b.toNat.beq c.toNat = true) : b = c :=
  UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h)

/-- One byte behind a whole value. -/
theorem ends_means {b : UInt8} {v : FvapiKit.Value} {stack stack' : List Frame} {mode : Mode}
    {cs : Bytes} (one : ends b.toNat v stack = some (mode, stack')) (h : Means mode stack' cs) :
    Closes stack (b :: cs) := by
  cases white : blank b.toNat with
  | true =>
    change cond (blank b.toNat) _ _ = _ at one
    rw [white] at one; cases one
    exact closes_more white h
  | false =>
    match stack, one with
    | [], one =>
      change cond (blank b.toNat) _ _ = _ at one
      rw [white] at one; cases one
    | .obj _ :: _, _ => trivial
    | .arr done :: rest, one =>
      change cond (blank b.toNat) _ (cond (b.toNat.beq 44) _ (cond (b.toNat.beq 93) _ _)) = _ at one
      rw [white] at one
      cases comma : b.toNat.beq 44 with
      | true =>
        rw [comma] at one; cases one
        obtain ⟨a, w, b', white', value, close⟩ := h (free_arr _ _)
        obtain ⟨r, xs, open_, elems⟩ := elems_of value close
        cases byte_eq (c := 0x2C) comma
        exact ⟨r, open_, .inr ⟨cs, a, xs, stands rfl cs, white', elems⟩⟩
      | false =>
        rw [comma] at one
        cases close : b.toNat.beq 93 with
        | true =>
          rw [close] at one; cases one
          cases byte_eq (c := 0x5D) close
          exact ⟨cs, h, .inl (stands rfl cs)⟩
        | false => rw [close] at one; cases one
    | .mem key done :: rest, one =>
      change cond (blank b.toNat) _ (cond (b.toNat.beq 44) _ (cond (b.toNat.beq 125) _ _)) = _
        at one
      rw [white] at one
      cases comma : b.toNat.beq 44 with
      | true =>
        rw [comma] at one; cases one
        obtain ⟨r, open_, bad | ⟨a, ms, white', members⟩⟩ := h _ _ rfl
        · cases bad.1
        · cases byte_eq (c := 0x2C) comma
          exact ⟨r, open_, .inr ⟨cs, a, ms, stands rfl cs, white', members⟩⟩
      | false =>
        rw [comma] at one
        cases close : b.toNat.beq 125 with
        | true =>
          rw [close] at one; cases one
          cases byte_eq (c := 0x7D) close
          exact ⟨cs, h, .inl (stands rfl cs)⟩
        | false => rw [close] at one; cases one

/-! ## Numbers -/

theorem digits_more {d : UInt8} {acc n : Nat} {cs r : Bytes} (digit : isDigit d = true)
    (h : Digits (10 * acc + (d - 0x30).toNat) cs n r) : DigitRun acc (d :: cs) n r := by
  rcases h with ⟨rfl, rfl, stop⟩ | run
  · exact .last digit stop
  · exact .more digit run

theorem opening_of {d : UInt8} (h : within 49 d.toNat 57 = true) :
    0x31 ≤ d ∧ d ≤ 0x39 ∧ isDigit d = true ∧ Nat.sub d.toNat 48 = 10 * 0 + (d - 0x30).toNat ∧
      (d - 0x30).toNat ≤ 9 :=
  every_byte (P := fun d => within 49 d.toNat 57 = true → 0x31 ≤ d ∧ d ≤ 0x39 ∧
    isDigit d = true ∧ Nat.sub d.toNat 48 = 10 * 0 + (d - 0x30).toNat ∧ (d - 0x30).toNat ≤ 9)
    (by decide +kernel) d h

/-- One byte at the place of a value. -/
theorem begins_means {b : UInt8} {stack stack' : List Frame} {mode : Mode} {cs : Bytes}
    (one : begins b.toNat stack = some (mode, stack')) (h : Means mode stack' cs)
    (free : ¬ Keyed stack) : ∃ v r, ValueP (b :: cs) v r ∧ Closes stack r := by
  rw [begins] at one
  cases quote : b.toNat.beq 34 with
  | true =>
    rw [quote] at one; cases one
    cases byte_eq (c := 0x22) quote
    obtain ⟨chs, r, body, behind⟩ := h
    refine ⟨_, r, .str (.mk body), ?_⟩
    cases stack with
    | nil => exact behind
    | cons frame rest =>
      cases frame with
      | obj done => exact absurd ⟨done, rest, rfl⟩ free
      | _ => exact behind
  | false =>
  rw [quote] at one
  cases digit : within 49 b.toNat 57 with
  | true =>
    rw [digit] at one; cases one
    obtain ⟨low, top, is, sum, small⟩ := opening_of digit
    rw [sum] at h
    obtain ⟨n, r, most, digits, close⟩ := h (by rw [maxInt]; omega)
    exact ⟨_, r, .int (.pos low top (digits_more is digits) most), close⟩
  | false =>
  rw [digit] at one
  cases zero : b.toNat.beq 48 with
  | true =>
    rw [zero] at one; cases one
    cases byte_eq (c := 0x30) zero
    exact ⟨_, cs, .int .zero, h⟩
  | false =>
  rw [zero] at one
  cases minus : b.toNat.beq 45 with
  | true =>
    rw [minus] at one; cases one
    cases byte_eq (c := 0x2D) minus
    obtain ⟨n, r, number, close⟩ := h free
    exact ⟨_, r, .int number, close⟩
  | false =>
  rw [minus] at one
  cases array : b.toNat.beq 91 with
  | true =>
    rw [array] at one
    cases byte_eq (c := 0x5B) array
    cases room : Nat.blt stack.length 32 with
    | false => rw [room] at one; cases one
    | true =>
      rw [room] at one; cases one
      obtain ⟨r, close, white | ⟨a, xs, white, elems⟩⟩ := h _ _ rfl
      · exact ⟨_, r, .arrEmpty white, close⟩
      · exact ⟨_, r, .arr white elems, close⟩
  | false =>
  rw [array] at one
  cases object : b.toNat.beq 123 with
  | true =>
    rw [object] at one
    cases byte_eq (c := 0x7B) object
    cases room : Nat.blt stack.length 32 with
    | false => rw [room] at one; cases one
    | true =>
      rw [room] at one; cases one
      obtain ⟨r, close, ⟨_, white⟩ | ⟨a, ms, white, members⟩⟩ := h _ _ rfl
      · exact ⟨_, r, .objEmpty white, close⟩
      · exact ⟨_, r, .obj white members, close⟩
  | false =>
  rw [object] at one
  cases yes : b.toNat.beq 116 with
  | true =>
    rw [yes] at one; cases one
    cases byte_eq (c := 0x74) yes
    obtain ⟨r, rfl, close⟩ := h
    exact ⟨_, r, .trueLit, close⟩
  | false =>
  rw [yes] at one
  cases no : b.toNat.beq 102 with
  | true =>
    rw [no] at one; cases one
    cases byte_eq (c := 0x66) no
    obtain ⟨r, rfl, close⟩ := h
    exact ⟨_, r, .falseLit, close⟩
  | false =>
  rw [no] at one
  cases null : b.toNat.beq 110 with
  | true =>
    rw [null] at one; cases one
    cases byte_eq (c := 0x6E) null
    obtain ⟨r, rfl, close⟩ := h
    exact ⟨_, r, .nullLit, close⟩
  | false => rw [null] at one; cases one

end FvapiProof.Kit
