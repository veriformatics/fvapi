import FvapiProof.Json.Print
import FvapiProof.Json.Decode

/-! The canonical JSON printer is injective on every value, in-profile integers or not (unique
readability: an integer's text is a maximal digit run, a string's text closes at its own quote).
Consumer: `F2Authority.decodeRecord_encode` — a record `putRecord` accepted decodes back to its
exact payload with no premise on the payload's integers. -/
namespace FvapiProof.Store.F2Codec

open Fvapi.Json (Value)
open FvapiSpec.Json

/-- No digit opens the rest (the follow set of an integer's text). -/
abbrev NoDigit (r : Bytes) : Prop := ∀ b ∈ r.head?, isDigit b = false

section Digits

private theorem digit_char_bounds {c : Char} (hc : c.isDigit = true) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simpa using Char.isDigit_iff_toNat.mp hc

private theorem digit_byte_nat {c : Char} (hc : c.isDigit = true) :
    c.toNat.toUInt8.toNat = c.toNat := by
  have h := digit_char_bounds hc
  exact UInt8.toNat_ofNat_of_lt' (by change c.toNat < 256; omega)

private theorem digit_byte_value {c : Char} (hc : c.isDigit = true) :
    (c.toNat.toUInt8 - 0x30).toNat = c.toNat - 48 := by
  rw [UInt8.toNat_sub_of_le _ _ (FvapiProof.Json.digit_byte_bounds hc).1, digit_byte_nat hc]
  rfl

private theorem digits_derivation (cs : List Char) (hne : cs ≠ [])
    (hd : ∀ c ∈ cs, c.isDigit = true) (rest : Bytes) (hr : NoDigit rest) (acc : Nat) :
    DigitRun acc (cs.map (fun c => c.toNat.toUInt8) ++ rest)
      (Nat.ofDigitChars 10 cs acc) rest := by
  induction cs generalizing acc with
  | nil => contradiction
  | cons c cs ih =>
    have hc := hd c (by simp)
    have hb : isDigit c.toNat.toUInt8 = true := by
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]
      exact FvapiProof.Json.digit_byte_bounds hc
    cases cs with
    | nil =>
      simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Nat.ofDigitChars_cons, Nat.ofDigitChars_nil, digit_byte_value hc,
        ↓Char.isValue, Char.reduceToNat] using
        DigitRun.last (acc := acc) hb hr
    | cons d ds =>
      have hi := ih (by simp) (fun c hm => hd c (by simp [hm]))
        (10 * acc + (c.toNat.toUInt8 - 0x30).toNat)
      simpa only [List.map_cons, List.cons_append, Nat.ofDigitChars_cons,
        digit_byte_value hc, ↓Char.isValue, Char.reduceToNat] using DigitRun.more hb hi

/-- The digit bytes of `k`'s shortest decimal text (`intText` after its sign). -/
abbrev digitBytes (k : Nat) : Bytes := (Nat.toDigits 10 k).map fun c => c.toNat.toUInt8

theorem digitBytes_run (k : Nat) (rest : Bytes) (hr : NoDigit rest) :
    DigitRun 0 (digitBytes k ++ rest) k rest := by
  have hd := digits_derivation (Nat.toDigits 10 k) Nat.toDigits_ne_nil
    (fun c hm => Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hm) rest hr 0
  rwa [Nat.ofDigitChars_ten_toDigits] at hd

theorem digitRun_head {acc n : Nat} {cs rest : Bytes} (h : DigitRun acc cs n rest) :
    ∃ d t, cs = d :: t ∧ isDigit d = true := by
  cases h with
  | last hd _ => exact ⟨_, _, rfl, hd⟩
  | more hd _ => exact ⟨_, _, rfl, hd⟩

/-- A maximal digit run has one reading. -/
theorem digitRun_unique {acc n m : Nat} {cs r s : Bytes} (h1 : DigitRun acc cs n r)
    (h2 : DigitRun acc cs m s) : n = m ∧ r = s := by
  induction h1 generalizing m s with
  | last _ hr =>
    cases h2 with
    | last _ _ => exact ⟨rfl, rfl⟩
    | more _ h' =>
      obtain ⟨d, t, rfl, hd⟩ := digitRun_head h'
      have bad := hr d (by simp)
      rw [hd] at bad
      cases bad
  | more _ h ih =>
    cases h2 with
    | last _ hr =>
      obtain ⟨d, t, rfl, hd⟩ := digitRun_head h
      have bad := hr d (by simp)
      rw [hd] at bad
      cases bad
    | more _ h' => exact ih h'

theorem digitBytes_head (k : Nat) : ∃ d t, digitBytes k = d :: t ∧ isDigit d = true := by
  have run := digitBytes_run k [] (by simp [NoDigit])
  rw [List.append_nil] at run
  exact digitRun_head run

theorem intText_eq (n : Int) :
    intText n = (if n < 0 then [0x2D] else []) ++ digitBytes n.natAbs := rfl

/-- Integer texts read back uniquely before a non-digit (no profile bound needed). -/
theorem intText_unique {n m : Int} {r1 r2 : Bytes} (h1 : NoDigit r1) (h2 : NoDigit r2)
    (h : intText n ++ r1 = intText m ++ r2) : n = m ∧ r1 = r2 := by
  have runN := digitBytes_run n.natAbs r1 h1
  have runM := digitBytes_run m.natAbs r2 h2
  obtain ⟨dn, tn, headN, digitN⟩ := digitRun_head runN
  obtain ⟨dm, tm, headM, digitM⟩ := digitRun_head runM
  have sign : ∀ k : Nat, n.natAbs = k → m.natAbs = k → (n < 0 ↔ m < 0) → n = m := by
    intro k hn hm iff
    rcases Int.natAbs_eq n with e1 | e1 <;> rcases Int.natAbs_eq m with e2 | e2 <;> omega
  rw [intText_eq, intText_eq, List.append_assoc, List.append_assoc] at h
  by_cases hn : n < 0 <;> by_cases hm : m < 0 <;>
    simp only [hn, hm, ↓reduceIte, List.nil_append, List.singleton_append] at h
  · obtain ⟨-, tail⟩ := List.cons.inj h
    rw [tail] at runN
    obtain ⟨abs, rest⟩ := digitRun_unique runN runM
    exact ⟨sign _ abs rfl (iff_of_true hn hm), rest⟩
  · rw [headM] at h
    have e := (List.cons.inj h).1
    subst e
    exact absurd digitM (by decide)
  · rw [headN] at h
    have e := (List.cons.inj h).1
    subst e
    exact absurd digitN (by decide)
  · rw [h] at runN
    obtain ⟨abs, rest⟩ := digitRun_unique runN runM
    exact ⟨sign _ abs rfl (iff_of_false hn hm), rest⟩

end Digits

section Strings

/-- A string literal has one reading (the shipped parser is a function: `strLit_complete`). -/
theorem strLit_unique {cs : Bytes} {s t : String} {r1 r2 : Bytes} (h1 : StrLit cs s r1)
    (h2 : StrLit cs t r2) : s = t ∧ r1 = r2 := by
  have hb : FvapiProof.Json.bytesAt cs.toByteArray 0 = cs := by
    simp only [FvapiProof.Json.bytesAt, List.drop_zero]
    exact List.toList_data_toByteArray
  rw [← hb] at h1 h2
  obtain ⟨-, j, p1, e1⟩ := FvapiProof.Json.strLit_complete h1
  obtain ⟨-, k, p2, e2⟩ := FvapiProof.Json.strLit_complete h2
  rw [p1] at p2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj p2)
  exact ⟨rfl, e1.symm.trans e2⟩

theorem strText_unique {s t : String} {r1 r2 : Bytes} (h : strText s ++ r1 = strText t ++ r2) :
    s = t ∧ r1 = r2 := by
  have h1 := FvapiProof.Json.strText_literal s r1
  rw [h] at h1
  exact strLit_unique h1 (FvapiProof.Json.strText_literal t r2)

end Strings

section Heads

/-- The constructor class a text's first byte names; `,` `]` `}` name none (class 7). -/
def headClass (b : UInt8) : Nat :=
  if isDigit b || b == 0x2D then 3
  else if b == 0x6E then 0 else if b == 0x74 then 1 else if b == 0x66 then 2
  else if b == 0x22 then 4 else if b == 0x5B then 5 else if b == 0x7B then 6 else 7

def valueClass : Value → Nat
  | .null => 0
  | .bool true => 1
  | .bool false => 2
  | .int _ => 3
  | .str _ => 4
  | .arr _ => 5
  | .obj _ => 6

theorem valueClass_le (v : Value) : valueClass v ≤ 6 := by
  cases v with
  | bool b => cases b <;> simp [valueClass]
  | _ => simp [valueClass]

theorem canonical_head (v : Value) :
    ∃ b t, canonical v = b :: t ∧ headClass b = valueClass v := by
  cases v with
  | null => exact ⟨_, _, rfl, by decide⟩
  | bool b => cases b <;> exact ⟨_, _, rfl, by decide⟩
  | int n =>
    by_cases hn : n < 0
    · refine ⟨0x2D, digitBytes n.natAbs, ?_, by simp only [valueClass]; decide⟩
      show intText n = _
      rw [intText_eq]
      simp only [hn, ↓reduceIte, List.singleton_append]
    · obtain ⟨d, t, eq, digit⟩ := digitBytes_head n.natAbs
      refine ⟨d, t, ?_, ?_⟩
      · show intText n = _
        rw [intText_eq]
        simp only [hn, ↓reduceIte, List.nil_append, eq]
      · simp only [headClass, digit, Bool.true_or, ↓reduceIte, valueClass]
  | str s => exact ⟨_, _, rfl, by simp only [valueClass]; decide⟩
  | arr xs => exact ⟨_, _, rfl, by simp only [valueClass]; decide⟩
  | obj ms => exact ⟨_, _, rfl, by simp only [valueClass]; decide⟩

theorem class_eq {v w : Value} {r1 r2 : Bytes} (h : canonical v ++ r1 = canonical w ++ r2) :
    valueClass v = valueClass w := by
  obtain ⟨b, t, hv, cv⟩ := canonical_head v
  obtain ⟨b', t', hw, cw⟩ := canonical_head w
  rw [hv, hw, List.cons_append, List.cons_append] at h
  rw [← cv, ← cw, (List.cons.inj h).1]

theorem canonicalList_head {xs : List Value} (ne : xs ≠ []) (rest : Bytes) :
    ∃ b t, canonicalList xs ++ rest = b :: t ∧ headClass b ≤ 6 := by
  match xs, ne with
  | [x], _ =>
    obtain ⟨b, t, hx, cx⟩ := canonical_head x
    refine ⟨b, t ++ rest, ?_, by rw [cx]; exact valueClass_le x⟩
    simp only [canonicalList, hx, List.cons_append]
  | x :: y :: ys, _ =>
    obtain ⟨b, t, hx, cx⟩ := canonical_head x
    refine ⟨b, t ++ 0x2C :: (canonicalList (y :: ys) ++ rest), ?_,
      by rw [cx]; exact valueClass_le x⟩
    simp only [canonicalList, hx, List.cons_append, List.append_assoc]

theorem members_head {ms : List (String × Value)} (ne : ms ≠ []) (rest : Bytes) :
    ∃ t, canonicalMembers ms ++ rest = 0x22 :: t := by
  match ms, ne with
  | [(k, v)], _ => exact ⟨_, rfl⟩
  | (k, v) :: p :: ms, _ => exact ⟨_, rfl⟩

end Heads

mutual
theorem value_unique : (v w : Value) → (r1 r2 : Bytes) → NoDigit r1 → NoDigit r2 →
    canonical v ++ r1 = canonical w ++ r2 → v = w ∧ r1 = r2
  | .null, w, r1, r2, _, _, h => by
    have same := class_eq h
    cases w with
    | null => exact ⟨rfl, List.append_cancel_left h⟩
    | bool b => cases b <;> simp [valueClass] at same
    | _ => simp [valueClass] at same
  | .bool true, w, r1, r2, _, _, h => by
    have same := class_eq h
    cases w with
    | bool b =>
      cases b
      · simp [valueClass] at same
      · exact ⟨rfl, List.append_cancel_left h⟩
    | _ => simp [valueClass] at same
  | .bool false, w, r1, r2, _, _, h => by
    have same := class_eq h
    cases w with
    | bool b =>
      cases b
      · exact ⟨rfl, List.append_cancel_left h⟩
      · simp [valueClass] at same
    | _ => simp [valueClass] at same
  | .int n, w, r1, r2, h1, h2, h => by
    have same := class_eq h
    cases w with
    | int m =>
      obtain ⟨e, r⟩ := intText_unique h1 h2 h
      exact ⟨by rw [e], r⟩
    | bool b => cases b <;> simp [valueClass] at same
    | _ => simp [valueClass] at same
  | .str s, w, r1, r2, _, _, h => by
    have same := class_eq h
    cases w with
    | str t =>
      obtain ⟨e, r⟩ := strText_unique h
      exact ⟨by rw [e], r⟩
    | bool b => cases b <;> simp [valueClass] at same
    | _ => simp [valueClass] at same
  | .arr xs, w, r1, r2, _, _, h => by
    have same := class_eq h
    cases w with
    | arr ys =>
      have h' : canonicalList xs ++ 0x5D :: r1 = canonicalList ys ++ 0x5D :: r2 := by
        simpa only [canonical, List.cons_append, List.append_assoc, List.singleton_append,
          List.nil_append, List.cons.injEq, true_and] using h
      obtain ⟨e, r⟩ := list_unique xs ys r1 r2 h'
      exact ⟨by rw [e], r⟩
    | bool b => cases b <;> simp [valueClass] at same
    | _ => simp [valueClass] at same
  | .obj ms, w, r1, r2, _, _, h => by
    have same := class_eq h
    cases w with
    | obj ns =>
      have h' : canonicalMembers ms ++ 0x7D :: r1 = canonicalMembers ns ++ 0x7D :: r2 := by
        simpa only [canonical, List.cons_append, List.append_assoc, List.singleton_append,
          List.nil_append, List.cons.injEq, true_and] using h
      obtain ⟨e, r⟩ := members_unique ms ns r1 r2 h'
      exact ⟨by rw [e], r⟩
    | bool b => cases b <;> simp [valueClass] at same
    | _ => simp [valueClass] at same
termination_by v => sizeOf v

theorem list_unique : (xs ys : List Value) → (r1 r2 : Bytes) →
    canonicalList xs ++ 0x5D :: r1 = canonicalList ys ++ 0x5D :: r2 → xs = ys ∧ r1 = r2
  | [], [], r1, r2, h => by
    simp only [canonicalList, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], y :: ys, r1, r2, h => by
    obtain ⟨b, t, hy, cb⟩ := canonicalList_head (xs := y :: ys) (by simp) (0x5D :: r2)
    rw [hy] at h
    simp only [canonicalList, List.nil_append, List.cons.injEq] at h
    rw [← h.1] at cb
    exact absurd cb (by decide)
  | x :: xs, [], r1, r2, h => by
    obtain ⟨b, t, hx, cb⟩ := canonicalList_head (xs := x :: xs) (by simp) (0x5D :: r1)
    rw [hx] at h
    simp only [canonicalList, List.nil_append, List.cons.injEq] at h
    rw [h.1] at cb
    exact absurd cb (by decide)
  | [x], [y], r1, r2, h => by
    simp only [canonicalList] at h
    obtain ⟨e, r⟩ := value_unique x y (0x5D :: r1) (0x5D :: r2) (by simp [NoDigit, isDigit])
      (by simp [NoDigit, isDigit]) h
    exact ⟨by rw [e], (List.cons.inj r).2⟩
  | [x], y :: y' :: ys, r1, r2, h => by
    simp only [canonicalList, List.append_assoc, List.cons_append] at h
    obtain ⟨-, r⟩ := value_unique x y _ _ (by simp [NoDigit, isDigit])
      (by simp [NoDigit, isDigit]) h
    exact absurd (List.cons.inj r).1 (by decide)
  | x :: x' :: xs, [y], r1, r2, h => by
    simp only [canonicalList, List.append_assoc, List.cons_append] at h
    obtain ⟨-, r⟩ := value_unique x y _ _ (by simp [NoDigit, isDigit])
      (by simp [NoDigit, isDigit]) h
    exact absurd (List.cons.inj r).1 (by decide)
  | x :: x' :: xs, y :: y' :: ys, r1, r2, h => by
    simp only [canonicalList, List.append_assoc, List.cons_append] at h
    obtain ⟨e, r⟩ := value_unique x y _ _ (by simp [NoDigit, isDigit])
      (by simp [NoDigit, isDigit]) h
    obtain ⟨e', r'⟩ := list_unique (x' :: xs) (y' :: ys) r1 r2 (List.cons.inj r).2
    exact ⟨by rw [e, e'], r'⟩
termination_by xs => sizeOf xs

theorem members_unique : (ms ns : List (String × Value)) → (r1 r2 : Bytes) →
    canonicalMembers ms ++ 0x7D :: r1 = canonicalMembers ns ++ 0x7D :: r2 → ms = ns ∧ r1 = r2
  | [], [], r1, r2, h => by
    simp only [canonicalMembers, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], p :: ns, r1, r2, h => by
    obtain ⟨t, hp⟩ := members_head (ms := p :: ns) (by simp) (0x7D :: r2)
    rw [hp] at h
    simp only [canonicalMembers, List.nil_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | p :: ms, [], r1, r2, h => by
    obtain ⟨t, hp⟩ := members_head (ms := p :: ms) (by simp) (0x7D :: r1)
    rw [hp] at h
    simp only [canonicalMembers, List.nil_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | [(k, v)], [(k', v')], r1, r2, h => by
    simp only [canonicalMembers, List.append_assoc, List.cons_append] at h
    obtain ⟨ek, rk⟩ := strText_unique h
    obtain ⟨ev, rv⟩ := value_unique v v' _ _ (by simp [NoDigit, isDigit])
      (by simp [NoDigit, isDigit])
      (List.cons.inj rk).2
    exact ⟨by rw [ek, ev], (List.cons.inj rv).2⟩
  | [(k, v)], (k', v') :: q :: ns, r1, r2, h => by
    simp only [canonicalMembers, List.append_assoc, List.cons_append] at h
    obtain ⟨-, rk⟩ := strText_unique h
    obtain ⟨-, rv⟩ := value_unique v v' _ _ (by simp [NoDigit, isDigit])
      (by simp [NoDigit, isDigit])
      (List.cons.inj rk).2
    exact absurd (List.cons.inj rv).1 (by decide)
  | (k, v) :: p :: ms, [(k', v')], r1, r2, h => by
    simp only [canonicalMembers, List.append_assoc, List.cons_append] at h
    obtain ⟨-, rk⟩ := strText_unique h
    obtain ⟨-, rv⟩ := value_unique v v' _ _ (by simp [NoDigit, isDigit])
      (by simp [NoDigit, isDigit])
      (List.cons.inj rk).2
    exact absurd (List.cons.inj rv).1 (by decide)
  | (k, v) :: p :: ms, (k', v') :: q :: ns, r1, r2, h => by
    simp only [canonicalMembers, List.append_assoc, List.cons_append] at h
    obtain ⟨ek, rk⟩ := strText_unique h
    obtain ⟨ev, rv⟩ := value_unique v v' _ _ (by simp [NoDigit, isDigit])
      (by simp [NoDigit, isDigit])
      (List.cons.inj rk).2
    obtain ⟨em, rm⟩ := members_unique (p :: ms) (q :: ns) r1 r2 (List.cons.inj rv).2
    exact ⟨by rw [ek, ev, em], rm⟩
termination_by ms => sizeOf ms
end

/-- The canonical text tells every two values apart (no profile premise). -/
theorem canonical_injective_all {v w : Value} (h : canonical v = canonical w) : v = w :=
  (value_unique v w [] [] (by simp [NoDigit]) (by simp [NoDigit]) (by simpa using h)).1

/-- Shipped `print` is injective on every value. -/
theorem print_injective {v w : Value} (h : Fvapi.Json.print v = Fvapi.Json.print w) : v = w := by
  have lists := congrArg (fun bytes : ByteArray => bytes.data.toList) h
  rw [FvapiProof.Json.print_exact, FvapiProof.Json.print_exact] at lists
  exact canonical_injective_all lists

#print axioms digitRun_unique
#print axioms intText_unique
#print axioms strText_unique
#print axioms canonical_injective_all
#print axioms print_injective

end FvapiProof.Store.F2Codec
