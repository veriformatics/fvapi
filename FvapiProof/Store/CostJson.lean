import FvapiRef.Store.CostJson
import FvapiProof.Store.Cost
import FvapiProof.Json.Decode.Index

/-! E-A40 slice 2a: the decoder's string charge (`strCharge`, the `parseStr` loop with
`lean_string_push` growth) is linear in the bytes `parseStr` consumes: ≤ 64 B per byte plus the
buffer's potential (an own buffer pays its next doubling from 4 B per pushed byte). -/
namespace FvapiProof.Store.CostJson

open Fvapi.Json Fvapi.Store.Cost

@[simp] theorem add_bytes (a b : Charge) : (a + b).bytes = a.bytes + b.bytes := rfl
@[simp] theorem empty_bytes : ({} : Charge).bytes = 0 := rfl
@[simp] theorem box1_bytes : box1.bytes = 16 := rfl
@[simp] theorem pair_bytes : pair.bytes = 24 := rfl
@[simp] theorem stringObj_bytes (cap : Nat) : (stringObj cap).bytes = 32 + cap := rfl

/-! ### String buffers -/

/-- What an own buffer still owes its next doubling, or a shared one its first copy. -/
def potential (buf : Buf) : Nat :=
  if buf.own then 4 * buf.size + 22 - 2 * buf.cap else 2 * buf.size + 20

/-- An own buffer's capacity stays within 2·size + 11 (every growth from size + 5 > cap). -/
def BufInv (buf : Buf) : Prop := buf.own = true → buf.cap ≤ 2 * buf.size + 11

theorem push_inv {buf : Buf} (h : BufInv buf) (u : Nat) : BufInv (push buf u).2 := by
  rcases buf with ⟨size, cap, own⟩
  unfold BufInv at h ⊢
  unfold push
  intro _
  cases own
  · simp
    omega
  · have hc : cap ≤ 2 * size + 11 := h rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> simp <;> omega

theorem push_bytes {buf : Buf} (h : BufInv buf) {u : Nat} (hu : u ≤ 4) :
    (push buf u).1.bytes + potential (push buf u).2 ≤ 48 + potential buf := by
  rcases buf with ⟨size, cap, own⟩
  unfold BufInv at h
  unfold push potential
  cases own
  · simp
    omega
  · have hc : cap ≤ 2 * size + 11 := h rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> simp <;> omega

/-! ### Escapes -/

theorem hex4Charge_go_bytes (b : ByteArray) (i k : Nat) :
    (hex4Charge.go b i k).bytes ≤ 16 * (4 - k) := by
  fun_induction hex4Charge.go b i k <;> simp_all <;> omega

theorem hex4Charge_bytes (b : ByteArray) (i : Nat) : (hex4Charge b i).bytes ≤ 64 := by
  have := hex4Charge_go_bytes b i 0
  unfold hex4Charge
  omega

theorem unicodeEscapeCharge_bytes (b : ByteArray) (i : Nat) :
    (unicodeEscapeCharge b i).bytes ≤ 208 := by
  have h₁ := hex4Charge_bytes b i
  have h₂ := hex4Charge_bytes b (i + 6)
  unfold unicodeEscapeCharge
  repeat' split
  all_goals (try simp only [add_bytes, pair_bytes, box1_bytes])
  all_goals omega

theorem escapeCharge_bytes (b : ByteArray) (i : Nat) : (escapeCharge b i).bytes ≤ 208 := by
  have := unicodeEscapeCharge_bytes b (i + 1)
  unfold escapeCharge
  split <;> simp_all

theorem hex4_some_le {b : ByteArray} {m n : Nat} (h : hex4 b m = some n) : m + 4 ≤ b.size := by
  apply Classical.byContradiction
  intro hlt
  have h3 : b[m + 3]? = none := by simp; omega
  unfold hex4 at h
  simp [h3] at h

theorem hex4Charge_none {b : ByteArray} {m : Nat} (h : hex4 b m = none) :
    (hex4Charge b m).bytes ≤ 48 := by
  unfold hex4 at h
  simp only [hex4Charge, hex4Charge.go, Nat.add_zero, Nat.reduceAdd, Nat.reduceLT,
    ↓reduceDIte]
  repeat' split
  all_goals simp_all

theorem unicodeEscape_some {b : ByteArray} {m j : Nat} {c : Char}
    (h : unicodeEscape b m = some (c, j)) : m + 4 ≤ j ∧ j ≤ b.size := by
  unfold unicodeEscape at h
  split at h
  · contradiction
  · rename_i n hn
    have := hex4_some_le hn
    repeat' split at h
    all_goals simp_all
    all_goals first | omega | (have := hex4_some_le ‹hex4 b (m + 6) = some _›; omega)

theorem escape_some_bytes {b : ByteArray} {k j : Nat} {ch : Char}
    (h : escape b k = some (ch, j)) :
    (escapeCharge b k).bytes + 48 ≤ 64 * (j + 1 - k) ∧ j ≤ b.size := by
  have hu := unicodeEscapeCharge_bytes b (k + 1)
  unfold escape at h
  unfold escapeCharge
  split at h
  case h_9 heq =>
    have hj := unicodeEscape_some h
    simp only [heq]
    omega
  case h_10 => simp at h
  all_goals
    rename_i heq
    have hk := FvapiProof.Json.index_lt_of_some heq
    simp only [heq, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨-, rfl⟩ := h
    simp only [add_bytes, pair_bytes, box1_bytes]
    omega

theorem escape_none_bytes {b : ByteArray} {k : Nat} (h : escape b k = none) :
    (escapeCharge b k).bytes ≤ 64 * (b.size + 1 - k) := by
  unfold escape at h
  unfold escapeCharge
  split at h
  case h_9 heq =>
    have hk := FvapiProof.Json.index_lt_of_some heq
    simp only [heq]
    rcases hn : hex4 b (k + 1) with _ | n
    · have e : unicodeEscapeCharge b (k + 1) = hex4Charge b (k + 1) := by
        unfold unicodeEscapeCharge
        simp only [hn]
      rw [e]
      have := hex4Charge_none hn
      omega
    · have := hex4_some_le hn
      have := unicodeEscapeCharge_bytes b (k + 1)
      omega
  case h_10 =>
    split <;> simp_all
  all_goals simp at h

/-! ### The `parseStr` loop -/

/-- Where `parseStr` from `i` stops: after the closing quote; `b.size` when it fails. -/
def strEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    let c := b[i]
    if c == 0x22 then i + 1
    else if c == 0x5C then
      match he : escape b (i + 1) with
      | some (_, j) =>
        have := escape_lt he
        strEnd b j
      | none => b.size
    else if c < 0x20 then b.size
    else
      match hd : b.utf8DecodeChar? i with
      | some ch =>
        have := ch.utf8Size_pos
        strEnd b (i + ch.utf8Size)
      | none => b.size
  else b.size
termination_by b.size - i

theorem strEnd_ge (b : ByteArray) (i : Nat) (hi : i ≤ b.size) : i ≤ strEnd b i := by
  fun_induction strEnd b i with
  | case1 => omega
  | case2 i _ _ _ _ _ j he _ ih =>
    have := (escape_some_bytes he).2
    have := ih (by omega)
    omega
  | case5 i _ _ _ _ _ ch hd _ ih =>
    have := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
    have := ih this
    omega
  | _ => omega

theorem strEnd_quote {b : ByteArray} {i : Nat} (hi : i < b.size) (hq : (b[i] == 34) = true) :
    strEnd b i = i + 1 := by
  rw [strEnd]
  simp [hi, hq]

theorem strEnd_escape {b : ByteArray} {i j : Nat} {ch : Char} (hi : i < b.size)
    (hq : ¬(b[i] == 34) = true) (hb : (b[i] == 92) = true)
    (he : escape b (i + 1) = some (ch, j)) : strEnd b i = strEnd b j := by
  rw [strEnd]
  simp only [hi, ↓reduceDIte, hq, hb, ↓reduceIte]
  repeat' split
  all_goals simp_all

theorem strEnd_fail {b : ByteArray} {i : Nat} (hi : i < b.size)
    (hf : ((b[i] == 92) = true ∧ escape b (i + 1) = none) ∨
      (¬(b[i] == 92) = true ∧ (b[i] < 32 ∨ b.utf8DecodeChar? i = none)))
    (hq : ¬(b[i] == 34) = true) : strEnd b i = b.size := by
  rw [strEnd]
  simp only [hi, ↓reduceDIte, hq]
  rcases hf with ⟨hb, he⟩ | ⟨hb, hc | hd⟩
  · simp only [hb, ↓reduceIte]
    repeat' split
    all_goals simp_all
  · simp [hb, hc]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals simp_all

theorem strEnd_raw {b : ByteArray} {i : Nat} {ch : Char} (hi : i < b.size)
    (hq : ¬(b[i] == 34) = true) (hb : ¬(b[i] == 92) = true) (hc : ¬b[i] < 32)
    (hd : b.utf8DecodeChar? i = some ch) : strEnd b i = strEnd b (i + ch.utf8Size) := by
  rw [strEnd]
  simp only [hi, ↓reduceDIte, hq, hb, hc, ↓reduceIte]
  repeat' split
  all_goals simp_all

theorem strCharge_bytes (b : ByteArray) (i : Nat) (buf : Buf) (h : BufInv buf) :
    (strCharge b i buf).bytes ≤ 64 * (strEnd b i - i) + potential buf := by
  fun_induction strCharge b i buf with
  | case1 i buf hi c hq =>
    rw [strEnd_quote hi hq]
    simp only [add_bytes, pair_bytes, box1_bytes]
    omega
  | case2 i buf hi c hq hb ch j he _ grow next hp ih =>
    rw [strEnd_escape hi hq hb he]
    have hu := Char.utf8Size_le_four ch
    have hg := push_bytes h hu
    have hn := push_inv h ch.utf8Size
    rw [hp] at hg hn
    dsimp only at hg hn
    have hr := ih hn
    have he' := escape_some_bytes he
    have hge := strEnd_ge b j he'.2
    simp only [add_bytes]
    omega
  | case3 i buf hi c hq hb he =>
    rw [strEnd_fail hi (.inl ⟨hb, he⟩) hq]
    have := escape_none_bytes he
    omega
  | case4 i buf hi c hq hb hc =>
    rw [strEnd_fail hi (.inr ⟨hb, .inl hc⟩) hq]
    simp
  | case5 i buf hi c hq hb hc ch hd _ grow next hp ih =>
    rw [strEnd_raw hi hq hb hc hd]
    have hu := Char.utf8Size_le_four ch
    have hpos := ch.utf8Size_pos
    have hg := push_bytes h hu
    have hn := push_inv h ch.utf8Size
    rw [hp] at hg hn
    dsimp only at hg hn
    have hr := ih hn
    have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
    have hge := strEnd_ge b (i + ch.utf8Size) hle
    simp only [add_bytes]
    omega
  | case6 i buf hi c hq hb hc hd =>
    rw [strEnd_fail hi (.inr ⟨hb, .inr hd⟩) hq]
    simp
  | case7 => simp

end FvapiProof.Store.CostJson
