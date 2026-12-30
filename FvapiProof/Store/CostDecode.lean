import FvapiProof.Store.CostWalk

/-! E-A40 slice 2a (iv): the decoder's charge is linear in its input, `decodeCharge b ≤
decodeRate.at |b|` (2 objects, 2 others, 72 B per byte + ⟨4, 4, 160⟩): the one premise of
`CostWalk.visitList_le`. Each parsed value pays from the bytes it reads, its post-parse charge
(`post` = duplicate scan + canon) included, and owes at most one object, which the separator or
bracket after it pays; array growth is paid by a potential on the accumulator (`phi`). -/

namespace FvapiProof.Store.CostDecode

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.Cost FvapiProof.Store.CostJson FvapiProof.Store.CostGraph
open FvapiProof.Store.CostBound

/-! ### Literals: two `some`s per matched byte + one -/

theorem literalCharge_cols (b : ByteArray) : ∀ (i : Nat) (cs : List UInt8),
    (literalCharge b i cs).others = 0 ∧
      (literalCharge b i cs).bytes = 16 * (literalCharge b i cs).objects ∧
      (literalCharge b i cs).objects ≤ 2 * min cs.length (b.size - i) + 1
  | i, [] => ⟨rfl, rfl, Nat.le_add_left _ _⟩
  | i, c :: cs => by
    obtain ⟨h₁, h₂, h₃⟩ := literalCharge_cols b (i + 1) cs
    simp only [literalCharge]
    split
    · split
      · simp only [add_objects, add_others, add_bytes, box1_objects, box1_others, box1_bytes,
          List.length_cons]
        refine ⟨by omega, by omega, by omega⟩
      · refine ⟨rfl, rfl, ?_⟩
        show 2 ≤ 2 * min (cs.length + 1) (b.size - i) + 1
        omega
    · exact ⟨rfl, rfl, Nat.le_add_left _ _⟩

/-! ### Digit runs -/

theorem run_digit_le {c : UInt8} (h : 0x30 ≤ c ∧ c ≤ 0x39) : (c - 0x30).toNat ≤ 9 := by
  have h₂ := UInt8.le_iff_toNat_le.mp h.2
  rw [UInt8.toNat_sub_of_le _ _ h.1]
  simp only [UInt8.reduceToNat] at h₂ ⊢
  omega

theorem digitsRead_le (b : ByteArray) (i acc : Nat) : digitsRead b i acc ≤ b.size - i := by
  rw [digitsRead]
  split
  · dsimp only
    split
    · split
      · have := digitsRead_le b (i + 1) (10 * acc + (b[i] - 0x30).toNat)
        omega
      · omega
    · omega
  · omega
termination_by b.size - i

/-- A successful run reads exactly its digits, and its value has at most that many digits. -/
theorem digits_run {b : ByteArray} {i acc n j : Nat} (h : digits b i acc = some (n, j)) :
    i ≤ j ∧ digitsRead b i acc = j - i ∧ n < (acc + 1) * 10 ^ (j - i) := by
  rw [digits] at h
  rw [digitsRead]
  by_cases hin : i < b.size
  · simp only [hin, dite_true] at h ⊢
    by_cases hd : 0x30 ≤ b[i] ∧ b[i] ≤ 0x39
    · simp only [hd] at h
      by_cases hn : 10 * acc + (b[i] - 0x30).toNat ≤ maxInt
      · simp only [hn, ite_true] at h
        obtain ⟨h₁, h₂, h₃⟩ := digits_run h
        have hv := run_digit_le hd
        split
        · refine ⟨by omega, by omega, ?_⟩
          have e : j - i = (j - (i + 1)) + 1 := by omega
          have hm : (10 * acc + (b[i] - 0x30).toNat + 1) * 10 ^ (j - (i + 1)) ≤
              (acc + 1) * 10 * 10 ^ (j - (i + 1)) := Nat.mul_le_mul_right _ (by omega)
          rw [e, Nat.pow_succ, Nat.mul_comm (10 ^ _) 10, ← Nat.mul_assoc]
          exact Nat.lt_of_lt_of_le h₃ hm
        · contradiction
      · simp [hn] at h
    · simp only [hd, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      split
      · contradiction
      · simp
  · simp only [hin, dite_false, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    simp
termination_by b.size - i

/-- A run above `Int`'s small range has at least 10 digits. -/
theorem big_run {n k : Nat} (h : n < (0 + 1) * 10 ^ k) (hn : 2147483647 < n) : 10 ≤ k := by
  rcases Nat.lt_or_ge k 10 with hk | hk
  · have h₁ : 10 ^ k ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : (10 : Nat) ^ 9 = 1000000000 := by decide
    omega
  · exact hk

theorem run_start {b : ByteArray} {s n j : Nat} {e : UInt8} (hb : b[s]? = some e)
    (hr : 0x31 ≤ e ∧ e ≤ 0x39) (hd : digits b s 0 = some (n, j)) : s < j := by
  have hds : FvapiSpec.Json.isDigit e = true := by
    simp only [FvapiSpec.Json.isDigit, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Std.le_trans (by decide : (0x30 : UInt8) ≤ 0x31) hr.1, hr.2⟩
  exact (FvapiProof.Json.digits_run_sound hb hds hd).2.2.1

theorem ofNat_cols (n : Nat) (neg : Bool) :
    (ofNatCharge n + if neg then negCharge n else {}).objects ≤ 2 ∧
      (ofNatCharge n + if neg then negCharge n else {}).others ≤ 7 ∧
      (ofNatCharge n + if neg then negCharge n else {}).bytes ≤ 120 := by
  unfold ofNatCharge negCharge
  repeat' split
  all_goals decide

theorem ofNat_small {n : Nat} (h : n ≤ 2147483647) (neg : Bool) :
    (ofNatCharge n + if neg then negCharge n else {}).objects = 0 ∧
      (ofNatCharge n + if neg then negCharge n else {}).others = 0 ∧
      (ofNatCharge n + if neg then negCharge n else {}).bytes = 0 := by
  unfold ofNatCharge negCharge
  repeat' split
  all_goals first | exact ⟨rfl, rfl, rfl⟩ | omega

/-! ### Strings: per consumed byte ≤ 2 objects + 1 other -/

theorem hex4Charge_go_objects (b : ByteArray) (i k : Nat) :
    (hex4Charge.go b i k).objects ≤ 4 - k := by
  fun_induction hex4Charge.go b i k <;> simp_all <;> omega

theorem hex4Charge_go_others (b : ByteArray) (i k : Nat) :
    (hex4Charge.go b i k).others = 0 := by
  fun_induction hex4Charge.go b i k <;> simp_all

theorem hex4Charge_objects (b : ByteArray) (i : Nat) : (hex4Charge b i).objects ≤ 4 :=
  hex4Charge_go_objects b i 0

theorem hex4Charge_others (b : ByteArray) (i : Nat) : (hex4Charge b i).others = 0 :=
  hex4Charge_go_others b i 0

theorem unicodeEscapeCharge_objects (b : ByteArray) (i : Nat) :
    (unicodeEscapeCharge b i).objects ≤ 11 := by
  have h₁ := hex4Charge_objects b i
  have h₂ := hex4Charge_objects b (i + 6)
  unfold unicodeEscapeCharge
  repeat' split
  all_goals (try simp only [add_objects, pair_objects, box1_objects])
  all_goals omega

theorem unicodeEscapeCharge_others (b : ByteArray) (i : Nat) :
    (unicodeEscapeCharge b i).others ≤ 1 := by
  have h₁ := hex4Charge_others b i
  have h₂ := hex4Charge_others b (i + 6)
  unfold unicodeEscapeCharge
  repeat' split
  all_goals (try simp only [add_others, pair_others, box1_others])
  all_goals omega

theorem escapeCharge_others (b : ByteArray) (k : Nat) : (escapeCharge b k).others ≤ 1 := by
  have := unicodeEscapeCharge_others b (k + 1)
  unfold escapeCharge
  split <;> simp_all

theorem escape_some_objects {b : ByteArray} {k j : Nat} {ch : Char}
    (h : escape b k = some (ch, j)) : (escapeCharge b k).objects ≤ 2 * (j - k) + 2 := by
  have hu := unicodeEscapeCharge_objects b (k + 1)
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
    simp only [heq, add_objects, pair_objects, box1_objects] <;> omega

theorem escape_none_objects {b : ByteArray} {k : Nat} (h : escape b k = none) :
    (escapeCharge b k).objects ≤ 2 * (b.size - k) + 2 := by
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
      have := hex4Charge_objects b (k + 1)
      omega
    · have := hex4_some_le hn
      have := unicodeEscapeCharge_objects b (k + 1)
      omega
  case h_10 =>
    split <;> simp_all
  all_goals simp at h

theorem push_cols (buf : Buf) (u : Nat) :
    (push buf u).1.objects = 0 ∧ (push buf u).1.others ≤ 1 := by
  unfold push
  split
  · exact ⟨rfl, Nat.le_refl _⟩
  · split
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact ⟨rfl, Nat.zero_le _⟩

theorem strCharge_objects (b : ByteArray) (i : Nat) (buf : Buf) :
    (strCharge b i buf).objects ≤ 2 * (strEnd b i - i) := by
  fun_induction strCharge b i buf with
  | case1 i buf hi c hq =>
    rw [strEnd_quote hi hq]
    show 1 + 1 ≤ 2 * (i + 1 - i)
    omega
  | case2 i buf hi c hq hb ch j he _ grow next hp ih =>
    rw [strEnd_escape hi hq hb he]
    have hg := (push_cols buf ch.utf8Size).1
    rw [hp] at hg
    dsimp only at hg
    have he' := escape_some_objects he
    have hj := (escape_some_bytes he).2
    have hge := strEnd_ge b j hj
    have hlt := escape_lt he
    simp only [add_objects]
    omega
  | case3 i buf hi c hq hb he =>
    rw [strEnd_fail hi (.inl ⟨hb, he⟩) hq]
    have := escape_none_objects he
    omega
  | case4 => exact Nat.zero_le _
  | case5 i buf hi c hq hb hc ch hd _ grow next hp ih =>
    rw [strEnd_raw hi hq hb hc hd]
    have hg := (push_cols buf ch.utf8Size).1
    rw [hp] at hg
    dsimp only at hg
    have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
    have hge := strEnd_ge b (i + ch.utf8Size) hle
    simp only [add_objects]
    omega
  | case6 => exact Nat.zero_le _
  | case7 => exact Nat.zero_le _

theorem strCharge_others (b : ByteArray) (i : Nat) (buf : Buf) :
    (strCharge b i buf).others ≤ strEnd b i - i := by
  fun_induction strCharge b i buf with
  | case1 => exact Nat.zero_le _
  | case2 i buf hi c hq hb ch j he _ grow next hp ih =>
    rw [strEnd_escape hi hq hb he]
    have hg := (push_cols buf ch.utf8Size).2
    rw [hp] at hg
    dsimp only at hg
    have he' := escapeCharge_others b (i + 1)
    have hj := (escape_some_bytes he).2
    have hge := strEnd_ge b j hj
    have hlt := escape_lt he
    simp only [add_others]
    omega
  | case3 i buf hi c hq hb he =>
    rw [strEnd_fail hi (.inl ⟨hb, he⟩) hq]
    have := escapeCharge_others b (i + 1)
    omega
  | case4 => exact Nat.zero_le _
  | case5 i buf hi c hq hb hc ch hd _ grow next hp ih =>
    rw [strEnd_raw hi hq hb hc hd]
    have hg := (push_cols buf ch.utf8Size).2
    rw [hp] at hg
    dsimp only at hg
    have hpos := ch.utf8Size_pos
    have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
    have hge := strEnd_ge b (i + ch.utf8Size) hle
    simp only [add_others]
    omega
  | case6 => exact Nat.zero_le _
  | case7 => exact Nat.zero_le _

/-- Where `parseStr` stops: after the closing quote; `b.size` when it fails. -/
def strStop (b : ByteArray) : Option (String × Nat) → Nat
  | some (_, j) => j
  | none => b.size

theorem strEnd_eq (b : ByteArray) (i : Nat) (acc : String) :
    strEnd b i = strStop b (parseStr b i acc) := by
  fun_induction strEnd b i generalizing acc with
  | case1 i hi c hq =>
    rw [FvapiProof.Json.parseStr_step]
    simp only [hi, ↓reduceDIte, show (b[i] == 0x22) = true from hq, ↓reduceIte, strStop]
  | case2 i hi c hq hb ch j he _ ih =>
    rw [ih (acc.push ch), FvapiProof.Json.parseStr_step b i]
    simp only [hi, ↓reduceDIte, show ¬(b[i] == 0x22) = true from hq,
      show (b[i] == 0x5C) = true from hb, he, Bool.false_eq_true, ↓reduceIte]
  | case3 i hi c hq hb he =>
    rw [FvapiProof.Json.parseStr_step]
    simp only [hi, ↓reduceDIte, show ¬(b[i] == 0x22) = true from hq,
      show (b[i] == 0x5C) = true from hb, he, Bool.false_eq_true, ↓reduceIte, strStop]
  | case4 i hi c hq hb hc =>
    rw [FvapiProof.Json.parseStr_step]
    simp only [hi, ↓reduceDIte, show ¬(b[i] == 0x22) = true from hq,
      show ¬(b[i] == 0x5C) = true from hb, show b[i] < 0x20 from hc,
      Bool.false_eq_true, ↓reduceIte, strStop]
  | case5 i hi c hq hb hc ch hd _ ih =>
    rw [ih (acc.push ch), FvapiProof.Json.parseStr_step b i]
    simp only [hi, ↓reduceDIte, show ¬(b[i] == 0x22) = true from hq,
      show ¬(b[i] == 0x5C) = true from hb, show ¬b[i] < 0x20 from hc, hd,
      Bool.false_eq_true, ↓reduceIte]
  | case6 i hi c hq hb hc hd =>
    rw [FvapiProof.Json.parseStr_step]
    simp only [hi, ↓reduceDIte, show ¬(b[i] == 0x22) = true from hq,
      show ¬(b[i] == 0x5C) = true from hb, show ¬b[i] < 0x20 from hc, hd,
      Bool.false_eq_true, ↓reduceIte, strStop]
  | case7 i hi =>
    rw [FvapiProof.Json.parseStr_step]
    simp only [hi, ↓reduceDIte, strStop]

/-! ### Post-parse charge: duplicate scan + canon -/

/-- What `decode` may charge after parsing `v` (`hasDupKey` + `canon`). -/
def post (v : Value) : Charge := dupCharge v + canonCharge v

def postList (xs : List Value) : Charge := dupListCharge xs + canonListCharge xs

/-- A member list's share of its object's post charge: the values' posts + per member the key
cell and one `Prod` for each of the two sorts (the object refunds one `Prod` per sort:
`post_obj`). -/
def memberPost (ms : List (String × Value)) : Charge :=
  dupMembersCharge ms + canonMembersCharge ms + times ms.length ⟨3, 0, 72⟩

theorem dupListCharge_snoc (l : List Value) (w : Value) :
    dupListCharge (l ++ [w]) = dupListCharge l + dupCharge w := by
  induction l with
  | nil =>
    show dupCharge w + ({} : Charge) = ({} : Charge) + dupCharge w
    rw [add_empty', empty_add']
  | cons x l ih =>
    show dupCharge x + dupListCharge (l ++ [w]) = dupCharge x + dupListCharge l + dupCharge w
    rw [ih, add_assoc']

theorem canonListCharge_snoc (l : List Value) (w : Value) :
    canonListCharge (l ++ [w]) = canonListCharge l + canonCharge w := by
  induction l with
  | nil =>
    show canonCharge w + ({} : Charge) = ({} : Charge) + canonCharge w
    rw [add_empty', empty_add']
  | cons x l ih =>
    show canonCharge x + canonListCharge (l ++ [w]) =
      canonCharge x + canonListCharge l + canonCharge w
    rw [ih, add_assoc']

theorem dupMembersCharge_snoc (l : List (String × Value)) (k : String) (w : Value) :
    dupMembersCharge (l ++ [(k, w)]) = dupMembersCharge l + dupCharge w := by
  induction l with
  | nil =>
    show dupCharge w + ({} : Charge) = ({} : Charge) + dupCharge w
    rw [add_empty', empty_add']
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    show dupCharge v' + dupMembersCharge (l ++ [(k, w)]) =
      dupCharge v' + dupMembersCharge l + dupCharge w
    rw [ih, add_assoc']

theorem canonMembersCharge_snoc (l : List (String × Value)) (k : String) (w : Value) :
    canonMembersCharge (l ++ [(k, w)]) = canonMembersCharge l + canonCharge w := by
  induction l with
  | nil =>
    show canonCharge w + ({} : Charge) = ({} : Charge) + canonCharge w
    rw [add_empty', empty_add']
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    show canonCharge v' + canonMembersCharge (l ++ [(k, w)]) =
      canonCharge v' + canonMembersCharge l + canonCharge w
    rw [ih, add_assoc']

theorem postList_snoc (l : List Value) (w : Value) :
    postList (l ++ [w]) = postList l + post w := by
  unfold postList post
  rw [dupListCharge_snoc, canonListCharge_snoc]
  ac_rfl

theorem post_arr (l : List Value) (w : Value) :
    post (.arr (l ++ [w])) = postList l + post w := by
  rw [← postList_snoc]
  cases l with
  | nil => rfl
  | cons x l => rfl

theorem memberPost_snoc (l : List (String × Value)) (k : String) (w : Value) :
    memberPost (l ++ [(k, w)]) = memberPost l + post w + ⟨3, 0, 72⟩ := by
  unfold memberPost post
  rw [dupMembersCharge_snoc, canonMembersCharge_snoc]
  apply charge_ext
  · simp only [add_objects, times_objects, List.length_append, List.length_singleton] <;> omega
  · simp only [add_others, times_others, List.length_append, List.length_singleton] <;> omega
  · simp only [add_bytes, times_bytes, List.length_append, List.length_singleton] <;> omega

theorem post_obj (l : List (String × Value)) (k : String) (w : Value) :
    post (.obj (l ++ [(k, w)])) = memberPost l + post w + cell := by
  have hc : canonCharge (.obj (l ++ [(k, w)])) =
      canonMembersCharge (l ++ [(k, w)]) + sortCharge (l ++ [(k, w)]).length := by
    cases l with
    | nil => rfl
    | cons p l => rfl
  have hd : dupCharge (.obj (l ++ [(k, w)])) = times (l ++ [(k, w)]).length cell +
      sortCharge (l ++ [(k, w)]).length + dupMembersCharge (l ++ [(k, w)]) := rfl
  unfold post memberPost
  rw [hc, hd, dupMembersCharge_snoc, canonMembersCharge_snoc]
  apply charge_ext
  · simp only [add_objects, times_objects, sortCharge, List.length_append,
      List.length_singleton, cell_objects, pair_objects] <;> omega
  · simp only [add_others, times_others, sortCharge, List.length_append,
      List.length_singleton, cell_others, pair_others] <;> omega
  · simp only [add_bytes, times_bytes, sortCharge, List.length_append,
      List.length_singleton, cell_bytes, pair_bytes] <;> omega

theorem post_ge (v : Value) (c₁ c₂ : Bool) :
    (if c₁ then ({} : Charge) else if c₂ then dupCharge v else dupCharge v + canonCharge v) ≤
      post v := by
  split
  · exact empty_le _
  · split
    · exact le_add_right' _ _
    · exact le_rfl' _

/-! ### Accumulators: `lean_array_push` amortized against `phi` -/

/-- An accumulator's potential, in bytes: an own array has 16 B banked per slot filled past half
its capacity, which pays its next doubling. -/
def phi (acc : Acc) : Nat := if acc.own then 16 * (2 * acc.size - acc.cap) else 0

/-- Accumulators of the parse loops: the shared `#[]`, or an own array at least half full. -/
def AccInv (acc : Acc) : Prop :=
  (acc.own = true → acc.size ≤ acc.cap ∧ acc.cap ≤ 2 * acc.size) ∧
    (acc.own = false → acc.size = 0 ∧ acc.cap = 0)

theorem emptyAcc_inv : AccInv emptyAcc := by
  unfold AccInv
  decide

theorem arrayPush_cols {acc : Acc} (h : AccInv acc) :
    (arrayPush acc).1.objects = 0 ∧ (arrayPush acc).1.others ≤ 1 ∧
      (arrayPush acc).1.bytes + phi (arrayPush acc).2 ≤ 40 + phi acc ∧
      (arrayPush acc).2.size = acc.size + 1 ∧ AccInv (arrayPush acc).2 := by
  rcases acc with ⟨size, cap, own⟩
  obtain ⟨h₁, h₂⟩ := h
  cases own with
  | false =>
    have hs0 : size = 0 := (h₂ rfl).1
    have hc0 : cap = 0 := (h₂ rfl).2
    subst hs0 hc0
    unfold AccInv
    decide
  | true =>
    have hs : size ≤ cap := (h₁ rfl).1
    have hc : cap ≤ 2 * size := (h₁ rfl).2
    by_cases hlt : size < cap
    · have e : arrayPush ⟨size, cap, true⟩ = ({}, ⟨size + 1, cap, true⟩) := by
        unfold arrayPush
        simp [hlt]
      rw [e]
      refine ⟨rfl, Nat.zero_le _, ?_, rfl, ?_⟩
      · show 0 + 16 * (2 * (size + 1) - cap) ≤ 40 + 16 * (2 * size - cap)
        omega
      · show (true = true → size + 1 ≤ cap ∧ cap ≤ 2 * (size + 1)) ∧
          (true = false → size + 1 = 0 ∧ cap = 0)
        exact ⟨fun _ => ⟨by omega, by omega⟩, fun h => nomatch h⟩
    · have e : arrayPush ⟨size, cap, true⟩ =
          (arrayObj ((cap + 1) * 2), ⟨size + 1, (cap + 1) * 2, true⟩) := by
        unfold arrayPush
        simp [hlt]
      rw [e]
      refine ⟨rfl, Nat.le_refl _, ?_, rfl, ?_⟩
      · show 24 + 8 * ((cap + 1) * 2) + 16 * (2 * (size + 1) - (cap + 1) * 2) ≤
          40 + 16 * (2 * size - cap)
        omega
      · show (true = true → size + 1 ≤ (cap + 1) * 2 ∧ (cap + 1) * 2 ≤ 2 * (size + 1)) ∧
          (true = false → size + 1 = 0 ∧ (cap + 1) * 2 = 0)
        exact ⟨fun _ => ⟨by omega, by omega⟩, fun h => nomatch h⟩

theorem probe_cols (b : ByteArray) (j : Nat) :
    (probeCharge b j).objects ≤ 1 ∧ (probeCharge b j).objects ≤ b.size - j ∧
      (probeCharge b j).others = 0 ∧
      (probeCharge b j).bytes = 16 * (probeCharge b j).objects := by
  unfold probeCharge
  split
  · exact ⟨Nat.le_refl _, by show 1 ≤ b.size - j; omega, rfl, rfl⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩

/-! ### Coverage: a parse + its post charge within the bytes it reads -/

/-- A value parse from `i` charging `c` (+ its value's post charge) fits the bytes it reads (its
text on success, the rest of the input on failure) at ⟨2, 2, 72⟩ each, owing one object. -/
def Covered (b : ByteArray) (i : Nat) (c : Charge) : Option (Value × Nat) → Prop
  | some (v, j) => c + post v ≤ times (j - i) ⟨2, 2, 72⟩ + ⟨1, 0, 0⟩
  | none => c ≤ times (b.size - i) ⟨2, 2, 72⟩ + ⟨1, 0, 0⟩

/-- An element-loop step from `i`, accumulator `acc` (model) / `arr` (parse): the array's cells
for `acc`'s elements and the posts of `arr`'s elements were paid by their own bytes; the next
element's debt + the closing `]`'s box are prepaid (⟨1, 0, 8⟩). -/
def CoveredE (b : ByteArray) (i : Nat) (acc : Acc) (arr : Array Value) (c : Charge) :
    Option (Value × Nat) → Prop
  | some (v, j) => c + post v ≤ times (j - i) ⟨2, 2, 72⟩ + times acc.size cell +
      ⟨1, 0, 8 + phi acc⟩ + postList arr.toList
  | none => c ≤ times (b.size - i) ⟨2, 2, 72⟩ + times acc.size cell + ⟨1, 0, 8 + phi acc⟩ +
      postList arr.toList

/-- A member-loop step: as `CoveredE`, with the members' share of the object's post charge. -/
def CoveredM (b : ByteArray) (i : Nat) (acc : Acc) (arr : Array (String × Value))
    (c : Charge) : Option (Value × Nat) → Prop
  | some (v, j) => c + post v ≤ times (j - i) ⟨2, 2, 72⟩ + times acc.size cell +
      ⟨0, 0, phi acc⟩ + memberPost arr.toList
  | none => c ≤ times (b.size - i) ⟨2, 2, 72⟩ + times acc.size cell + ⟨0, 0, phi acc⟩ +
      memberPost arr.toList

theorem covered_some {b : ByteArray} {i j : Nat} {c : Charge} {v : Value}
    (h₁ : c.objects + (post v).objects ≤ 2 * (j - i) + 1)
    (h₂ : c.others + (post v).others ≤ 2 * (j - i))
    (h₃ : c.bytes + (post v).bytes ≤ 72 * (j - i)) : Covered b i c (some (v, j)) := by
  show c + post v ≤ times (j - i) ⟨2, 2, 72⟩ + ⟨1, 0, 0⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_objects, times_objects]
    omega
  · simp only [add_others, times_others]
    omega
  · simp only [add_bytes, times_bytes]
    omega

theorem covered_none {b : ByteArray} {i : Nat} {c : Charge}
    (h₁ : c.objects ≤ 2 * (b.size - i) + 1) (h₂ : c.others ≤ 2 * (b.size - i))
    (h₃ : c.bytes ≤ 72 * (b.size - i)) : Covered b i c none := by
  show c ≤ times (b.size - i) ⟨2, 2, 72⟩ + ⟨1, 0, 0⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_objects, times_objects]
    omega
  · simp only [add_others, times_others]
    omega
  · simp only [add_bytes, times_bytes]
    omega

theorem covered_some_cols {b : ByteArray} {i j : Nat} {c : Charge} {v : Value}
    (h : Covered b i c (some (v, j))) :
    c.objects + (post v).objects ≤ 2 * (j - i) + 1 ∧
      c.others + (post v).others ≤ 2 * (j - i) ∧
      c.bytes + (post v).bytes ≤ 72 * (j - i) := by
  obtain ⟨h₁, h₂, h₃⟩ := (h : c + post v ≤ times (j - i) ⟨2, 2, 72⟩ + ⟨1, 0, 0⟩)
  simp only [add_objects, add_others, add_bytes, times_objects, times_others, times_bytes]
    at h₁ h₂ h₃
  omega

theorem covered_none_cols {b : ByteArray} {i : Nat} {c : Charge} (h : Covered b i c none) :
    c.objects ≤ 2 * (b.size - i) + 1 ∧ c.others ≤ 2 * (b.size - i) ∧
      c.bytes ≤ 72 * (b.size - i) := by
  obtain ⟨h₁, h₂, h₃⟩ := (h : c ≤ times (b.size - i) ⟨2, 2, 72⟩ + ⟨1, 0, 0⟩)
  simp only [add_objects, add_others, add_bytes, times_objects, times_others, times_bytes]
    at h₁ h₂ h₃
  omega

theorem coveredE_some {b : ByteArray} {i j : Nat} {acc : Acc} {arr : Array Value} {c : Charge}
    {v : Value}
    (h₁ : c.objects + (post v).objects ≤
      2 * (j - i) + acc.size + 1 + (postList arr.toList).objects)
    (h₂ : c.others + (post v).others ≤ 2 * (j - i) + (postList arr.toList).others)
    (h₃ : c.bytes + (post v).bytes ≤
      72 * (j - i) + 24 * acc.size + 8 + phi acc + (postList arr.toList).bytes) :
    CoveredE b i acc arr c (some (v, j)) := by
  show c + post v ≤ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_objects, times_objects, cell_objects]
    omega
  · simp only [add_others, times_others, cell_others]
    omega
  · simp only [add_bytes, times_bytes, cell_bytes]
    omega

theorem coveredE_none {b : ByteArray} {i : Nat} {acc : Acc} {arr : Array Value} {c : Charge}
    (h₁ : c.objects ≤ 2 * (b.size - i) + acc.size + 1 + (postList arr.toList).objects)
    (h₂ : c.others ≤ 2 * (b.size - i) + (postList arr.toList).others)
    (h₃ : c.bytes ≤
      72 * (b.size - i) + 24 * acc.size + 8 + phi acc + (postList arr.toList).bytes) :
    CoveredE b i acc arr c none := by
  show c ≤ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_objects, times_objects, cell_objects]
    omega
  · simp only [add_others, times_others, cell_others]
    omega
  · simp only [add_bytes, times_bytes, cell_bytes]
    omega

theorem coveredE_some_cols {b : ByteArray} {i j : Nat} {acc : Acc} {arr : Array Value}
    {c : Charge} {v : Value} (h : CoveredE b i acc arr c (some (v, j))) :
    c.objects + (post v).objects ≤ 2 * (j - i) + acc.size + 1 + (postList arr.toList).objects ∧
      c.others + (post v).others ≤ 2 * (j - i) + (postList arr.toList).others ∧
      c.bytes + (post v).bytes ≤
        72 * (j - i) + 24 * acc.size + 8 + phi acc + (postList arr.toList).bytes := by
  obtain ⟨h₁, h₂, h₃⟩ := (h : c + post v ≤ times (j - i) ⟨2, 2, 72⟩ + times acc.size cell +
    ⟨1, 0, 8 + phi acc⟩ + postList arr.toList)
  simp only [add_objects, add_others, add_bytes, times_objects, times_others, times_bytes,
    cell_objects, cell_others, cell_bytes] at h₁ h₂ h₃
  omega

theorem coveredE_none_cols {b : ByteArray} {i : Nat} {acc : Acc} {arr : Array Value}
    {c : Charge} (h : CoveredE b i acc arr c none) :
    c.objects ≤ 2 * (b.size - i) + acc.size + 1 + (postList arr.toList).objects ∧
      c.others ≤ 2 * (b.size - i) + (postList arr.toList).others ∧
      c.bytes ≤ 72 * (b.size - i) + 24 * acc.size + 8 + phi acc +
        (postList arr.toList).bytes := by
  obtain ⟨h₁, h₂, h₃⟩ := (h : c ≤ times (b.size - i) ⟨2, 2, 72⟩ + times acc.size cell +
    ⟨1, 0, 8 + phi acc⟩ + postList arr.toList)
  simp only [add_objects, add_others, add_bytes, times_objects, times_others, times_bytes,
    cell_objects, cell_others, cell_bytes] at h₁ h₂ h₃
  omega

theorem coveredM_some {b : ByteArray} {i j : Nat} {acc : Acc} {arr : Array (String × Value)}
    {c : Charge} {v : Value}
    (h₁ : c.objects + (post v).objects ≤
      2 * (j - i) + acc.size + (memberPost arr.toList).objects)
    (h₂ : c.others + (post v).others ≤ 2 * (j - i) + (memberPost arr.toList).others)
    (h₃ : c.bytes + (post v).bytes ≤
      72 * (j - i) + 24 * acc.size + phi acc + (memberPost arr.toList).bytes) :
    CoveredM b i acc arr c (some (v, j)) := by
  show c + post v ≤ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_objects, times_objects, cell_objects]
    omega
  · simp only [add_others, times_others, cell_others]
    omega
  · simp only [add_bytes, times_bytes, cell_bytes]
    omega

theorem coveredM_none {b : ByteArray} {i : Nat} {acc : Acc} {arr : Array (String × Value)}
    {c : Charge}
    (h₁ : c.objects ≤ 2 * (b.size - i) + acc.size + (memberPost arr.toList).objects)
    (h₂ : c.others ≤ 2 * (b.size - i) + (memberPost arr.toList).others)
    (h₃ : c.bytes ≤ 72 * (b.size - i) + 24 * acc.size + phi acc +
      (memberPost arr.toList).bytes) :
    CoveredM b i acc arr c none := by
  show c ≤ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_objects, times_objects, cell_objects]
    omega
  · simp only [add_others, times_others, cell_others]
    omega
  · simp only [add_bytes, times_bytes, cell_bytes]
    omega

theorem coveredM_some_cols {b : ByteArray} {i j : Nat} {acc : Acc}
    {arr : Array (String × Value)} {c : Charge} {v : Value}
    (h : CoveredM b i acc arr c (some (v, j))) :
    c.objects + (post v).objects ≤ 2 * (j - i) + acc.size + (memberPost arr.toList).objects ∧
      c.others + (post v).others ≤ 2 * (j - i) + (memberPost arr.toList).others ∧
      c.bytes + (post v).bytes ≤
        72 * (j - i) + 24 * acc.size + phi acc + (memberPost arr.toList).bytes := by
  obtain ⟨h₁, h₂, h₃⟩ := (h : c + post v ≤ times (j - i) ⟨2, 2, 72⟩ + times acc.size cell +
    ⟨0, 0, phi acc⟩ + memberPost arr.toList)
  simp only [add_objects, add_others, add_bytes, times_objects, times_others, times_bytes,
    cell_objects, cell_others, cell_bytes] at h₁ h₂ h₃
  omega

theorem coveredM_none_cols {b : ByteArray} {i : Nat} {acc : Acc}
    {arr : Array (String × Value)} {c : Charge} (h : CoveredM b i acc arr c none) :
    c.objects ≤ 2 * (b.size - i) + acc.size + (memberPost arr.toList).objects ∧
      c.others ≤ 2 * (b.size - i) + (memberPost arr.toList).others ∧
      c.bytes ≤ 72 * (b.size - i) + 24 * acc.size + phi acc +
        (memberPost arr.toList).bytes := by
  obtain ⟨h₁, h₂, h₃⟩ := (h : c ≤ times (b.size - i) ⟨2, 2, 72⟩ + times acc.size cell +
    ⟨0, 0, phi acc⟩ + memberPost arr.toList)
  simp only [add_objects, add_others, add_bytes, times_objects, times_others, times_bytes,
    cell_objects, cell_others, cell_bytes] at h₁ h₂ h₃
  omega

/-! ### Scalars -/

theorem lit_covered {b : ByteArray} {i : Nat} {c : UInt8} (hb : b[i]? = some c)
    (lit : List UInt8) (extra : Charge) (f : Nat → Value × Nat) (v : Value)
    (hf : ∀ j, f j = (v, j))
    (hv : (post v).objects = 0 ∧ (post v).others = 0 ∧ (post v).bytes = 0)
    (hx : extra.objects ≤ 2 ∧ extra.others = 0 ∧ extra.bytes ≤ 40) :
    Covered b i (literalCharge b (i + 1) lit +
        if (Fvapi.Json.literal b (i + 1) lit).isSome then extra else {})
      ((Fvapi.Json.literal b (i + 1) lit).map f) := by
  have hi := FvapiProof.Json.index_lt_of_some hb
  obtain ⟨l₁, l₂, l₃⟩ := literalCharge_cols b (i + 1) lit
  cases hl : Fvapi.Json.literal b (i + 1) lit with
  | none =>
    refine covered_none ?_ ?_ ?_
    · show (literalCharge b (i + 1) lit).objects + 0 ≤ 2 * (b.size - i) + 1
      omega
    · show (literalCharge b (i + 1) lit).others + 0 ≤ 2 * (b.size - i)
      omega
    · show (literalCharge b (i + 1) lit).bytes + 0 ≤ 72 * (b.size - i)
      omega
  | some j =>
    have hj := (FvapiProof.Json.literal_sound hl).2
    rw [show Option.map f (some j) = some (v, j) from congrArg some (hf j)]
    refine covered_some ?_ ?_ ?_
    · show (literalCharge b (i + 1) lit).objects + extra.objects + (post v).objects ≤
        2 * (j - i) + 1
      omega
    · show (literalCharge b (i + 1) lit).others + extra.others + (post v).others ≤ 2 * (j - i)
      omega
    · show (literalCharge b (i + 1) lit).bytes + extra.bytes + (post v).bytes ≤ 72 * (j - i)
      omega

theorem str_covered {b : ByteArray} {i : Nat} (hb : b[i]? = some 0x22)
    (f : String × Nat → Value × Nat) (hf : ∀ s j, f (s, j) = (.str s, j)) :
    Covered b i (strCharge b (i + 1) emptyBuf +
        if (parseStr b (i + 1) "").isSome then box1 else {})
      ((parseStr b (i + 1) "").map f) := by
  have hi := FvapiProof.Json.index_lt_of_some hb
  have ko := strCharge_objects b (i + 1) emptyBuf
  have kt := strCharge_others b (i + 1) emptyBuf
  have ky := strCharge_bytes b (i + 1) emptyBuf (fun h => nomatch h)
  have kpot : potential emptyBuf = 22 := rfl
  have hend := strEnd_eq b (i + 1) ""
  cases hs : parseStr b (i + 1) "" with
  | none =>
    rw [hs] at hend
    have hend' : strEnd b (i + 1) = b.size := hend
    refine covered_none ?_ ?_ ?_
    · show (strCharge b (i + 1) emptyBuf).objects + 0 ≤ 2 * (b.size - i) + 1
      omega
    · show (strCharge b (i + 1) emptyBuf).others + 0 ≤ 2 * (b.size - i)
      omega
    · show (strCharge b (i + 1) emptyBuf).bytes + 0 ≤ 72 * (b.size - i)
      omega
  | some p =>
    obtain ⟨s, j⟩ := p
    rw [hs] at hend
    have hend' : strEnd b (i + 1) = j := hend
    obtain ⟨_, -, -, hij, -⟩ := FvapiProof.Json.parseStr_sound hs
    rw [show Option.map f (some (s, j)) = some (.str s, j) from congrArg some (hf s j)]
    refine covered_some ?_ ?_ ?_
    · show (strCharge b (i + 1) emptyBuf).objects + 1 + (0 + 0) ≤ 2 * (j - i) + 1
      omega
    · show (strCharge b (i + 1) emptyBuf).others + 0 + (0 + 0) ≤ 2 * (j - i)
      omega
    · show (strCharge b (i + 1) emptyBuf).bytes + 16 + (0 + 0) ≤ 72 * (j - i)
      omega

/-- A failed digit run: `maxInt` literals for the digits read, nothing else. -/
theorem run_none_covered {b : ByteArray} {i s : Nat} (his : i ≤ s) (neg : Bool)
    (hd : digits b s 0 = none) (t : Bool) (ht : t = false) (res : Option (Value × Nat))
    (hres : res = none) :
    Covered b i (digitsCharge b s 0 + runIntCharge b s neg + if t then box1 else {}) res := by
  subst ht hres
  have hr := digitsRead_le b s 0
  unfold digitsCharge runIntCharge
  rw [hd]
  refine covered_none ?_ ?_ ?_
  · show digitsRead b s 0 * 0 + 0 + 0 + 0 ≤ 2 * (b.size - i) + 1
    omega
  · show digitsRead b s 0 * 1 + 0 + 0 + 0 ≤ 2 * (b.size - i)
    omega
  · show digitsRead b s 0 * 16 + 0 + 0 + 0 ≤ 72 * (b.size - i)
    omega

/-- A digit run from `s ≥ i` parsed to `(n, j)` + the value's `some`; past 2^31 − 1 the value
has ≥ 10 digits, which pay for its GMP integer. -/
theorem run_covered {b : ByteArray} {i s n j : Nat} (his : i ≤ s) (neg : Bool)
    (hd : digits b s 0 = some (n, j)) (hsj : s < j) (t : Bool) (ht : t = true)
    (res : Option (Value × Nat)) (x : Int) (hres : res = some (.int x, j)) :
    Covered b i (digitsCharge b s 0 + runIntCharge b s neg + if t then box1 else {}) res := by
  subst ht hres
  obtain ⟨-, hread, hmag⟩ := digits_run hd
  obtain ⟨o₁, o₂, o₃⟩ := ofNat_cols n neg
  unfold digitsCharge runIntCharge
  rw [hd]
  rcases Nat.lt_or_ge 2147483647 n with hbig | hsmall
  · have h10 := big_run hmag hbig
    refine covered_some ?_ ?_ ?_
    · show digitsRead b s 0 * 0 + (1 + 1) +
        (ofNatCharge n + if neg then negCharge n else {}).objects + 1 + (0 + 0) ≤
          2 * (j - i) + 1
      omega
    · show digitsRead b s 0 * 1 + (0 + 0) +
        (ofNatCharge n + if neg then negCharge n else {}).others + 0 + (0 + 0) ≤ 2 * (j - i)
      omega
    · show digitsRead b s 0 * 16 + (24 + 16) +
        (ofNatCharge n + if neg then negCharge n else {}).bytes + 16 + (0 + 0) ≤ 72 * (j - i)
      omega
  · obtain ⟨z₁, z₂, z₃⟩ := ofNat_small hsmall neg
    refine covered_some ?_ ?_ ?_
    · show digitsRead b s 0 * 0 + (1 + 1) +
        (ofNatCharge n + if neg then negCharge n else {}).objects + 1 + (0 + 0) ≤
          2 * (j - i) + 1
      omega
    · show digitsRead b s 0 * 1 + (0 + 0) +
        (ofNatCharge n + if neg then negCharge n else {}).others + 0 + (0 + 0) ≤ 2 * (j - i)
      omega
    · show digitsRead b s 0 * 16 + (24 + 16) +
        (ofNatCharge n + if neg then negCharge n else {}).bytes + 16 + (0 + 0) ≤ 72 * (j - i)
      omega

theorem intCharge_pos {b : ByteArray} {i : Nat} {d : UInt8} (hb : b[i]? = some d)
    (hl : 0x31 ≤ d) (hh : d ≤ 0x39) :
    intCharge b i = digitsCharge b i 0 + runIntCharge b i false := by
  unfold intCharge
  split
  · rename_i he
    have he' : d = 0x30 := Option.some.inj (hb.symm.trans he)
    subst d
    simp at hl
  · rename_i he
    have he' : d = 0x2D := Option.some.inj (hb.symm.trans he)
    subst d
    simp at hl
  · rename_i d' _ _ he
    have he' : d' = d := Option.some.inj (he.symm.trans hb)
    subst d'
    simp [hl, hh]
  · rename_i he
    simp [hb] at he

theorem int_other {b : ByteArray} {i : Nat} {d : UInt8} (hb : b[i]? = some d)
    (h0 : ¬d = 0x30) (hm : ¬d = 0x2D) (hr : ¬(0x31 ≤ d ∧ d ≤ 0x39)) :
    intCharge b i = {} ∧ parseInt b i = none := by
  constructor
  · unfold intCharge
    split
    · rename_i he
      exact absurd (Option.some.inj (hb.symm.trans he)) h0
    · rename_i he
      exact absurd (Option.some.inj (hb.symm.trans he)) hm
    · rename_i d' _ _ he
      have he' : d' = d := Option.some.inj (he.symm.trans hb)
      subst d'
      split
      · contradiction
      · rfl
    · rename_i he
      simp [hb] at he
  · unfold parseInt
    split
    · rename_i he
      exact absurd (Option.some.inj (hb.symm.trans he)) h0
    · rename_i he
      exact absurd (Option.some.inj (hb.symm.trans he)) hm
    · rename_i d' _ _ he
      have he' : d' = d := Option.some.inj (he.symm.trans hb)
      subst d'
      split
      · contradiction
      · rfl
    · rename_i he
      simp [hb] at he

theorem int_covered (b : ByteArray) (i : Nat) (f : Int × Nat → Value × Nat)
    (hf : ∀ n j, f (n, j) = (.int n, j)) :
    Covered b i (intCharge b i + if (parseInt b i).isSome then box1 else {})
      ((parseInt b i).map f) := by
  rcases hb : b[i]? with _ | d
  · have e₁ : intCharge b i = {} := by simp only [intCharge, hb]
    have e₂ : parseInt b i = none := by simp only [parseInt, hb]
    rw [e₁, e₂]
    exact covered_none (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  by_cases h0 : d = 0x30
  · subst h0
    have e₁ : intCharge b i = pair + box1 := by simp only [intCharge, hb]
    have e₂ : parseInt b i = some (0, i + 1) := by simp only [parseInt, hb]
    rw [e₁, e₂, show Option.map f (some (0, i + 1)) = some (.int 0, i + 1) from
      congrArg some (hf 0 (i + 1))]
    refine covered_some ?_ ?_ ?_
    · show 1 + 1 + 1 + (0 + 0) ≤ 2 * (i + 1 - i) + 1
      omega
    · show 0 + 0 + 0 + (0 + 0) ≤ 2 * (i + 1 - i)
      omega
    · show 24 + 16 + 16 + (0 + 0) ≤ 72 * (i + 1 - i)
      omega
  by_cases hm : d = 0x2D
  · subst hm
    rcases hb1 : b[i + 1]? with _ | e
    · have e₁ : intCharge b i = {} := by simp only [intCharge, hb, hb1]
      have e₂ : parseInt b i = none := by simp only [parseInt, hb, hb1]
      rw [e₁, e₂]
      exact covered_none (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    by_cases hr : 0x31 ≤ e ∧ e ≤ 0x39
    · have e₁ : intCharge b i = digitsCharge b (i + 1) 0 + runIntCharge b (i + 1) true := by
        simp only [intCharge, hb, hb1]
        split
        · rfl
        · contradiction
      rw [e₁]
      rcases hd : digits b (i + 1) 0 with _ | ⟨n, j⟩
      · have e₂ : parseInt b i = none := by
          simp only [parseInt, hb, hb1, hd, Option.map]
          split <;> rfl
        rw [e₂]
        exact run_none_covered (Nat.le_succ i) true hd _ rfl _ rfl
      · have e₂ : parseInt b i = some (-(n : Int), j) := by
          simp only [parseInt, hb, hb1, hd, Option.map]
          split
          · rfl
          · contradiction
        rw [e₂]
        exact run_covered (Nat.le_succ i) true hd (run_start hb1 hr hd) _ rfl _ _
          (congrArg some (hf _ _))
    · have e₁ : intCharge b i = {} := by
        simp only [intCharge, hb, hb1]
        split
        · contradiction
        · rfl
      have e₂ : parseInt b i = none := by
        simp only [parseInt, hb, hb1]
        split
        · contradiction
        · rfl
      rw [e₁, e₂]
      exact covered_none (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  by_cases hr : 0x31 ≤ d ∧ d ≤ 0x39
  · rw [intCharge_pos hb hr.1 hr.2, FvapiProof.Json.parseInt_positive hb hr.1 hr.2]
    rcases hd : digits b i 0 with _ | ⟨n, j⟩
    · exact run_none_covered (Nat.le_refl i) false hd _ rfl _ rfl
    · exact run_covered (Nat.le_refl i) false hd (run_start hb hr hd) _ rfl _ _
        (congrArg some (hf _ _))
  · obtain ⟨e₁, e₂⟩ := int_other hb h0 hm hr
    rw [e₁, e₂]
    exact covered_none (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

/-! ### Containers -/

theorem valueCharge_other {b : ByteArray} {fuel i : Nat} {c : UInt8} (hb : b[i]? = some c)
    (h₁ : ¬c = 0x6E) (h₂ : ¬c = 0x74) (h₃ : ¬c = 0x66) (h₄ : ¬c = 0x22) (h₅ : ¬c = 0x5B)
    (h₆ : ¬c = 0x7B) :
    valueCharge b (fuel + 1) i = intCharge b i + if (parseInt b i).isSome then box1 else {} := by
  rw [valueCharge]
  split <;> simp_all

theorem elems_other {b : ByteArray} {fuel i j : Nat} {acc : Acc} {arr : Array Value}
    {w : Value} (hp : parseValue b fuel i = some (w, j)) (h₁ : ¬b[skipWs b j]? = some 0x2C)
    (h₂ : ¬b[skipWs b j]? = some 0x5D) :
    elemsCharge b (fuel + 1) i acc = valueCharge b fuel i + {} ∧
      parseElems b (fuel + 1) i arr = none := by
  constructor
  · simp only [elemsCharge, hp]
  · simp only [parseElems, hp]

theorem members_other {b : ByteArray} {fuel i j m : Nat} {acc : Acc}
    {arr : Array (String × Value)} {key : String} {w : Value}
    (hq : ¬(b[i]? != some 0x22) = true) (hs : parseStr b (i + 1) "" = some (key, j))
    (hc : ¬(b[skipWs b j]? != some 0x3A) = true)
    (hp : parseValue b fuel (skipWs b (skipWs b j + 1)) = some (w, m))
    (h₁ : ¬b[skipWs b m]? = some 0x2C) (h₂ : ¬b[skipWs b m]? = some 0x7D) :
    membersCharge b (fuel + 1) i acc = probeCharge b i + (strCharge b (i + 1) emptyBuf +
      (valueCharge b fuel (skipWs b (skipWs b j + 1)) + {})) ∧
      parseMembers b (fuel + 1) i arr = none := by
  constructor
  · simp only [membersCharge, hq, hs, hc, hp, Bool.false_eq_true, ↓reduceIte]
  · simp only [parseMembers, hq, hs, hc, hp, Bool.false_eq_true, ↓reduceIte]

theorem arr_covered {b : ByteArray} {fuel i : Nat} (hb : b[i]? = some 0x5B)
    (ih : CoveredE b (skipWs b (i + 1)) emptyAcc #[]
      (elemsCharge b fuel (skipWs b (i + 1)) emptyAcc)
      (parseElems b fuel (skipWs b (i + 1)) #[])) :
    Covered b i (probeCharge b (skipWs b (i + 1)) +
        if b[skipWs b (i + 1)]? == some 0x5D then pair + box1
        else elemsCharge b fuel (skipWs b (i + 1)) emptyAcc)
      (if b[skipWs b (i + 1)]? == some 0x5D then some (.arr [], skipWs b (i + 1) + 1)
        else parseElems b fuel (skipWs b (i + 1)) #[]) := by
  have hi := FvapiProof.Json.index_lt_of_some hb
  have hg := FvapiProof.Json.skipWs_ge b (i + 1)
  have hl : skipWs b (i + 1) ≤ b.size := FvapiProof.Json.skipWs_le (by omega)
  obtain ⟨p₁, -, p₃, p₄⟩ := probe_cols b (skipWs b (i + 1))
  generalize skipWs b (i + 1) = j at hg hl ih p₁ p₃ p₄ ⊢
  by_cases hc : (b[j]? == some 0x5D) = true
  · simp only [hc, ↓reduceIte]
    refine covered_some ?_ ?_ ?_
    · show (probeCharge b j).objects + (1 + 1) + (0 + 1) ≤ 2 * (j + 1 - i) + 1
      omega
    · show (probeCharge b j).others + (0 + 0) + (0 + 0) ≤ 2 * (j + 1 - i)
      omega
    · show (probeCharge b j).bytes + (24 + 16) + (0 + 16) ≤ 72 * (j + 1 - i)
      omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rcases hr : parseElems b fuel j #[] with _ | ⟨v, k⟩
    · rw [hr] at ih
      obtain ⟨h₁, h₂, h₃⟩ := coveredE_none_cols ih
      have h₁' : (elemsCharge b fuel j emptyAcc).objects ≤ 2 * (b.size - j) + 0 + 1 + 0 := h₁
      have h₂' : (elemsCharge b fuel j emptyAcc).others ≤ 2 * (b.size - j) + 0 := h₂
      have h₃' : (elemsCharge b fuel j emptyAcc).bytes ≤
          72 * (b.size - j) + 24 * 0 + 8 + 0 + 0 := h₃
      refine covered_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega
    · rw [hr] at ih
      obtain ⟨_, -, -, hk, -⟩ := FvapiProof.Json.parseElems_sound hr
      obtain ⟨h₁, h₂, h₃⟩ := coveredE_some_cols ih
      have h₁' : (elemsCharge b fuel j emptyAcc).objects + (post v).objects ≤
          2 * (k - j) + 0 + 1 + 0 := h₁
      have h₂' : (elemsCharge b fuel j emptyAcc).others + (post v).others ≤
          2 * (k - j) + 0 := h₂
      have h₃' : (elemsCharge b fuel j emptyAcc).bytes + (post v).bytes ≤
          72 * (k - j) + 24 * 0 + 8 + 0 + 0 := h₃
      refine covered_some ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega

theorem obj_covered {b : ByteArray} {fuel i : Nat} (hb : b[i]? = some 0x7B)
    (ih : CoveredM b (skipWs b (i + 1)) emptyAcc #[]
      (membersCharge b fuel (skipWs b (i + 1)) emptyAcc)
      (parseMembers b fuel (skipWs b (i + 1)) #[])) :
    Covered b i (probeCharge b (skipWs b (i + 1)) +
        if b[skipWs b (i + 1)]? == some 0x7D then pair + box1
        else membersCharge b fuel (skipWs b (i + 1)) emptyAcc)
      (if b[skipWs b (i + 1)]? == some 0x7D then some (.obj [], skipWs b (i + 1) + 1)
        else parseMembers b fuel (skipWs b (i + 1)) #[]) := by
  have hi := FvapiProof.Json.index_lt_of_some hb
  have hg := FvapiProof.Json.skipWs_ge b (i + 1)
  have hl : skipWs b (i + 1) ≤ b.size := FvapiProof.Json.skipWs_le (by omega)
  obtain ⟨p₁, -, p₃, p₄⟩ := probe_cols b (skipWs b (i + 1))
  generalize skipWs b (i + 1) = j at hg hl ih p₁ p₃ p₄ ⊢
  by_cases hc : (b[j]? == some 0x7D) = true
  · simp only [hc, ↓reduceIte]
    refine covered_some ?_ ?_ ?_
    · show (probeCharge b j).objects + (1 + 1) + 1 ≤ 2 * (j + 1 - i) + 1
      omega
    · show (probeCharge b j).others + (0 + 0) + 0 ≤ 2 * (j + 1 - i)
      omega
    · show (probeCharge b j).bytes + (24 + 16) + 16 ≤ 72 * (j + 1 - i)
      omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rcases hr : parseMembers b fuel j #[] with _ | ⟨v, k⟩
    · rw [hr] at ih
      obtain ⟨h₁, h₂, h₃⟩ := coveredM_none_cols ih
      have h₁' : (membersCharge b fuel j emptyAcc).objects ≤ 2 * (b.size - j) + 0 + 0 := h₁
      have h₂' : (membersCharge b fuel j emptyAcc).others ≤ 2 * (b.size - j) + 0 := h₂
      have h₃' : (membersCharge b fuel j emptyAcc).bytes ≤
          72 * (b.size - j) + 24 * 0 + 0 + 0 := h₃
      refine covered_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega
    · rw [hr] at ih
      obtain ⟨_, -, -, hk, -⟩ := FvapiProof.Json.parseMembers_sound hr
      obtain ⟨h₁, h₂, h₃⟩ := coveredM_some_cols ih
      have h₁' : (membersCharge b fuel j emptyAcc).objects + (post v).objects ≤
          2 * (k - j) + 0 + 0 := h₁
      have h₂' : (membersCharge b fuel j emptyAcc).others + (post v).others ≤
          2 * (k - j) + 0 := h₂
      have h₃' : (membersCharge b fuel j emptyAcc).bytes + (post v).bytes ≤
          72 * (k - j) + 24 * 0 + 0 + 0 := h₃
      refine covered_some ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega

/-! ### The parse loops -/

mutual
theorem value_covered (b : ByteArray) (fuel i : Nat) :
    Covered b i (valueCharge b fuel i) (parseValue b fuel i) := by
  match fuel with
  | 0 =>
    simp only [valueCharge, parseValue]
    exact covered_none (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  | fuel + 1 =>
    rcases hb : b[i]? with _ | c
    · simp only [valueCharge, parseValue, hb]
      exact covered_none (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    by_cases h₁ : c = 0x6E
    · subst h₁
      simp only [valueCharge, parseValue, hb]
      exact lit_covered hb _ pair _ .null (fun _ => rfl) ⟨rfl, rfl, rfl⟩
        ⟨by decide, rfl, by decide⟩
    by_cases h₂ : c = 0x74
    · subst h₂
      simp only [valueCharge, parseValue, hb]
      exact lit_covered hb _ (boolCtor + pair) _ (.bool true) (fun _ => rfl) ⟨rfl, rfl, rfl⟩
        ⟨by decide, rfl, by decide⟩
    by_cases h₃ : c = 0x66
    · subst h₃
      simp only [valueCharge, parseValue, hb]
      exact lit_covered hb _ (boolCtor + pair) _ (.bool false) (fun _ => rfl) ⟨rfl, rfl, rfl⟩
        ⟨by decide, rfl, by decide⟩
    by_cases h₄ : c = 0x22
    · subst h₄
      simp only [valueCharge, parseValue, hb]
      exact str_covered hb _ (fun _ _ => rfl)
    by_cases h₅ : c = 0x5B
    · subst h₅
      simp only [valueCharge, parseValue, hb]
      exact arr_covered hb (elems_covered b fuel _ emptyAcc #[] emptyAcc_inv rfl)
    by_cases h₆ : c = 0x7B
    · subst h₆
      simp only [valueCharge, parseValue, hb]
      exact obj_covered hb (members_covered b fuel _ emptyAcc #[] emptyAcc_inv rfl)
    rw [valueCharge_other hb h₁ h₂ h₃ h₄ h₅ h₆]
    simp only [parseValue, hb]
    refine int_covered b i _ ?_
    intro n j
    rfl
termination_by fuel

theorem elems_covered (b : ByteArray) (fuel i : Nat) (acc : Acc) (arr : Array Value)
    (hacc : AccInv acc) (hsize : acc.size = arr.size) :
    CoveredE b i acc arr (elemsCharge b fuel i acc) (parseElems b fuel i arr) := by
  match fuel with
  | 0 =>
    simp only [elemsCharge, parseElems]
    exact coveredE_none (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  | fuel + 1 =>
    have hv := value_covered b fuel i
    rcases hp : parseValue b fuel i with _ | ⟨w, j⟩
    · rw [hp] at hv
      obtain ⟨v₁, v₂, v₃⟩ := covered_none_cols hv
      simp only [elemsCharge, parseElems, hp]
      refine coveredE_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega
    rw [hp] at hv
    obtain ⟨v₁, v₂, v₃⟩ := covered_some_cols hv
    obtain ⟨-, hij, hjs⟩ := FvapiProof.Json.parseValue_sound hp
    have hk := FvapiProof.Json.skipWs_ge b j
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := arrayPush_cols hacc
    by_cases hc : b[skipWs b j]? = some 0x2C
    · have hks := FvapiProof.Json.index_lt_of_some hc
      have hs := FvapiProof.Json.skipWs_ge b (skipWs b j + 1)
      have hsl : skipWs b (skipWs b j + 1) ≤ b.size := FvapiProof.Json.skipWs_le (by omega)
      have ih := elems_covered b fuel (skipWs b (skipWs b j + 1)) (arrayPush acc).2
        (arr.push w) g₅ (by rw [g₄, hsize, Array.size_push])
      have hpl : postList (arr.push w).toList = postList arr.toList + post w := by
        rw [Array.toList_push, postList_snoc]
      have l₁ : (postList (arr.push w).toList).objects =
          (postList arr.toList).objects + (post w).objects := congrArg Charge.objects hpl
      have l₂ : (postList (arr.push w).toList).others =
          (postList arr.toList).others + (post w).others := congrArg Charge.others hpl
      have l₃ : (postList (arr.push w).toList).bytes =
          (postList arr.toList).bytes + (post w).bytes := congrArg Charge.bytes hpl
      simp only [elemsCharge, parseElems, hp, hc]
      rcases hr : parseElems b fuel (skipWs b (skipWs b j + 1)) (arr.push w) with _ | ⟨v, k⟩
      · rw [hr] at ih
        obtain ⟨h₁, h₂, h₃⟩ := coveredE_none_cols ih
        refine coveredE_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;>
          omega
      · rw [hr] at ih
        obtain ⟨h₁, h₂, h₃⟩ := coveredE_some_cols ih
        obtain ⟨_, -, -, hsk, -⟩ := FvapiProof.Json.parseElems_sound hr
        refine coveredE_some ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;>
          omega
    by_cases hc' : b[skipWs b j]? = some 0x5D
    · have hks := FvapiProof.Json.index_lt_of_some hc'
      have hpa : post (.arr (arr.push w).toList) = postList arr.toList + post w := by
        rw [Array.toList_push, post_arr]
      have a₁ : (post (.arr (arr.push w).toList)).objects =
          (postList arr.toList).objects + (post w).objects := congrArg Charge.objects hpa
      have a₂ : (post (.arr (arr.push w).toList)).others =
          (postList arr.toList).others + (post w).others := congrArg Charge.others hpa
      have a₃ : (post (.arr (arr.push w).toList)).bytes =
          (postList arr.toList).bytes + (post w).bytes := congrArg Charge.bytes hpa
      simp only [elemsCharge, parseElems, hp, hc']
      refine coveredE_some ?_ ?_ ?_ <;>
        simp only [add_objects, add_others, add_bytes, times_objects, times_others, times_bytes,
          cell_objects, cell_others, cell_bytes, box1_objects, box1_others, box1_bytes] <;>
        omega
    obtain ⟨e₁, e₂⟩ := elems_other (acc := acc) (arr := arr) hp hc hc'
    rw [e₁, e₂]
    refine coveredE_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega
termination_by fuel

theorem members_covered (b : ByteArray) (fuel i : Nat) (acc : Acc)
    (arr : Array (String × Value)) (hacc : AccInv acc) (hsize : acc.size = arr.size) :
    CoveredM b i acc arr (membersCharge b fuel i acc) (parseMembers b fuel i arr) := by
  match fuel with
  | 0 =>
    simp only [membersCharge, parseMembers]
    exact coveredM_none (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  | fuel + 1 =>
    obtain ⟨p₁, p₂, p₃, p₄⟩ := probe_cols b i
    by_cases hq : (b[i]? != some 0x22) = true
    · simp only [membersCharge, parseMembers, hq, ↓reduceIte]
      refine coveredM_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega
    have hquote : b[i]? = some 0x22 := by simpa using hq
    have hi := FvapiProof.Json.index_lt_of_some hquote
    have ko := strCharge_objects b (i + 1) emptyBuf
    have kt := strCharge_others b (i + 1) emptyBuf
    have ky := strCharge_bytes b (i + 1) emptyBuf (fun h => nomatch h)
    have kpot : potential emptyBuf = 22 := rfl
    have hend := strEnd_eq b (i + 1) ""
    rcases hs : parseStr b (i + 1) "" with _ | ⟨key, j⟩
    · rw [hs] at hend
      have hend' : strEnd b (i + 1) = b.size := hend
      simp only [membersCharge, parseMembers, hq, hs, Bool.false_eq_true, ↓reduceIte]
      refine coveredM_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega
    rw [hs] at hend
    have hend' : strEnd b (i + 1) = j := hend
    obtain ⟨_, -, -, hij, hjs⟩ := FvapiProof.Json.parseStr_sound hs
    have hk := FvapiProof.Json.skipWs_ge b j
    by_cases hc : (b[skipWs b j]? != some 0x3A) = true
    · simp only [membersCharge, parseMembers, hq, hs, hc, Bool.false_eq_true, ↓reduceIte]
      refine coveredM_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega
    have hcolon : b[skipWs b j]? = some 0x3A := by simpa using hc
    have hks := FvapiProof.Json.index_lt_of_some hcolon
    have hv0 := FvapiProof.Json.skipWs_ge b (skipWs b j + 1)
    have hv0s : skipWs b (skipWs b j + 1) ≤ b.size := FvapiProof.Json.skipWs_le (by omega)
    have hv := value_covered b fuel (skipWs b (skipWs b j + 1))
    rcases hp : parseValue b fuel (skipWs b (skipWs b j + 1)) with _ | ⟨w, m⟩
    · rw [hp] at hv
      obtain ⟨v₁, v₂, v₃⟩ := covered_none_cols hv
      simp only [membersCharge, parseMembers, hq, hs, hc, hp, Bool.false_eq_true, ↓reduceIte]
      refine coveredM_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega
    rw [hp] at hv
    obtain ⟨v₁, v₂, v₃⟩ := covered_some_cols hv
    obtain ⟨-, hvm, hms⟩ := FvapiProof.Json.parseValue_sound hp
    have hn := FvapiProof.Json.skipWs_ge b m
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := arrayPush_cols hacc
    by_cases hc₁ : b[skipWs b m]? = some 0x2C
    · have hns := FvapiProof.Json.index_lt_of_some hc₁
      have hs' := FvapiProof.Json.skipWs_ge b (skipWs b m + 1)
      have hs'l : skipWs b (skipWs b m + 1) ≤ b.size := FvapiProof.Json.skipWs_le (by omega)
      have ih := members_covered b fuel (skipWs b (skipWs b m + 1)) (arrayPush acc).2
        (arr.push (key, w)) g₅ (by rw [g₄, hsize, Array.size_push])
      have hmp : memberPost (arr.push (key, w)).toList =
          memberPost arr.toList + post w + ⟨3, 0, 72⟩ := by
        rw [Array.toList_push, memberPost_snoc]
      have m₁ : (memberPost (arr.push (key, w)).toList).objects =
          (memberPost arr.toList).objects + (post w).objects + 3 := congrArg Charge.objects hmp
      have m₂ : (memberPost (arr.push (key, w)).toList).others =
          (memberPost arr.toList).others + (post w).others + 0 := congrArg Charge.others hmp
      have m₃ : (memberPost (arr.push (key, w)).toList).bytes =
          (memberPost arr.toList).bytes + (post w).bytes + 72 := congrArg Charge.bytes hmp
      simp only [membersCharge, parseMembers, hq, hs, hc, hp, hc₁, Bool.false_eq_true,
        ↓reduceIte]
      rcases hr : parseMembers b fuel (skipWs b (skipWs b m + 1)) (arr.push (key, w)) with
        _ | ⟨v, k⟩
      · rw [hr] at ih
        obtain ⟨h₁, h₂, h₃⟩ := coveredM_none_cols ih
        refine coveredM_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;>
          omega
      · rw [hr] at ih
        obtain ⟨h₁, h₂, h₃⟩ := coveredM_some_cols ih
        obtain ⟨_, -, -, hsk, -⟩ := FvapiProof.Json.parseMembers_sound hr
        refine coveredM_some ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;>
          omega
    by_cases hc₂ : b[skipWs b m]? = some 0x7D
    · have hns := FvapiProof.Json.index_lt_of_some hc₂
      have hpo : post (.obj (arr.push (key, w)).toList) =
          memberPost arr.toList + post w + cell := by
        rw [Array.toList_push, post_obj]
      have o₁ : (post (.obj (arr.push (key, w)).toList)).objects =
          (memberPost arr.toList).objects + (post w).objects + 1 := congrArg Charge.objects hpo
      have o₂ : (post (.obj (arr.push (key, w)).toList)).others =
          (memberPost arr.toList).others + (post w).others + 0 := congrArg Charge.others hpo
      have o₃ : (post (.obj (arr.push (key, w)).toList)).bytes =
          (memberPost arr.toList).bytes + (post w).bytes + 24 := congrArg Charge.bytes hpo
      simp only [membersCharge, parseMembers, hq, hs, hc, hp, hc₂, Bool.false_eq_true,
        ↓reduceIte]
      refine coveredM_some ?_ ?_ ?_ <;>
        simp only [add_objects, add_others, add_bytes, times_objects, times_others, times_bytes,
          cell_objects, cell_others, cell_bytes, box1_objects, box1_others, box1_bytes,
          pair_objects, pair_others, pair_bytes] <;>
        omega
    obtain ⟨e₁, e₂⟩ := members_other (acc := acc) (arr := arr) hq hs hc hp hc₁ hc₂
    rw [e₁, e₂]
    refine coveredM_none ?_ ?_ ?_ <;> simp only [add_objects, add_others, add_bytes] <;> omega
termination_by fuel
end

/-! ### `decode` -/

/-- The decoder's linear bound: the one premise of `CostWalk.visitList_le`. -/
theorem decode_le (b : ByteArray) : decodeCharge b ≤ decodeRate.at b.size := by
  have h : decodeCharge b ≤ times b.size ⟨2, 2, 72⟩ + ⟨4, 4, 160⟩ := by
    unfold decodeCharge
    split
    · exact empty_le _
    have hv := value_covered b (2 * b.size + 2) (skipWs b 0)
    rcases hp : parseValue b (2 * b.size + 2) (skipWs b 0) with _ | ⟨v, j⟩
    · rw [hp] at hv
      obtain ⟨h₁, h₂, h₃⟩ := covered_none_cols hv
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [add_objects, add_others, add_bytes, times_objects, times_others,
          times_bytes] <;>
        omega
    · rw [hp] at hv
      obtain ⟨h₁, h₂, h₃⟩ := covered_some_cols hv
      obtain ⟨-, -, hj⟩ := FvapiProof.Json.parseValue_sound hp
      obtain ⟨x₁, x₂, x₃⟩ := post_ge v (skipWs b j != b.size || !stringsFit v) (hasDupKey v)
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [add_objects, add_others, add_bytes, times_objects, times_others,
          times_bytes] <;>
        omega
  exact le_at (fits_of_le h)

/-- E-A40 (iv): the DFS charge of reading `references` fits the bound walk. -/
theorem visitList_bound (hash : Hash) (observed : ObjectObservations)
    (observeCost : ObjectKey → Charge) (references : List ObjectRef) :
    visitListCharge hash observed observeCost (readObjectCharge payloadAdmissibleCharge)
        valueEdgesCharge readFresh references ≤
      visitListBound hash observed observeCost references :=
  FvapiProof.Store.CostWalk.visitList_le decode_le hash observed observeCost references

end FvapiProof.Store.CostDecode
