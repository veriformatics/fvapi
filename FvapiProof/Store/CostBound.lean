import FvapiRef.Store.CostBound
import FvapiProof.Store.CostGraph
import FvapiProof.Json.Print
import FvapiProof.Store.Formats.Bounds
import FvapiProof.Store.CostSplit

/-! E-A40 slice 2a (iv): the read bound (`FvapiRef/Store/CostBound.lean`) covers the charge model.
Charges compare columnwise. Schema charges are bounded in scaled form —
`scale · charge ≤ |canonical v| · per + scale · base` — so per-byte rates add without rounding and
`Rate.at` rounds once. -/

namespace FvapiProof.Store.CostBound

open Fvapi.Json FvapiSpec.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.Cost FvapiProof.Store.CostJson FvapiProof.Store.CostGraph

/-! ### Columnwise order -/

instance : LE Charge :=
  ⟨fun a b => a.objects ≤ b.objects ∧ a.others ≤ b.others ∧ a.bytes ≤ b.bytes⟩

theorem le_def {a b : Charge} :
    a ≤ b ↔ a.objects ≤ b.objects ∧ a.others ≤ b.others ∧ a.bytes ≤ b.bytes := Iff.rfl

instance (a b : Charge) : Decidable (a ≤ b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

@[simp] theorem times_others (n : Nat) (c : Charge) : (times n c).others = n * c.others := rfl
@[simp] theorem times_bytes (n : Nat) (c : Charge) : (times n c).bytes = n * c.bytes := rfl
@[simp] theorem max_objects (a b : Charge) : (a.max b).objects = max a.objects b.objects := rfl
@[simp] theorem max_others (a b : Charge) : (a.max b).others = max a.others b.others := rfl
@[simp] theorem max_bytes (a b : Charge) : (a.max b).bytes = max a.bytes b.bytes := rfl
@[simp] theorem ceilDiv_objects (a : Charge) (d : Nat) :
    (a.ceilDiv d).objects = (a.objects + d - 1) / d := rfl
@[simp] theorem ceilDiv_others (a : Charge) (d : Nat) :
    (a.ceilDiv d).others = (a.others + d - 1) / d := rfl
@[simp] theorem ceilDiv_bytes (a : Charge) (d : Nat) :
    (a.ceilDiv d).bytes = (a.bytes + d - 1) / d := rfl

theorem le_rfl' (a : Charge) : a ≤ a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans' {a b c : Charge} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2.1 h₂.2.1, Nat.le_trans h₁.2.2 h₂.2.2⟩

theorem add_le_add' {a b c d : Charge} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by
  simp only [le_def, add_objects, add_others, add_bytes] at *
  omega

theorem empty_le (a : Charge) : ({} : Charge) ≤ a :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem le_add_right' (a b : Charge) : a ≤ a + b := by
  simp only [le_def, add_objects, add_others, add_bytes]
  omega

theorem le_add_left' (a b : Charge) : b ≤ a + b := by
  simp only [le_def, add_objects, add_others, add_bytes]
  omega

theorem charge_ext {a b : Charge} (h₁ : a.objects = b.objects) (h₂ : a.others = b.others)
    (h₃ : a.bytes = b.bytes) : a = b := by
  cases a
  cases b
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rfl

theorem add_comm' (a b : Charge) : a + b = b + a :=
  charge_ext (by simp only [add_objects]; omega) (by simp only [add_others]; omega)
    (by simp only [add_bytes]; omega)

theorem add_assoc' (a b c : Charge) : a + b + c = a + (b + c) :=
  charge_ext (by simp only [add_objects]; omega) (by simp only [add_others]; omega)
    (by simp only [add_bytes]; omega)

theorem empty_add' (a : Charge) : ({} : Charge) + a = a :=
  charge_ext (by simp only [add_objects]; omega) (by simp only [add_others]; omega)
    (by simp only [add_bytes]; omega)

theorem add_empty' (a : Charge) : a + ({} : Charge) = a :=
  charge_ext (by simp only [add_objects]; omega) (by simp only [add_others]; omega)
    (by simp only [add_bytes]; omega)

theorem times_le_times {n m : Nat} (h : n ≤ m) (c : Charge) : times n c ≤ times m c := by
  simp only [le_def, times_objects, times_others, times_bytes]
  exact ⟨Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h⟩

theorem times_mono (n : Nat) {a b : Charge} (h : a ≤ b) : times n a ≤ times n b := by
  simp only [le_def, times_objects, times_others, times_bytes] at *
  exact ⟨Nat.mul_le_mul_left _ h.1, Nat.mul_le_mul_left _ h.2.1, Nat.mul_le_mul_left _ h.2.2⟩

theorem times_add (n : Nat) (a b : Charge) : times n (a + b) = times n a + times n b :=
  charge_ext (by simp only [times_objects, add_objects, Nat.mul_add])
    (by simp only [times_others, add_others, Nat.mul_add])
    (by simp only [times_bytes, add_bytes, Nat.mul_add])

theorem add_times (n m : Nat) (c : Charge) : times (n + m) c = times n c + times m c :=
  charge_ext (by simp only [times_objects, add_objects, Nat.add_mul])
    (by simp only [times_others, add_others, Nat.add_mul])
    (by simp only [times_bytes, add_bytes, Nat.add_mul])

theorem times_times (n m : Nat) (c : Charge) : times n (times m c) = times (n * m) c :=
  charge_ext (by simp only [times_objects, Nat.mul_assoc])
    (by simp only [times_others, Nat.mul_assoc]) (by simp only [times_bytes, Nat.mul_assoc])

theorem le_max_left' (a b : Charge) : a ≤ a.max b := by
  simp only [le_def, max_objects, max_others, max_bytes]
  omega

theorem le_max_right' (a b : Charge) : b ≤ a.max b := by
  simp only [le_def, max_objects, max_others, max_bytes]
  omega

theorem max_le' {a b c : Charge} (h₁ : a ≤ c) (h₂ : b ≤ c) : a.max b ≤ c := by
  simp only [le_def, max_objects, max_others, max_bytes] at *
  omega

theorem sum_cons' (c : Charge) (cs : List Charge) : sum (c :: cs) = c + sum cs := by
  unfold sum
  suffices h : ∀ acc : Charge, (cs.foldl (· + ·) acc) = acc + cs.foldl (· + ·) {} by
    simp only [List.foldl_cons]
    rw [h (({} : Charge) + c), empty_add']
  intro acc
  induction cs generalizing acc with
  | nil => exact (add_empty' acc).symm
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + d), ih (({} : Charge) + d), empty_add', add_assoc']

/-! ### Rates

`perBytes c d` spread over `d` bytes pays `c` once (scaled); `Rate.at` rounds the scaled per-byte
total up once. -/

/-- `d · ⌈x / d⌉ ≥ x`. -/
theorem le_mul_ceil (x d : Nat) (hd : 0 < d) : x ≤ d * ((x + d - 1) / d) := by
  have := Nat.div_add_mod (x + d - 1) d
  have := Nat.mod_lt (x + d - 1) hd
  omega

theorem perBytes_spread (c : Charge) {d : Nat} (hd : 0 < d) :
    times scale c ≤ times d (perBytes c d) := by
  simp only [perBytes, le_def, times_objects, times_others, times_bytes, ceilDiv_objects,
    ceilDiv_others, ceilDiv_bytes]
  exact ⟨le_mul_ceil _ _ hd, le_mul_ceil _ _ hd, le_mul_ceil _ _ hd⟩

/-- `k · x ≤ y + k · z` ⇒ `x ≤ ⌈y / k⌉ + z`. -/
theorem le_ceil_add {k x y z : Nat} (hk : 0 < k) (h : k * x ≤ y + k * z) :
    x ≤ (y + k - 1) / k + z := by
  by_cases hxz : x ≤ z
  · exact Nat.le_trans hxz (Nat.le_add_left _ _)
  · obtain ⟨w, rfl⟩ : ∃ w, x = z + w := ⟨x - z, by omega⟩
    have hw : k * w ≤ y := by
      rw [Nat.mul_add] at h
      omega
    have h₁ : w ≤ y / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact hw)
    have h₂ : y / k ≤ (y + k - 1) / k := Nat.div_le_div_right (by omega)
    omega

/-- A charge whose scaled form fits `n · per + scale · base` fits `r.at n`. -/
theorem le_at {c : Charge} {r : Rate} {n : Nat}
    (h : times scale c ≤ times n r.per + times scale r.base) : c ≤ r.at n := by
  have hs : (0 : Nat) < scale := by decide
  simp only [Rate.at, le_def, add_objects, add_others, add_bytes, times_objects, times_others,
    times_bytes, ceilDiv_objects, ceilDiv_others, ceilDiv_bytes] at h ⊢
  exact ⟨le_ceil_add hs h.1, le_ceil_add hs h.2.1, le_ceil_add hs h.2.2⟩

theorem times_comm' (a b : Nat) (c : Charge) : times a (times b c) = times b (times a c) := by
  rw [times_times, times_times, Nat.mul_comm]

/-- Scaled fit of a charge to a rate at `n` bytes. -/
def Fits (r : Rate) (n : Nat) (c : Charge) : Prop :=
  times scale c ≤ times n r.per + times scale r.base

theorem fits_of_le {c p b : Charge} {n : Nat} (h : c ≤ times n p + b) :
    Fits ⟨times scale p, b⟩ n c := by
  have h' := times_mono scale h
  rw [times_add, times_comm'] at h'
  exact h'

/-- A charge spread at `perBytes c d` over at least `d` bytes. -/
theorem fits_spread {x c : Charge} {n d : Nat} (hd : 0 < d) (hn : d ≤ n) (h : x ≤ c) :
    Fits ⟨perBytes c d, {}⟩ n x := by
  show times scale x ≤ times n (perBytes c d) + times scale {}
  have h₁ := times_mono scale h
  have h₂ := perBytes_spread c hd
  have h₃ := times_le_times hn (perBytes c d)
  have h₄ : times scale ({} : Charge) = {} := rfl
  rw [h₄, add_empty']
  exact le_trans' h₁ (le_trans' h₂ h₃)

/-! ### Strings -/

theorem escape_length_ge (c : Char) : c.utf8Size ≤ (escapeChar c).length := by
  have four := c.utf8Size_le_four
  unfold escapeChar
  split
  · next h => subst h; decide
  split
  · next h => subst h; decide
  split
  · next h => simp only [Char.utf8Size, h]; decide
  split
  · next h => simp only [Char.utf8Size, h]; decide
  split
  · next h => subst h; decide
  split
  · next h => subst h; decide
  split
  · next h => subst h; decide
  split
  · simp only [List.length_cons, List.length_nil]
    omega
  · simp [String.length_utf8EncodeChar]

theorem escape_list_length_ge (cs : List Char) :
    (cs.flatMap String.utf8EncodeChar).length ≤ (cs.flatMap escapeChar).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := escape_length_ge c
    simp only [List.flatMap_cons, List.length_append, String.length_utf8EncodeChar]
    omega

theorem strText_length_ge (s : String) : s.utf8ByteSize + 2 ≤ (strText s).length := by
  have size := congrArg ByteArray.size (String.utf8Encode_toList (b := s))
  have encoded : (s.toList.flatMap String.utf8EncodeChar).length = s.utf8ByteSize := by
    simpa [List.utf8Encode] using size
  have := escape_list_length_ge s.toList
  simp only [strText, List.length_cons, List.length_append, List.length_nil]
  omega

theorem str_length_ge (s : String) : s.utf8ByteSize + 2 ≤ (canonical (.str s)).length :=
  strText_length_ge s

theorem stdStringCopy_bytes (n : Nat) : (stdStringCopy n).bytes ≤ n + 16 := by
  unfold stdStringCopy
  split
  · simp
  · show (n + 1 + 15) / 16 * 16 ≤ n + 16
    omega

theorem stdStringCopy_others (n : Nat) : (stdStringCopy n).others ≤ 1 := by
  unfold stdStringCopy
  split <;> simp [libc]

theorem vectorGrowth_bytes (c : Nat) : (vectorGrowth c).bytes ≤ 16 * c := by
  unfold vectorGrowth
  split
  · simp
  · rename_i h
    have le := Nat.log2_self_le (n := 2 * c - 1) (by omega)
    have pow : 2 ^ (Nat.log2 (2 * c - 1) + 1) = 2 * 2 ^ Nat.log2 (2 * c - 1) := by
      rw [Nat.pow_succ]; omega
    show 4 * (2 ^ (Nat.log2 (2 * c - 1) + 1) - 1) ≤ 16 * c
    omega

theorem vectorGrowth_others (c : Nat) : (vectorGrowth c).others ≤ c + 1 := by
  unfold vectorGrowth
  split
  · simp
  · rename_i h
    have le := Nat.log2_self_le (n := 2 * c - 1) (by omega)
    have grow := Nat.lt_two_pow_self (n := c)
    show Nat.log2 (2 * c - 1) + 1 ≤ c + 1
    by_cases big : Nat.log2 (2 * c - 1) + 1 ≤ c + 1
    · exact big
    · have : 2 ^ (c + 1) ≤ 2 ^ Nat.log2 (2 * c - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at this
      omega

theorem stdStringCopy_mono {n m : Nat} (h : n ≤ m) : stdStringCopy n ≤ stdStringCopy m := by
  unfold stdStringCopy
  by_cases hn : n < 23 <;> by_cases hm : m < 23 <;>
    simp only [hn, hm, ↓reduceIte, le_def, libc] <;> omega

theorem vectorGrowth_mono {c d : Nat} (h : c ≤ d) : vectorGrowth c ≤ vectorGrowth d := by
  unfold vectorGrowth
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
    exact empty_le _
  · have hd : d ≠ 0 := by omega
    have hk : Nat.log2 (2 * c - 1) ≤ Nat.log2 (2 * d - 1) := by
      apply (Nat.le_log2 (by omega)).mpr
      have := Nat.log2_self_le (n := 2 * c - 1) (by omega)
      omega
    have hp : 2 ^ (Nat.log2 (2 * c - 1) + 1) ≤ 2 ^ (Nat.log2 (2 * d - 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp only [hc, hd, ↓reduceIte, le_def]
    omega

theorem vectorGrowth_eq {c k : Nat} (hc : c ≠ 0) (lo : 2 ^ k ≤ 2 * c - 1)
    (hi : 2 * c - 1 < 2 ^ (k + 1)) : vectorGrowth c = ⟨0, k + 1, 4 * (2 ^ (k + 1) - 1)⟩ := by
  have hk : Nat.log2 (2 * c - 1) = k := (Nat.log2_eq_iff (by omega)).mpr ⟨lo, hi⟩
  unfold vectorGrowth
  simp only [hc, ↓reduceIte, hk]

/-- `stringData` per UTF-8 byte: a cell per code point, ≤ one vector growth per code point + the
copy, ≤ 41 B per byte + 16. -/
theorem stringData_le (s : String) :
    stringData s ≤ ⟨s.utf8ByteSize, s.utf8ByteSize + 2, 41 * s.utf8ByteSize + 16⟩ := by
  have copyB := stdStringCopy_bytes s.utf8ByteSize
  have copyO := stdStringCopy_others s.utf8ByteSize
  have vecB := vectorGrowth_bytes s.length
  have vecO := vectorGrowth_others s.length
  have chars := FvapiProof.Store.Formats.string_chars_le_bytes s
  have len : s.toList.length = s.length := String.length_toList
  simp only [stringData, le_def, add_objects, add_others, add_bytes, times_objects, times_others,
    times_bytes, cell, ctor, stdStringCopy_objects,
    vectorGrowth_objects]
  omega

/-- `stringData` of a string of at most `B` bytes ≤ that of `B` ASCII characters. -/
theorem stringData_cap {s : String} {B : Nat} (h : s.utf8ByteSize ≤ B) :
    stringData s ≤ stdStringCopy B + vectorGrowth B + times B cell := by
  have chars := FvapiProof.Store.Formats.string_chars_le_bytes s
  have len : s.toList.length = s.length := String.length_toList
  unfold stringData
  exact add_le_add' (add_le_add' (stdStringCopy_mono h) (vectorGrowth_mono (by omega)))
    (times_le_times (by omega) cell)

/-! ### Base charges, by column -/

@[simp] theorem ctor_others (f : Nat) : (ctor f).others = 0 := rfl
@[simp] theorem ctor_bytes (f : Nat) : (ctor f).bytes = 8 + 8 * f := rfl
@[simp] theorem cell_others : cell.others = 0 := rfl
@[simp] theorem cell_bytes : cell.bytes = 24 := rfl
@[simp] theorem box1_objects : box1.objects = 1 := rfl
@[simp] theorem box1_others : box1.others = 0 := rfl
@[simp] theorem pair_objects : pair.objects = 1 := rfl
@[simp] theorem pair_others : pair.others = 0 := rfl
@[simp] theorem heap_objects (b : Nat) : (heap b).objects = 0 := rfl
@[simp] theorem heap_others (b : Nat) : (heap b).others = 1 := rfl
@[simp] theorem heap_bytes (b : Nat) : (heap b).bytes = b := rfl
@[simp] theorem closure_objects (f : Nat) : (closure f).objects = 0 := rfl
@[simp] theorem closure_others (f : Nat) : (closure f).others = 1 := rfl
@[simp] theorem closure_bytes (f : Nat) : (closure f).bytes = 24 + 8 * f := rfl
@[simp] theorem libc_others (b : Nat) : (libc b).others = 1 := rfl
@[simp] theorem libc_bytes (b : Nat) : (libc b).bytes = b := rfl

theorem fits_empty (r : Rate) (n : Nat) : Fits r n {} := empty_le _

/-! ### Scalars -/

theorem cap32 : stdStringCopy 32 + vectorGrowth 32 + times 32 cell = ⟨32, 7, 1068⟩ := by
  rw [vectorGrowth_eq (c := 32) (k := 5) (by decide) (by decide) (by decide)]
  decide

theorem cap64 : stdStringCopy 64 + vectorGrowth 64 + times 64 cell = ⟨64, 8, 2124⟩ := by
  rw [vectorGrowth_eq (c := 64) (k := 6) (by decide) (by decide) (by decide)]
  decide

theorem cap128 : stdStringCopy 128 + vectorGrowth 128 + times 128 cell = ⟨128, 9, 4236⟩ := by
  rw [vectorGrowth_eq (c := 128) (k := 7) (by decide) (by decide) (by decide)]
  decide

theorem cap256 : stdStringCopy 256 + vectorGrowth 256 + times 256 cell = ⟨256, 10, 8460⟩ := by
  rw [vectorGrowth_eq (c := 256) (k := 8) (by decide) (by decide) (by decide)]
  decide

theorem cap1024 :
    stdStringCopy 1024 + vectorGrowth 1024 + times 1024 cell = ⟨1024, 12, 33804⟩ := by
  rw [vectorGrowth_eq (c := 1024) (k := 10) (by decide) (by decide) (by decide)]
  decide

theorem capped {s : String} {B : Nat} {c : Charge} (h : s.utf8ByteSize ≤ B)
    (hc : stdStringCopy B + vectorGrowth B + times B cell = c) : stringData s ≤ c :=
  hc ▸ stringData_cap h

/-- A size guard caps every string kind but `source`, `digest`, `profileId`. -/
theorem scalarMax_spec {k : Scalar} {cap : Charge} (h : scalarMax k = some cap) (v : Value) :
    scalarCharge k v ≤ cap := by
  cases k <;> simp only [scalarMax, Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals cases v
  all_goals first
    | exact empty_le _
    | skip
  case ident.str s =>
    show (if Between 1 128 s then _ else _) ≤ _
    split
    · next hb =>
      refine le_trans' (add_le_add' (b := ⟨128, 9, 4236⟩) (d := ⟨2, 0, 32⟩)
        (capped hb.2 cap128) ?_) (by decide)
      split
      · split <;> decide
      · decide
    · exact empty_le _
  case token.str s =>
    show (if Between 1 128 s then _ else _) ≤ _
    split
    · next hb => exact capped hb.2 cap128
    · exact empty_le _
  case id128.str s =>
    show (if s.utf8ByteSize = 32 then _ else _) ≤ _
    split
    · next hb => exact capped (Nat.le_of_eq hb) cap32
    · exact empty_le _
  case sha256.str s =>
    show (if s.utf8ByteSize = 64 then _ else _) ≤ _
    split
    · next hb => exact capped (Nat.le_of_eq hb) cap64
    · exact empty_le _
  case label.str s =>
    show (if Between 1 256 s then _ else _) ≤ _
    split
    · next hb => exact capped hb.2 cap256
    · exact empty_le _
  case spdx.str s =>
    show (if Between 1 256 s then _ else _) ≤ _
    split
    · next hb =>
      refine le_trans' (add_le_add' (b := ⟨256, 10, 8460⟩) (d := ⟨2, 1, 56⟩)
        (capped hb.2 cap256) ?_) (by decide)
      split
      · split <;> decide
      · decide
    · exact empty_le _
  case leanName.str s =>
    show (if Between 1 1024 s then _ else _) ≤ _
    split
    · next hb => exact capped hb.2 cap1024
    · exact empty_le _

/-- `String.splitOn s ":"`'s parts + one separator each fit the string's bytes + 1. -/
def SplitFacts (s : String) : Prop :=
  ((s.splitOn ":").map fun part => part.utf8ByteSize + 1).sum ≤ s.utf8ByteSize + 1

theorem splitCharge_eq (parts : List String) :
    sum (parts.map fun part => cell + heap (32 + part.utf8ByteSize + 1)) =
      ⟨parts.length, parts.length,
        ((parts.map fun part => part.utf8ByteSize + 1).sum) + 56 * parts.length⟩ := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, sum_cons', ih]
    apply charge_ext <;>
      simp only [add_objects, add_others, add_bytes, cell_objects, cell_others, cell_bytes,
        heap_objects, heap_others, heap_bytes, List.length_cons, List.map_cons, List.sum_cons] <;>
      omega

/-- String kinds charged per byte: `stringData` + ≤ 2 `some`s + 1 closure. -/
theorem string_fits {c : Charge} (s : String) (h : c ≤ stringData s + ⟨2, 1, 56⟩) :
    Fits ⟨times scale ⟨1, 1, 41⟩, ⟨2, 3, 72⟩⟩ (canonical (.str s)).length c := by
  apply fits_of_le
  have hd := stringData_le s
  have hl := str_length_ge s
  refine le_trans' h ?_
  simp only [le_def, add_objects, add_others, add_bytes, times_objects, times_others,
    times_bytes] at hd ⊢
  omega

/-- `digest`/`profileId`: `splitOn`'s parts per byte (cell + 33 B header + bytes), then the
two parts' `stringData`. -/
theorem split_fits {c : Charge} (s : String) (hs : SplitFacts s)
    (h : ∀ tag rest, s.splitOn ":" = [tag, rest] →
      c ≤ splitCharge s + stringData tag + stringData rest)
    (h' : (∀ tag rest, s.splitOn ":" ≠ [tag, rest]) → c ≤ splitCharge s) :
    Fits ⟨times scale ⟨1, 1, 58⟩, ⟨2, 6, 146⟩⟩ (canonical (.str s)).length c := by
  apply fits_of_le
  have hl := str_length_ge s
  unfold SplitFacts at hs
  have hsplit := splitCharge_eq (s.splitOn ":")
  unfold splitCharge at h h'
  rw [hsplit] at h h'
  by_cases two : ∃ tag rest, s.splitOn ":" = [tag, rest]
  · obtain ⟨tag, rest, heq⟩ := two
    have hc := h tag rest heq
    rw [heq] at hc hs
    have ht := stringData_le tag
    have hr := stringData_le rest
    refine le_trans' hc ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hs hc ⊢
    simp only [le_def, add_objects, add_others, add_bytes, times_objects, times_others,
      times_bytes] at ht hr ⊢
    omega
  · have hc := h' (fun tag rest heq => two ⟨tag, rest, heq⟩)
    refine le_trans' hc ?_
    have count : (s.splitOn ":").length ≤
        ((s.splitOn ":").map fun part => part.utf8ByteSize + 1).sum := by
      clear hc h h' hsplit two
      induction (s.splitOn ":") with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    simp only [le_def, add_objects, add_others, add_bytes, times_objects, times_others,
      times_bytes]
    omega

/-- Every scalar kind's charge fits its rate, given `splitOn ":"`'s size facts. -/
theorem scalar_fits (hsplit : ∀ s, SplitFacts s) (k : Scalar) (v : Value) :
    Fits (scalarRate k) (canonical v).length (scalarCharge k v) := by
  cases k <;> cases v
  all_goals first
    | exact fits_empty _ _
    | skip
  case ident.str s =>
    apply string_fits
    show (if Between 1 128 s then _ else _) ≤ _
    split
    · refine add_le_add' (le_rfl' _) ?_
      split
      · split <;> decide
      · decide
    · exact empty_le _
  case token.str s =>
    apply string_fits
    show (if Between 1 128 s then _ else _) ≤ _
    split
    · exact le_add_right' _ _
    · exact empty_le _
  case label.str s =>
    apply string_fits
    show (if Between 1 256 s then _ else _) ≤ _
    split
    · exact le_add_right' _ _
    · exact empty_le _
  case spdx.str s =>
    apply string_fits
    show (if Between 1 256 s then _ else _) ≤ _
    split
    · refine add_le_add' (le_rfl' _) ?_
      split
      · split <;> decide
      · decide
    · exact empty_le _
  case source.str s =>
    apply string_fits
    show (if Between 1 65536 s then _ else _) ≤ _
    split
    · refine add_le_add' (le_rfl' _) ?_
      split <;> decide
    · exact empty_le _
  case leanName.str s =>
    apply string_fits
    show (if Between 1 1024 s then _ else _) ≤ _
    split
    · exact le_add_right' _ _
    · exact empty_le _
  case id128.str s =>
    show Fits _ _ (if s.utf8ByteSize = 32 then _ else _)
    split
    · next hb =>
      have := str_length_ge s
      exact fits_spread (c := ⟨32, 7, 1068⟩) (by decide) (by omega) (capped (Nat.le_of_eq hb) cap32)
    · exact fits_empty _ _
  case sha256.str s =>
    show Fits _ _ (if s.utf8ByteSize = 64 then _ else _)
    split
    · next hb =>
      have := str_length_ge s
      exact fits_spread (c := ⟨64, 8, 2124⟩) (by decide) (by omega) (capped (Nat.le_of_eq hb) cap64)
    · exact fits_empty _ _
  case digest.str s =>
    apply split_fits s (hsplit s)
    · intro tag rest heq
      show splitCharge s + (match s.splitOn ":" with
        | [tag, h] =>
          if Between 1 16 tag then
            stringData tag + (if tag.toList.all lowerDigit && h.utf8ByteSize = 64 then
              stringData h else {})
          else {}
        | _ => {}) ≤ _
      rw [heq]
      simp only
      rw [add_assoc']
      refine add_le_add' (le_rfl' _) ?_
      split
      · refine add_le_add' (le_rfl' _) ?_
        split
        · exact le_rfl' _
        · exact empty_le _
      · exact empty_le _
    · intro none
      show splitCharge s + (match s.splitOn ":" with
        | [tag, h] =>
          if Between 1 16 tag then
            stringData tag + (if tag.toList.all lowerDigit && h.utf8ByteSize = 64 then
              stringData h else {})
          else {}
        | _ => {}) ≤ _
      split
      · next tag rest heq => exact absurd heq (none tag rest)
      · rw [add_empty']
        exact le_rfl' _
  case profileId.str s =>
    apply split_fits s (hsplit s)
    · intro tag rest heq
      show splitCharge s + (match s.splitOn ":" with
        | ["sha256", h] => if h.utf8ByteSize = 64 then stringData h else {}
        | _ => {}) ≤ _
      rw [add_assoc']
      refine add_le_add' (le_rfl' _) ?_
      split
      · next h heq' =>
        rw [heq] at heq'
        simp only [List.cons.injEq, and_true] at heq'
        obtain ⟨rfl, rfl⟩ := heq'
        split
        · exact le_add_left' _ _
        · exact empty_le _
      · exact empty_le _
    · intro none
      show splitCharge s + (match s.splitOn ":" with
        | ["sha256", h] => if h.utf8ByteSize = 64 then stringData h else {}
        | _ => {}) ≤ _
      split
      · next h heq => exact absurd heq (none "sha256" h)
      · rw [add_empty']
        exact le_rfl' _

instance : Std.Associative (α := Charge) (· + ·) := ⟨add_assoc'⟩
instance : Trans (α := Charge) (β := Charge) (γ := Charge) (· ≤ ·) (· ≤ ·) (· ≤ ·) :=
  ⟨le_trans'⟩
instance : Std.Commutative (α := Charge) (· + ·) := ⟨add_comm'⟩

/-! ### Records

A record's charge is its field loop; without the short circuit every present field pays its
`some` + its child, each against its own member's bytes (`"name":` + child + separator). Field
names are distinct (`wf`), so distinct fields read distinct members. -/

mutual
/-- Every record schema inside names its fields once. -/
def wf : Schema → Bool
  | .array _ _ item => wf item
  | .record fs => Decidable.decide (fs.map Prod.fst).Nodup && fieldsWf fs
  | .union bs => branchesWf bs
  | _ => true
def fieldsWf : List Field → Bool
  | [] => true
  | (_, _, s) :: fs => wf s && fieldsWf fs
def branchesWf : List Schema → Bool
  | [] => true
  | s :: ss => wf s && branchesWf ss
end

theorem fieldsWf_mem {fs : List Field} (h : fieldsWf fs = true) {g : Field} (hg : g ∈ fs) :
    wf g.2.2 = true := by
  induction fs with
  | nil => simp at hg
  | cons f fs ih =>
    obtain ⟨name, needed, schema⟩ := f
    simp only [fieldsWf, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg with rfl | later
    · exact h.1
    · exact ih h.2 later

theorem branchesWf_mem {bs : List Schema} (h : branchesWf bs = true) {b : Schema}
    (hb : b ∈ bs) : wf b = true := by
  induction bs with
  | nil => simp at hb
  | cons c bs ih =>
    simp only [branchesWf, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | later
    · exact h.1
    · exact ih h.2 later

/-- Every present field's `some` + child charge, no short circuit. -/
def fieldsAll (v : Value) : List Field → Charge
  | [] => {}
  | (name, _, s) :: fs =>
    (match member v name with
     | some child => box1 + denotesCharge s child
     | none => {}) + fieldsAll v fs

/-- A present field's member bytes + its separator. -/
def fieldCost (v : Value) (g : Field) : Nat :=
  match member v g.1 with
  | some child => (strText g.1).length + 1 + (canonical child).length + 1
  | none => 0

/-- A field's per-byte coefficient: its `some` + child base over its key bytes, its child's
coefficient. -/
def fieldCoef (g : Field) : Charge :=
  (perBytes (box1 + (schemaRate g.2.2).base) (g.1.utf8ByteSize + 4)).max (schemaRate g.2.2).per

theorem fieldsCharge_le_all (v : Value) : ∀ fs : List Field, fieldsCharge fs v ≤ fieldsAll v fs
  | [] => le_rfl' _
  | (name, needed, s) :: fs => by
    have ih := fieldsCharge_le_all v fs
    simp only [fieldsCharge, fieldsAll]
    cases hm : member v name with
    | none =>
      simp only
      rw [empty_add']
      split
      · exact empty_le _
      · exact ih
    | some child =>
      simp only
      refine add_le_add' (le_rfl' _) ?_
      split
      · exact ih
      · exact empty_le _

theorem fieldsAll_fits (v : Value) (P : Charge) : ∀ gs : List Field,
    (∀ g ∈ gs, fieldCoef g ≤ P) →
    (∀ g ∈ gs, ∀ w, Fits (schemaRate g.2.2) (canonical w).length (denotesCharge g.2.2 w)) →
    times scale (fieldsAll v gs) ≤ times (gs.map (fieldCost v)).sum P
  | [], _, _ => empty_le _
  | (name, needed, s) :: gs, hP, ih => by
    have hrest := fieldsAll_fits v P gs (fun g hg => hP g (List.mem_cons_of_mem _ hg))
      (fun g hg => ih g (List.mem_cons_of_mem _ hg))
    simp only [fieldsAll, List.map_cons, List.sum_cons]
    rw [times_add, add_times]
    refine add_le_add' ?_ hrest
    have hcoef : fieldCoef (name, needed, s) ≤ P := hP _ List.mem_cons_self
    unfold fieldCost
    simp only
    split
    · next child hm =>
      have hc : Fits (schemaRate s) (canonical child).length (denotesCharge s child) :=
        ih _ List.mem_cons_self child
      have hname := strText_length_ge name
      have hpb : perBytes (box1 + (schemaRate s).base) (name.utf8ByteSize + 4) ≤ P :=
        le_trans' (le_max_left' _ _) hcoef
      have hper : (schemaRate s).per ≤ P := le_trans' (le_max_right' _ _) hcoef
      calc times scale (box1 + denotesCharge s child)
          = times scale box1 + times scale (denotesCharge s child) := times_add _ _ _
        _ ≤ times scale box1 + (times (canonical child).length (schemaRate s).per +
              times scale (schemaRate s).base) := add_le_add' (le_rfl' _) hc
        _ = times scale (box1 + (schemaRate s).base) +
              times (canonical child).length (schemaRate s).per := by
            rw [times_add]; ac_rfl
        _ ≤ times (name.utf8ByteSize + 4) (perBytes (box1 + (schemaRate s).base)
                (name.utf8ByteSize + 4)) +
              times (canonical child).length (schemaRate s).per :=
            add_le_add' (perBytes_spread _ (by omega)) (le_rfl' _)
        _ ≤ times (name.utf8ByteSize + 4) P + times (canonical child).length P :=
            add_le_add' (times_mono _ hpb) (times_mono _ hper)
        _ = times (name.utf8ByteSize + 4 + (canonical child).length) P := (add_times _ _ _).symm
        _ ≤ times ((strText name).length + 1 + (canonical child).length + 1) P :=
            times_le_times (by omega) P
    · exact empty_le _

/-- `member` finds a member of the object. -/
theorem member_mem {ms : List (String × Value)} {name : String} {child : Value}
    (h : member (.obj ms) name = some child) : (name, child) ∈ ms := by
  simp only [member, Option.map_eq_some_iff] at h
  obtain ⟨kv, hfind, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hfind
  have hkey := List.find?_some hfind
  simp only [beq_iff_eq] at hkey
  rw [← hkey]
  exact hmem

/-- The members' costs + one separator each fit the object's bytes. -/
theorem members_cost_le (ms : List (String × Value)) :
    (ms.map fun m => FvapiProof.Store.Formats.memberCost m + 1).sum + 1 ≤
      (canonical (.obj ms)).length := by
  have h := FvapiProof.Store.Formats.canonical_members_length ms
  have hsum : ∀ xs : List (String × Value),
      (xs.map fun m => FvapiProof.Store.Formats.memberCost m + 1).sum =
        (xs.map FvapiProof.Store.Formats.memberCost).sum + xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons m xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  rw [hsum]
  simp only [canonical, List.length_cons, List.length_append, List.length_nil]
  omega

/-- The present fields, keyed by name, valued by their member cost + separator. -/
def presentCosts (v : Value) (gs : List Field) : List (String × Nat) :=
  gs.filterMap fun g => (member v g.1).map fun child =>
    (g.1, FvapiProof.Store.Formats.memberCost (g.1, child) + 1)

theorem fieldCost_sum_eq (v : Value) : ∀ gs : List Field,
    (gs.map (fieldCost v)).sum = ((presentCosts v gs).map Prod.snd).sum
  | [] => rfl
  | g :: gs => by
    have ih := fieldCost_sum_eq v gs
    unfold presentCosts at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
    rw [ih]
    unfold fieldCost
    cases hm : member v g.1 <;>
      simp only [Option.map_none, Option.map_some, List.map_cons, List.sum_cons,
        FvapiProof.Store.Formats.memberCost] <;> omega

theorem presentCosts_keys (v : Value) : ∀ gs : List Field,
    ((presentCosts v gs).map Prod.fst).Sublist (gs.map Prod.fst)
  | [] => List.Sublist.slnil
  | g :: gs => by
    have ih := presentCosts_keys v gs
    unfold presentCosts at ih ⊢
    cases hm : member v g.1 with
    | none =>
      simp only [List.filterMap_cons, hm, Option.map_none, List.map_cons]
      exact ih.cons _
    | some child =>
      simp only [List.filterMap_cons, hm, Option.map_some, List.map_cons]
      exact ih.cons_cons _

/-- Distinct fields read distinct members: their costs sum within the object's bytes. -/
theorem fieldCost_sum_le (ms : List (String × Value)) (gs : List Field)
    (hnd : (gs.map Prod.fst).Nodup) :
    (gs.map (fieldCost (.obj ms))).sum + 1 ≤ (canonical (.obj ms)).length := by
  rw [fieldCost_sum_eq]
  let limits := ms.map fun m => (m.1, FvapiProof.Store.Formats.memberCost m + 1)
  have unique := (presentCosts_keys (.obj ms) gs).nodup hnd
  have matched : ∀ item ∈ presentCosts (.obj ms) gs, ∃ cap ∈ limits,
      item.1 = cap.1 ∧ item.2 ≤ cap.2 := by
    intro item hitem
    unfold presentCosts at hitem
    obtain ⟨g, _, hg⟩ := List.mem_filterMap.mp hitem
    obtain ⟨child, hm, rfl⟩ := Option.map_eq_some_iff.mp hg
    exact ⟨(g.1, FvapiProof.Store.Formats.memberCost (g.1, child) + 1),
      List.mem_map.mpr ⟨(g.1, child), member_mem hm, rfl⟩, rfl, Nat.le_refl _⟩
  have budget := FvapiProof.Store.Formats.weighted_budget _ limits unique matched
  have total := members_cost_le ms
  simp only [limits, List.map_map, Function.comp_def] at budget
  omega

/-- Each of the first `k` fields' coefficients is within `fieldsPer k`. -/
theorem fieldCoef_le_fieldsPer : ∀ (k : Nat) (fs : List Field), ∀ g ∈ fs.take k,
    fieldCoef g ≤ fieldsPer k fs
  | 0, _, g, hg => by simp at hg
  | _ + 1, [], g, hg => by simp at hg
  | k + 1, (name, needed, s) :: fs, g, hg => by
    simp only [List.take_succ_cons, List.mem_cons] at hg
    simp only [fieldsPer]
    rcases hg with rfl | later
    · exact le_max_left' _ _
    · exact le_trans' (fieldCoef_le_fieldsPer k fs g later) (le_max_right' _ _)

/-- The record rate covers the field loop. -/
theorem fields_fits (fs : List Field) (ms : List (String × Value))
    (hnd : (fs.map Prod.fst).Nodup)
    (ih : ∀ g ∈ fs, ∀ w, Fits (schemaRate g.2.2) (canonical w).length (denotesCharge g.2.2 w)) :
    Fits ⟨fieldsPer fs.length fs, {}⟩ (canonical (.obj ms)).length (fieldsCharge fs (.obj ms)) := by
  show times scale _ ≤ times _ _ + times scale {}
  have h0 : times scale ({} : Charge) = {} := rfl
  rw [h0, add_empty']
  have hP : ∀ g ∈ fs, fieldCoef g ≤ fieldsPer fs.length fs := by
    intro g hg
    exact fieldCoef_le_fieldsPer fs.length fs g (by rw [List.take_length]; exact hg)
  calc times scale (fieldsCharge fs (.obj ms))
      ≤ times scale (fieldsAll (.obj ms) fs) := times_mono _ (fieldsCharge_le_all _ fs)
    _ ≤ times (fs.map (fieldCost (.obj ms))).sum (fieldsPer fs.length fs) :=
        fieldsAll_fits _ _ fs hP ih
    _ ≤ times (canonical (.obj ms)).length (fieldsPer fs.length fs) :=
        times_le_times (by have := fieldCost_sum_le ms fs hnd; omega) _

/-! ### Fewest bytes of a valid value -/

theorem canonicalList_length : ∀ xs : List Value,
    (canonicalList xs).length = (xs.map fun x => (canonical x).length).sum + (xs.length - 1)
  | [] => rfl
  | [x] => by simp [canonicalList]
  | x :: y :: ys => by
    rw [canonicalList]
    simp only [List.length_append, List.length_cons]
    rw [canonicalList_length (y :: ys)]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega
    all_goals simp

theorem arr_length (xs : List Value) :
    (xs.map fun x => (canonical x).length + 1).sum + 1 ≤ (canonical (.arr xs)).length := by
  have h := canonicalList_length xs
  have hsum : ∀ ys : List Value, (ys.map fun x => (canonical x).length + 1).sum =
      (ys.map fun x => (canonical x).length).sum + ys.length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  rw [hsum]
  simp only [canonical, List.length_cons, List.length_append, List.length_nil]
  omega

theorem int_length (n : Int) : 1 ≤ (canonical (.int n)).length := by
  have := Nat.length_toDigits_pos (b := 10) (n := n.natAbs)
  simp only [canonical, intText, List.length_append, List.length_map]
  omega

theorem scalarMin_le (hsplit : ∀ s, SplitFacts s) (k : Scalar) (v : Value)
    (h : ScalarDenotes k v) : scalarMin k ≤ (canonical v).length := by
  cases k <;> cases v <;> simp only [ScalarDenotes] at h
  all_goals first
    | exact h.elim
    | skip
  case number.int n => exact int_length n
  case positive.int n => exact int_length n
  case integer.int lo hi n => exact int_length n
  case boolean.bool b => cases b <;> decide
  case ident.str s =>
    have := str_length_ge s; have hb : 1 ≤ s.utf8ByteSize := h.1.1
    simp only [scalarMin]; omega
  case token.str s =>
    have := str_length_ge s; have hb : 1 ≤ s.utf8ByteSize := h.1.1
    simp only [scalarMin]; omega
  case label.str s =>
    have := str_length_ge s; have hb : 1 ≤ s.utf8ByteSize := h.1.1
    simp only [scalarMin]; omega
  case spdx.str s =>
    have := str_length_ge s; have hb : 1 ≤ s.utf8ByteSize := h.1.1
    simp only [scalarMin]; omega
  case source.str s =>
    have := str_length_ge s; have hb : 1 ≤ s.utf8ByteSize := h.1.1
    simp only [scalarMin]; omega
  case leanName.str s =>
    have := str_length_ge s; have hb : 1 ≤ s.utf8ByteSize := h.1.1
    simp only [scalarMin]; omega
  case id128.str s => have := str_length_ge s; simp only [Hex] at h; simp only [scalarMin]; omega
  case sha256.str s => have := str_length_ge s; simp only [Hex] at h; simp only [scalarMin]; omega
  case text.str lo hi s =>
    have := str_length_ge s; simp only [Between] at h; simp only [scalarMin]; omega
  case literal.str x t => subst h; have := str_length_ge x; simp only [scalarMin]; omega
  case digest.str s =>
    have hl := str_length_ge s
    have hs := hsplit s
    unfold SplitFacts at hs
    simp only [scalarMin]
    split at h
    · next tag rest heq =>
      rw [heq] at hs
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
      simp only [Between, Hex] at h
      omega
    · exact h.elim
  case profileId.str s =>
    have hl := str_length_ge s
    have hs := hsplit s
    unfold SplitFacts at hs
    simp only [scalarMin]
    split at h
    · next rest heq =>
      rw [heq] at hs
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
      simp only [Hex] at h
      have : ("sha256" : String).utf8ByteSize = 6 := by decide
      omega
    · exact h.elim

theorem sizeOf_field_lt {fs : List Field} {g : Field} (hg : g ∈ fs) :
    sizeOf g.2.2 < sizeOf (Schema.record fs) := by
  have h1 := List.sizeOf_lt_of_mem hg
  obtain ⟨name, needed, s⟩ := g
  simp only [Schema.record.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
  omega

theorem sizeOf_branch_lt {bs : List Schema} {b : Schema} (hb : b ∈ bs) :
    sizeOf b < sizeOf (Schema.union bs) := by
  have h1 := List.sizeOf_lt_of_mem hb
  simp only [Schema.union.sizeOf_spec]
  omega

theorem sizeOf_item_lt (lo hi : Nat) (item : Schema) :
    sizeOf item < sizeOf (Schema.array lo hi item) := by
  simp only [Schema.array.sizeOf_spec]
  omega

theorem branchDenotes_exists : ∀ {bs : List Schema} {v : Value}, BranchDenotes bs v →
    ∃ b ∈ bs, Denotes b v
  | [], _, h => by simp only [BranchDenotes] at h
  | b :: bs, v, h => by
    simp only [BranchDenotes] at h
    rcases h with hb | hrest
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨c, hc, hd⟩ := branchDenotes_exists hrest
      exact ⟨c, List.mem_cons_of_mem _ hc, hd⟩

theorem branchesMin_le : ∀ {bs : List Schema} {b : Schema}, b ∈ bs →
    branchesMin bs ≤ minValid b
  | [], _, h => by simp at h
  | [c], b, h => by
    simp only [List.mem_singleton] at h
    subst h
    simp only [branchesMin]
    omega
  | c :: d :: ds, b, h => by
    simp only [branchesMin]
    rcases List.mem_cons.mp h with rfl | later
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (branchesMin_le later)

/-- Required fields are present and valid: their key + child minimum fits their member. -/
theorem fields_min_le (ms : List (String × Value)) : ∀ gs : List Field,
    (∀ g ∈ gs, ∀ w, Denotes g.2.2 w → minValid g.2.2 ≤ (canonical w).length) →
    FieldsDenote gs (.obj ms) →
    fieldsMin gs + (gs.filter (·.2.1)).length ≤ (gs.map (fieldCost (.obj ms))).sum ∧
      (fieldsMin gs = 0 ∨ 1 ≤ (gs.filter (·.2.1)).length)
  | [], _, _ => by simp [fieldsMin]
  | (name, needed, s) :: gs, ih, hd => by
    simp only [FieldsDenote] at hd
    have rest := fields_min_le ms gs (fun g hg => ih g (List.mem_cons_of_mem _ hg)) hd.2
    have hname := strText_length_ge name
    simp only [fieldsMin, List.map_cons, List.sum_cons, List.filter_cons]
    cases needed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ⟨Nat.le_trans rest.1 (Nat.le_add_left _ _), rest.2⟩
    | true =>
      simp only [↓reduceIte, List.length_cons]
      cases hm : member (.obj ms) name with
      | none =>
        simp only [hm] at hd
        exact absurd hd.1 (by decide)
      | some child =>
        simp only [hm] at hd
        have hmin : minValid s ≤ (canonical child).length :=
          ih (name, true, s) List.mem_cons_self child hd.1
        have hcost : fieldCost (.obj ms) (name, true, s) =
            (strText name).length + 1 + (canonical child).length + 1 := by
          simp only [fieldCost, hm]
        rw [hcost]
        constructor
        · omega
        · right; omega

theorem minValid_le_aux (hsplit : ∀ s, SplitFacts s) : ∀ (n : Nat) (s : Schema),
    sizeOf s < n → wf s = true → ∀ v, Denotes s v → minValid s ≤ (canonical v).length
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, s, hn, hwf, v, hd => by
    cases s with
    | scalar k => exact scalarMin_le hsplit k v hd
    | array lo hi item =>
      cases v with
      | arr xs =>
        simp only [Denotes] at hd
        simp only [wf] at hwf
        have hitem : ∀ x ∈ xs, minValid item ≤ (canonical x).length := fun x hx =>
          minValid_le_aux hsplit n item
            (Nat.lt_of_lt_of_le (sizeOf_item_lt lo hi item) (Nat.le_of_lt_succ hn)) hwf x
            (hd.2.2 x hx)
        have hsum : xs.length * minValid item ≤ (xs.map fun x => (canonical x).length).sum := by
          clear hd
          induction xs with
          | nil => simp
          | cons x xs ihx =>
            have h1 := hitem x List.mem_cons_self
            have h2 := ihx (fun y hy => hitem y (List.mem_cons_of_mem _ hy))
            simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
            omega
        have hlo : lo * minValid item ≤ xs.length * minValid item := Nat.mul_le_mul_right _ hd.1
        have hlen := canonicalList_length xs
        simp only [minValid, canonical, List.length_cons, List.length_append, List.length_nil]
        omega
      | _ => simp only [Denotes] at hd
    | record fs =>
      cases v with
      | obj ms =>
        simp only [Denotes] at hd
        simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
        have hfield : ∀ g ∈ fs, ∀ w, Denotes g.2.2 w → minValid g.2.2 ≤ (canonical w).length :=
          fun g hg w hw => minValid_le_aux hsplit n g.2.2
            (Nat.lt_of_lt_of_le (sizeOf_field_lt hg) (Nat.le_of_lt_succ hn))
            (fieldsWf_mem hwf.2 hg) w hw
        have hm := fields_min_le ms fs hfield hd.2.2
        have hc := fieldCost_sum_le ms fs hwf.1
        have h2 : 2 ≤ (canonical (.obj ms)).length := by
          simp only [canonical, List.length_cons, List.length_append, List.length_nil]
          omega
        simp only [minValid]
        omega
      | _ => simp only [Denotes] at hd
    | union bs =>
      simp only [Denotes] at hd
      simp only [wf] at hwf
      obtain ⟨b, hb, hbd⟩ := branchDenotes_exists hd
      have := minValid_le_aux hsplit n b
        (Nat.lt_of_lt_of_le (sizeOf_branch_lt hb) (Nat.le_of_lt_succ hn))
        (branchesWf_mem hwf hb) v hbd
      have := branchesMin_le hb
      simp only [minValid]
      omega
    | object =>
      cases v with
      | obj ms =>
        simp only [minValid, canonical, List.length_cons, List.length_append, List.length_nil]
        omega
      | _ => simp only [Denotes] at hd

theorem minValid_le (hsplit : ∀ s, SplitFacts s) (s : Schema) (hwf : wf s = true) (v : Value)
    (hd : Denotes s v) : minValid s ≤ (canonical v).length :=
  minValid_le_aux hsplit (sizeOf s + 1) s (Nat.lt_succ_self _) hwf v hd

/-! ### Arrays -/

theorem fits_add {r₁ r₂ : Rate} {n : Nat} {c₁ c₂ : Charge} (h₁ : Fits r₁ n c₁)
    (h₂ : Fits r₂ n c₂) : Fits (r₁ + r₂) n (c₁ + c₂) := by
  show times scale (c₁ + c₂) ≤ times n (r₁.per + r₂.per) + times scale (r₁.base + r₂.base)
  rw [times_add, times_add, times_add]
  calc times scale c₁ + times scale c₂
      ≤ (times n r₁.per + times scale r₁.base) + (times n r₂.per + times scale r₂.base) :=
        add_le_add' h₁ h₂
    _ = times n r₁.per + times n r₂.per + (times scale r₁.base + times scale r₂.base) := by
        ac_rfl

theorem fits_mono {r r' : Rate} {n : Nat} {c : Charge} (h : Fits r n c) (hp : r.per ≤ r'.per)
    (hb : r.base ≤ r'.base) : Fits r' n c :=
  le_trans' h (add_le_add' (times_mono _ hp) (times_mono _ hb))

/-- A short-circuit scan: valid items pay their base at `perBytes` over their ≥ `m` + 1 bytes,
the stopping item its base outright. -/
theorem scan_fits (r : Rate) (m : Nat) (f : Value → Charge) (p : Value → Bool) :
    ∀ xs : List Value,
    (∀ x ∈ xs, Fits r (canonical x).length (f x)) →
    (∀ x ∈ xs, p x = true → m ≤ (canonical x).length) →
    times scale (scanCharge f p xs) ≤
      times ((xs.map fun x => (canonical x).length + 1).sum) (r.per + perBytes r.base (m + 1)) +
        times scale r.base
  | [], _, _ => empty_le _
  | x :: xs, hf, hm => by
    have hx : Fits r (canonical x).length (f x) := hf x List.mem_cons_self
    simp only [scanCharge, List.map_cons, List.sum_cons]
    rw [times_add, add_times]
    have hper : r.per ≤ r.per + perBytes r.base (m + 1) := le_add_right' _ _
    have hpb : perBytes r.base (m + 1) ≤ r.per + perBytes r.base (m + 1) := le_add_left' _ _
    split
    · next hp =>
      have hmx := hm x List.mem_cons_self hp
      have ih := scan_fits r m f p xs (fun y hy => hf y (List.mem_cons_of_mem _ hy))
        (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      have head : times scale (f x) ≤
          times ((canonical x).length + 1) (r.per + perBytes r.base (m + 1)) :=
        calc times scale (f x)
            ≤ times (canonical x).length r.per + times scale r.base := hx
          _ ≤ times (canonical x).length r.per + times (m + 1) (perBytes r.base (m + 1)) :=
              add_le_add' (le_rfl' _) (perBytes_spread _ (by omega))
          _ ≤ times ((canonical x).length + 1) r.per +
                times ((canonical x).length + 1) (perBytes r.base (m + 1)) :=
              add_le_add' (times_le_times (by omega) _) (times_le_times (by omega) _)
          _ = times ((canonical x).length + 1) (r.per + perBytes r.base (m + 1)) :=
              (times_add _ _ _).symm
      calc times scale (f x) + times scale (scanCharge f p xs)
          ≤ times ((canonical x).length + 1) (r.per + perBytes r.base (m + 1)) +
              (times ((xs.map fun x => (canonical x).length + 1).sum)
                (r.per + perBytes r.base (m + 1)) + times scale r.base) := add_le_add' head ih
        _ = _ := (add_assoc' _ _ _).symm
    · have h0 : times scale ({} : Charge) = {} := rfl
      rw [h0, add_empty']
      calc times scale (f x)
          ≤ times (canonical x).length r.per + times scale r.base := hx
        _ ≤ times ((canonical x).length + 1) (r.per + perBytes r.base (m + 1)) +
              times scale r.base :=
            add_le_add' (le_trans' (times_mono _ hper) (times_le_times (by omega) _)) (le_rfl' _)
        _ ≤ times ((canonical x).length + 1) (r.per + perBytes r.base (m + 1)) +
              times ((xs.map fun x => (canonical x).length + 1).sum)
                (r.per + perBytes r.base (m + 1)) + times scale r.base :=
            add_le_add' (le_add_right' _ _) (le_rfl' _)

/-- The array rate covers the closure + the item scan. -/
theorem array_fits (lo hi : Nat) (item : Schema) (xs : List Value)
    (ih : ∀ x ∈ xs, Fits (schemaRate item) (canonical x).length (denotesCharge item x))
    (hmin : ∀ x ∈ xs, Denotes item x → minValid item ≤ (canonical x).length) :
    Fits (schemaRate (.array lo hi item)) (canonical (.arr xs)).length
      (denotesCharge (.array lo hi item) (.arr xs)) := by
  show times scale (if lo ≤ xs.length ∧ xs.length ≤ hi then _ else _) ≤
    times _ ((schemaRate item).per + perBytes (schemaRate item).base (minValid item + 1)) +
      times scale (⟨0, 1, 32⟩ + (schemaRate item).base)
  split
  · have hscan := scan_fits (schemaRate item) (minValid item) (denotesCharge item)
      (fun x => Decidable.decide (Denotes item x)) xs ih
      (fun x hx hp => hmin x hx (of_decide_eq_true hp))
    have hlen := arr_length xs
    calc times scale (closure 1 + scanCharge (denotesCharge item)
            (fun x => Decidable.decide (Denotes item x)) xs)
        = times scale (closure 1) + times scale (scanCharge (denotesCharge item)
            (fun x => Decidable.decide (Denotes item x)) xs) := times_add _ _ _
      _ ≤ times scale ⟨0, 1, 32⟩ +
            (times ((xs.map fun x => (canonical x).length + 1).sum)
              ((schemaRate item).per + perBytes (schemaRate item).base (minValid item + 1)) +
              times scale (schemaRate item).base) := add_le_add' (le_rfl' _) hscan
      _ ≤ times scale ⟨0, 1, 32⟩ +
            (times (canonical (.arr xs)).length
              ((schemaRate item).per + perBytes (schemaRate item).base (minValid item + 1)) +
              times scale (schemaRate item).base) :=
          add_le_add' (le_rfl' _) (add_le_add' (times_le_times (by omega) _) (le_rfl' _))
      _ = times (canonical (.arr xs)).length
              ((schemaRate item).per + perBytes (schemaRate item).base (minValid item + 1)) +
            times scale (⟨0, 1, 32⟩ + (schemaRate item).base) := by
          rw [times_add scale]
          ac_rfl
  · exact empty_le _

/-! ### Unions

A branch of a tagged union whose discriminator does not hit stops at or before it: its field loop
up to the discriminator (capped scalars: a base). At most one branch hits (one field name,
disjoint literals), so the union pays every branch's prefix + one whole branch. -/

theorem fits_of_le_charge {r : Rate} {n : Nat} {c c' : Charge} (h : c ≤ c') (hc : Fits r n c') :
    Fits r n c :=
  le_trans' (times_mono _ h) hc

/-- Every branch's charge, no short circuit. -/
def branchesAll (v : Value) : List Schema → Charge
  | [] => {}
  | b :: bs => denotesCharge b v + branchesAll v bs

theorem branchesCharge_le_all (v : Value) : ∀ bs : List Schema,
    branchesCharge bs v ≤ branchesAll v bs
  | [] => le_rfl' _
  | b :: bs => by
    simp only [branchesCharge, branchesAll]
    refine add_le_add' (le_rfl' _) ?_
    split
    · exact empty_le _
    · exact branchesCharge_le_all v bs

theorem branches_fits {n : Nat} (v : Value) : ∀ bs : List Schema,
    (∀ b ∈ bs, Fits (schemaRate b) n (denotesCharge b v)) →
    Fits (branchesRate bs) n (branchesAll v bs)
  | [], _ => fits_empty _ _
  | b :: bs, ih => by
    simp only [branchesRate, branchesAll]
    exact fits_add (ih b List.mem_cons_self)
      (branches_fits v bs (fun c hc => ih c (List.mem_cons_of_mem _ hc)))

theorem literals_spec : ∀ {bs : List Schema} {ls : List String}, tagOf.literals bs = some ls →
    ∀ b ∈ bs, ∃ x ∈ ls, b = .scalar (.literal x)
  | [], _, _, b, hb => by simp at hb
  | b :: bs, ls, h, c, hc => by
    match b, h with
    | .scalar (.literal x), h =>
      simp only [tagOf.literals, Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      rcases List.mem_cons.mp hc with rfl | later
      · exact ⟨x, List.mem_cons_self, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := literals_spec hrest c later
        exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

/-- A discriminator schema admits only its literals. -/
theorem go_spec : ∀ (i : Nat) (fs : List Field) {name : String} {t : Nat} {lits : List String},
    tagOf.go i fs = some (name, t, lits) →
    i ≤ t ∧ ∃ ts, fs[t - i]? = some (name, true, ts) ∧
      ∀ w, Denotes ts w → ∃ x ∈ lits, w = .str x
  | _, [], _, _, _, h => by simp [tagOf.go] at h
  | i, (fname, needed, fs0) :: fs, name, t, lits, h => by
    match needed, fs0, h with
    | true, .scalar (.literal x), h =>
      simp only [tagOf.go, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨Nat.le_refl _, .scalar (.literal x), by simp, ?_⟩
      intro w hw
      cases w <;> simp only [Denotes, ScalarDenotes] at hw
      exact ⟨x, List.mem_singleton_self _, by rw [hw]⟩
    | true, .union bs, h =>
      simp only [tagOf.go] at h
      split at h
      · next ls hls =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨Nat.le_refl _, .union bs, by simp, ?_⟩
        intro w hw
        simp only [Denotes] at hw
        obtain ⟨b, hb, hbd⟩ := branchDenotes_exists hw
        obtain ⟨x, hx, rfl⟩ := literals_spec hls b hb
        cases w <;> simp only [Denotes, ScalarDenotes] at hbd
        exact ⟨x, hx, by rw [hbd]⟩
      · next hnone =>
        obtain ⟨hle, ts, hts, hlit⟩ := go_spec (i + 1) fs h
        refine ⟨by omega, ts, ?_, hlit⟩
        have : t - i = (t - (i + 1)) + 1 := by omega
        rw [this]
        simpa using hts
    | true, .scalar .number, h | true, .scalar .positive, h | true, .scalar .boolean, h
    | true, .scalar .ident, h | true, .scalar .token, h | true, .scalar .id128, h
    | true, .scalar .sha256, h | true, .scalar .profileId, h | true, .scalar .digest, h
    | true, .scalar .label, h | true, .scalar .spdx, h | true, .scalar .source, h
    | true, .scalar .leanName, h | true, .scalar (.text _ _), h
    | true, .scalar (.integer _ _), h | true, .array _ _ _, h | true, .record _, h
    | true, .object, h | false, _, h =>
      simp only [tagOf.go] at h
      obtain ⟨hle, ts, hts, hlit⟩ := go_spec (i + 1) fs h
      refine ⟨by omega, ts, ?_, hlit⟩
      have : t - i = (t - (i + 1)) + 1 := by omega
      rw [this]
      simpa using hts

theorem tagOf_spec {b : Schema} {name : String} {t : Nat} {lits : List String}
    (h : tagOf b = some (name, t, lits)) :
    ∃ fs ts, b = .record fs ∧ fs[t]? = some (name, true, ts) ∧
      ∀ w, Denotes ts w → ∃ x ∈ lits, w = .str x := by
  match b, h with
  | .record fs, h =>
    obtain ⟨_, ts, hts, hlit⟩ := go_spec 0 fs h
    exact ⟨fs, ts, rfl, by simpa using hts, hlit⟩

/-- One field's charge without the short circuit. -/
theorem fieldsCharge_cons_le (v : Value) (g : Field) (fs : List Field) :
    fieldsCharge (g :: fs) v ≤ fieldsAll v [g] + fieldsCharge fs v := by
  obtain ⟨name, needed, s⟩ := g
  simp only [fieldsCharge, fieldsAll]
  cases hm : member v name with
  | none =>
    simp only
    rw [empty_add', empty_add']
    split
    · exact empty_le _
    · exact le_rfl' _
  | some child =>
    simp only
    rw [add_empty']
    refine add_le_add' (le_rfl' _) ?_
    split
    · exact le_rfl' _
    · exact empty_le _

theorem fieldsAll_cons (v : Value) (g : Field) (fs : List Field) :
    fieldsAll v (g :: fs) = fieldsAll v [g] + fieldsAll v fs := by
  obtain ⟨name, needed, s⟩ := g
  simp only [fieldsAll]
  rw [add_empty']

/-- A loop whose `t`-th field (required) fails stops by it. -/
theorem fieldsCharge_stop (v : Value) (name : String) (ts : Schema)
    (miss : ∀ w, member v name = some w → ¬ Denotes ts w) : ∀ (t : Nat) (fs : List Field),
    fs[t]? = some (name, true, ts) → fieldsCharge fs v ≤ fieldsAll v (fs.take (t + 1))
  | _, [], h => by simp at h
  | 0, g :: fs, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.take_succ_cons, List.take_zero, fieldsCharge, fieldsAll]
    cases hm : member v name with
    | none =>
      simp only [↓reduceIte]
      exact empty_le _
    | some child =>
      simp only
      have hn := miss child hm
      simp only [hn, ↓reduceIte]
      exact le_rfl' _
  | t + 1, g :: fs, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.take_succ_cons, fieldsAll_cons]
    exact le_trans' (fieldsCharge_cons_le v g fs)
      (add_le_add' (le_rfl' _) (fieldsCharge_stop v name ts miss t fs h))

/-- Capped prefix fields: each present one pays its `some` + its scalar's cap. -/
theorem fieldsAll_capped (v : Value) (f : Field → Option Charge)
    (hf : ∀ g c, f g = some c → ∃ k, g.2.2 = .scalar k ∧ scalarMax k = some c) :
    ∀ (gs : List Field) (cs : List Charge), gs.mapM f = some cs →
    fieldsAll v gs ≤ sum (cs.map (box1 + ·))
  | [], cs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact le_rfl' _
  | g :: gs, cs, h => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, hc, cs', hcs', rfl⟩ := h
    rw [fieldsAll_cons, List.map_cons, sum_cons']
    refine add_le_add' ?_ (fieldsAll_capped v f hf gs cs' hcs')
    obtain ⟨k, hk, hmax⟩ := hf g c hc
    obtain ⟨name, needed, s⟩ := g
    simp only at hk
    subst hk
    simp only [fieldsAll]
    rw [add_empty']
    split
    · exact add_le_add' (le_rfl' _) (scalarMax_spec hmax _)
    · exact empty_le _

@[simp] theorem rate_add_per (a b : Rate) : (a + b).per = a.per + b.per := rfl
@[simp] theorem rate_add_base (a b : Rate) : (a + b).base = a.base + b.base := rfl
@[simp] theorem rate_max_per (a b : Rate) : (a.max b).per = a.per.max b.per := rfl
@[simp] theorem rate_max_base (a b : Rate) : (a.max b).base = a.base.max b.base := rfl

/-- One tagged branch's prefix rate (the head of `prefixesRate`). -/
def prefixRate (fs : List Field) : Rate :=
  let k := tagPos (.record fs) + 1
  let caps := (fs.take k).mapM fun (_, _, s) => match s with
    | .scalar c => scalarMax c
    | _ => none
  match caps with
  | some cs => ⟨{}, sum (cs.map (box1 + ·))⟩
  | none => ⟨fieldsPer k fs, {}⟩

theorem prefixesRate_record (fs : List Field) (ss : List Schema) :
    prefixesRate (.record fs :: ss) = prefixRate fs + prefixesRate ss := rfl

/-- The field IH a branch's prefix bound needs. -/
def FieldsOK (fs : List Field) : Prop :=
  (fs.map Prod.fst).Nodup ∧
    ∀ g ∈ fs, ∀ w, Fits (schemaRate g.2.2) (canonical w).length (denotesCharge g.2.2 w)

/-- A branch whose discriminator misses pays its prefix rate. -/
theorem prefix_fits {fs : List Field} {name : String} {t : Nat} {lits : List String}
    (ht : tagOf (.record fs) = some (name, t, lits)) (hok : FieldsOK fs) (v : Value)
    (miss : ¬ ∃ x ∈ lits, member v name = some (.str x)) :
    Fits (prefixRate fs) (canonical v).length (denotesCharge (.record fs) v) := by
  obtain ⟨fs', ts, hfs, hts, hlit⟩ := tagOf_spec ht
  cases hfs
  have hpos : tagPos (.record fs) = t := by simp [tagPos, ht]
  have miss' : ∀ w, member v name = some w → ¬ Denotes ts w := by
    intro w hm hd
    obtain ⟨x, hx, rfl⟩ := hlit w hd
    exact miss ⟨x, hx, hm⟩
  cases v with
  | obj ms =>
    have hstop := fieldsCharge_stop (.obj ms) name ts miss' t fs hts
    refine fits_of_le_charge (c' := fieldsAll (.obj ms) (fs.take (t + 1))) hstop ?_
    unfold prefixRate
    simp only [hpos]
    split
    · next cs hcs =>
      have hcap := fieldsAll_capped (.obj ms) _ (by
        intro g c hg
        obtain ⟨name, needed, s⟩ := g
        cases s with
        | scalar k => exact ⟨k, rfl, hg⟩
        | _ => simp at hg) (fs.take (t + 1)) cs hcs
      show times scale _ ≤ times _ {} + times scale _
      exact le_trans' (times_mono _ hcap) (le_add_left' _ _)
    · show times scale _ ≤ times _ _ + times scale {}
      have h0 : times scale ({} : Charge) = {} := rfl
      rw [h0, add_empty']
      have hnd : ((fs.take (t + 1)).map Prod.fst).Nodup := by
        rw [List.map_take]
        exact (List.take_sublist _ _).nodup hok.1
      have hP : ∀ g ∈ fs.take (t + 1), fieldCoef g ≤ fieldsPer (t + 1) fs :=
        fieldCoef_le_fieldsPer (t + 1) fs
      have hih : ∀ g ∈ fs.take (t + 1), ∀ w,
          Fits (schemaRate g.2.2) (canonical w).length (denotesCharge g.2.2 w) :=
        fun g hg => hok.2 g (List.mem_of_mem_take hg)
      have hcost := fieldCost_sum_le ms (fs.take (t + 1)) hnd
      exact le_trans' (fieldsAll_fits (.obj ms) _ _ hP hih) (times_le_times (by omega) _)
  | _ => exact fits_empty _ _

theorem maxRate_head (b : Schema) (bs : List Schema) :
    (schemaRate b).per ≤ (maxRate (b :: bs)).per ∧ (schemaRate b).base ≤ (maxRate (b :: bs)).base :=
  ⟨le_max_left' _ _, le_max_left' _ _⟩

theorem maxRate_tail (b : Schema) (bs : List Schema) :
    (maxRate bs).per ≤ (maxRate (b :: bs)).per ∧ (maxRate bs).base ≤ (maxRate (b :: bs)).base :=
  ⟨le_max_right' _ _, le_max_right' _ _⟩

theorem mapM_tagOf_cons {b : Schema} {bs : List Schema} {infos : List (String × Nat × List String)}
    (h : (b :: bs).mapM tagOf = some infos) :
    ∃ i is, tagOf b = some i ∧ bs.mapM tagOf = some is ∧ infos = i :: is := by
  simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨i, hi, is, his, rfl⟩ := h
  exact ⟨i, is, hi, his, rfl⟩

/-- Every branch misses: each pays its prefix. -/
theorem missed_fits (v : Value) (N : String) : ∀ (bs : List Schema)
    (infos : List (String × Nat × List String)), bs.mapM tagOf = some infos →
    (∀ i ∈ infos, i.1 = N) → (∀ i ∈ infos, ¬ ∃ x ∈ i.2.2, member v N = some (.str x)) →
    (∀ b ∈ bs, ∀ fs, b = .record fs → FieldsOK fs) →
    Fits (prefixesRate bs) (canonical v).length (branchesAll v bs)
  | [], _, _, _, _, _ => fits_empty _ _
  | b :: bs, infos, h, hname, hmiss, hok => by
    obtain ⟨⟨name, t, lits⟩, is, hb, hbs, rfl⟩ := mapM_tagOf_cons h
    obtain ⟨fs, ts, rfl, _, _⟩ := tagOf_spec hb
    have hN : name = N := hname _ List.mem_cons_self
    subst hN
    rw [prefixesRate_record]
    simp only [branchesAll]
    exact fits_add (prefix_fits hb (hok _ List.mem_cons_self fs rfl) v
        (hmiss _ List.mem_cons_self))
      (missed_fits v name bs is hbs (fun i hi => hname i (List.mem_cons_of_mem _ hi))
        (fun i hi => hmiss i (List.mem_cons_of_mem _ hi))
        (fun c hc => hok c (List.mem_cons_of_mem _ hc)))

theorem fits_mono_rate {r r' : Rate} {n : Nat} {c : Charge} (h : Fits r n c)
    (hle : r.per ≤ r'.per ∧ r.base ≤ r'.base) : Fits r' n c :=
  fits_mono h hle.1 hle.2

/-- A tagged union: every branch's prefix + one whole branch. -/
theorem tagged_fits (v : Value) (N : String) : ∀ (bs : List Schema)
    (infos : List (String × Nat × List String)), bs.mapM tagOf = some infos →
    (∀ i ∈ infos, i.1 = N) → (infos.flatMap (·.2.2)).Nodup →
    (∀ b ∈ bs, Fits (schemaRate b) (canonical v).length (denotesCharge b v)) →
    (∀ b ∈ bs, ∀ fs, b = .record fs → FieldsOK fs) →
    Fits (prefixesRate bs + maxRate bs) (canonical v).length (branchesAll v bs)
  | [], _, _, _, _, _, _ => fits_empty _ _
  | b :: bs, infos, h, hname, hnd, hfull, hok => by
    obtain ⟨⟨name, t, lits⟩, is, hb, hbs, rfl⟩ := mapM_tagOf_cons h
    obtain ⟨fs, ts, rfl, _, _⟩ := tagOf_spec hb
    have hN : name = N := hname _ List.mem_cons_self
    subst hN
    simp only [List.flatMap_cons] at hnd
    have hnd' := List.nodup_append.mp hnd
    rw [prefixesRate_record]
    simp only [branchesAll]
    by_cases hit : ∃ x ∈ lits, member v name = some (.str x)
    · obtain ⟨x, hx, hm⟩ := hit
      have rest : Fits (prefixesRate bs) (canonical v).length (branchesAll v bs) :=
        missed_fits v name bs is hbs (fun i hi => hname i (List.mem_cons_of_mem _ hi))
          (by
            intro i hi ⟨y, hy, hmy⟩
            rw [hm, Option.some.injEq, Value.str.injEq] at hmy
            subst hmy
            exact hnd'.2.2 x hx x (List.mem_flatMap.mpr ⟨i, hi, hy⟩) rfl)
          (fun c hc => hok c (List.mem_cons_of_mem _ hc))
      have whole := fits_mono_rate (hfull _ List.mem_cons_self) (maxRate_head (.record fs) bs)
      have sum := fits_add rest whole
      rw [add_comm' (branchesAll v bs)] at sum
      refine fits_mono_rate sum ⟨?_, ?_⟩ <;>
        simp only [rate_add_per, rate_add_base, le_def, add_objects, add_others, add_bytes] <;>
        omega
    · have head := prefix_fits hb (hok _ List.mem_cons_self fs rfl) v hit
      have ih := tagged_fits v name bs is hbs (fun i hi => hname i (List.mem_cons_of_mem _ hi))
        hnd'.2.1 (fun c hc => hfull c (List.mem_cons_of_mem _ hc))
        (fun c hc => hok c (List.mem_cons_of_mem _ hc))
      have ih' := fits_mono_rate ih (r' := prefixesRate bs + maxRate (.record fs :: bs))
        ⟨add_le_add' (le_rfl' _) (maxRate_tail _ bs).1,
          add_le_add' (le_rfl' _) (maxRate_tail _ bs).2⟩
      have sum := fits_add head ih'
      refine fits_mono_rate sum ⟨?_, ?_⟩ <;>
        simp only [rate_add_per, rate_add_base, le_def, add_objects, add_others, add_bytes] <;>
        omega

theorem union_fits (bs : List Schema) (v : Value)
    (hfull : ∀ b ∈ bs, Fits (schemaRate b) (canonical v).length (denotesCharge b v))
    (hok : ∀ b ∈ bs, ∀ fs, b = .record fs → FieldsOK fs) :
    Fits (schemaRate (.union bs)) (canonical v).length (denotesCharge (.union bs) v) := by
  show Fits (if tagged bs then prefixesRate bs + maxRate bs else branchesRate bs) _
    (branchesCharge bs v)
  refine fits_of_le_charge (branchesCharge_le_all v bs) ?_
  split
  · next ht =>
    unfold tagged at ht
    split at ht
    · next t ts hmap =>
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
      exact tagged_fits v t.1 bs (t :: ts) hmap
        (by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | later
          · rfl
          · exact ht.1 i later)
        ht.2 hfull hok
    · exact absurd ht (by simp)
  · exact branches_fits v bs hfull

/-! ### Schema rates -/

theorem denotes_fits_aux (hsplit : ∀ s, SplitFacts s) : ∀ (n : Nat) (s : Schema),
    sizeOf s < n → wf s = true → ∀ v,
    Fits (schemaRate s) (canonical v).length (denotesCharge s v)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, s, hn, hwf, v => by
    have hle : sizeOf s ≤ n := Nat.le_of_lt_succ hn
    cases s with
    | scalar k => exact scalar_fits hsplit k v
    | array lo hi item =>
      simp only [wf] at hwf
      cases v with
      | arr xs =>
        exact array_fits lo hi item xs
          (fun x _ => denotes_fits_aux hsplit n item
            (Nat.lt_of_lt_of_le (sizeOf_item_lt lo hi item) hle) hwf x)
          (fun x _ hx => minValid_le hsplit item hwf x hx)
      | _ => exact fits_empty _ _
    | record fs =>
      simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      cases v with
      | obj ms =>
        exact fields_fits fs ms hwf.1 (fun g hg w => denotes_fits_aux hsplit n g.2.2
          (Nat.lt_of_lt_of_le (sizeOf_field_lt hg) hle) (fieldsWf_mem hwf.2 hg) w)
      | _ => exact fits_empty _ _
    | union bs =>
      simp only [wf] at hwf
      exact union_fits bs v
        (fun b hb => denotes_fits_aux hsplit n b
          (Nat.lt_of_lt_of_le (sizeOf_branch_lt hb) hle) (branchesWf_mem hwf hb) v)
        (fun b hb fs hfs => by
          subst hfs
          have hwfb := branchesWf_mem hwf hb
          simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwfb
          exact ⟨hwfb.1, fun g hg w => denotes_fits_aux hsplit n g.2.2
            (Nat.lt_trans (sizeOf_field_lt hg)
              (Nat.lt_of_lt_of_le (sizeOf_branch_lt hb) hle))
            (fieldsWf_mem hwfb.2 hg) w⟩)
    | object => exact fits_empty _ _

/-- `scale · denotesCharge s v ≤ |canonical v| · per + scale · base`. -/
theorem denotes_fits (hsplit : ∀ s, SplitFacts s) (s : Schema) (hwf : wf s = true) (v : Value) :
    Fits (schemaRate s) (canonical v).length (denotesCharge s v) :=
  denotes_fits_aux hsplit (sizeOf s + 1) s (Nat.lt_succ_self _) hwf v

theorem denotes_le (hsplit : ∀ s, SplitFacts s) (s : Schema) (hwf : wf s = true) (v : Value) :
    denotesCharge s v ≤ (schemaRate s).at (canonical v).length :=
  le_at (denotes_fits hsplit s hwf v)

/-- Every stored schema names each record's fields once. -/
theorem wf_envelope (k : Kind) : wf (envelopeSchema (payloadSchema k)) = true := by
  cases k <;> decide

/-- `String.splitOn s ":"`'s size facts hold for every string (`CostSplit`). -/
theorem splitFacts (s : String) : SplitFacts s := FvapiProof.Store.CostSplit.split_facts s

/-- Every well-formed schema's charge fits its rate at the value's printed size. -/
theorem schema_le (s : Schema) (hwf : wf s = true) (v : Value) :
    denotesCharge s v ≤ (schemaRate s).at (canonical v).length :=
  denotes_le splitFacts s hwf v

theorem schema_fits (s : Schema) (hwf : wf s = true) (v : Value) :
    Fits (schemaRate s) (canonical v).length (denotesCharge s v) :=
  denotes_fits splitFacts s hwf v

end FvapiProof.Store.CostBound




