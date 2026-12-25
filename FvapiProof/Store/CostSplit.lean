/-! E-A40 slice 2a (iv): size facts of `String.splitOn s ":"` (legacy `splitOnAux`), which the
`digest`/`profileId` scalar charges read: the parts + one separator each fit the string's bytes
+ 1. A part ends at a `:` that `Pos.Raw.get` found, so at a character boundary, and starts at a
boundary; `Pos.Raw.extract` between boundaries copies exactly the characters between them. -/

namespace FvapiProof.Store.CostSplit

open String

/-- Bytes of the first `k` characters. -/
def pre (cs : List Char) (k : Nat) : Nat := ((cs.take k).map Char.utf8Size).sum

theorem utf8_sum (s : String) : s.utf8ByteSize = (s.toList.map Char.utf8Size).sum := by
  have size := congrArg ByteArray.size (String.utf8Encode_toList (b := s))
  have encoded : (s.toList.flatMap String.utf8EncodeChar).length = s.utf8ByteSize := by
    simpa [List.utf8Encode] using size
  rw [← encoded, List.length_flatMap]
  simp only [String.length_utf8EncodeChar]

theorem pre_succ_cons (c : Char) (cs : List Char) (k : Nat) :
    pre (c :: cs) (k + 1) = c.utf8Size + pre cs k := by
  simp [pre, List.take_succ_cons]

theorem pre_zero (cs : List Char) : pre cs 0 = 0 := by simp [pre]

theorem pre_le_sum (cs : List Char) (k : Nat) : pre cs k ≤ (cs.map Char.utf8Size).sum := by
  have h := List.take_append_drop k cs
  have : (cs.map Char.utf8Size).sum =
      ((cs.take k).map Char.utf8Size).sum + ((cs.drop k).map Char.utf8Size).sum := by
    conv => lhs; rw [← h]
    rw [List.map_append, List.sum_append]
  unfold pre
  omega

/-- A colon found by `get` sits at a character boundary. -/
theorem getAux_colon : ∀ (cs : List Char) (pos p : Pos.Raw),
    Pos.Raw.utf8GetAux cs pos p = ':' →
    ∃ k, k < cs.length ∧ p.byteIdx = pos.byteIdx + pre cs k ∧ cs[k]? = some ':'
  | [], pos, p, h => by
    simp only [Pos.Raw.utf8GetAux] at h
    exact absurd h (by decide)
  | c :: cs, pos, p, h => by
    simp only [Pos.Raw.utf8GetAux] at h
    split at h
    · next he =>
      subst he
      exact ⟨0, by simp, by simp [pre_zero], by simp [h]⟩
    · obtain ⟨k, hk, hp, hc⟩ := getAux_colon cs (pos + c) p h
      refine ⟨k + 1, by simp; omega, ?_, by simpa using hc⟩
      rw [hp, pre_succ_cons, Pos.Raw.byteIdx_add_char]
      omega

theorem pos_ne {i e : Pos.Raw} (h : i.byteIdx ≠ e.byteIdx) : i ≠ e := by
  intro he
  exact h (congrArg Pos.Raw.byteIdx he)

theorem pos_eq {i e : Pos.Raw} (h : i.byteIdx = e.byteIdx) : i = e := by
  cases i
  cases e
  simp only at h
  subst h
  rfl

/-- `go₂` from a boundary stops at a later boundary: the characters between them. -/
theorem go₂_take : ∀ (cs : List Char) (i e : Pos.Raw) (k : Nat), k ≤ cs.length →
    e.byteIdx = i.byteIdx + pre cs k → Pos.Raw.extract.go₂ cs i e = cs.take k
  | [], _, _, _, _, _ => by simp [Pos.Raw.extract.go₂]
  | c :: cs, i, e, 0, _, he => by
    simp only [pre_zero, Nat.add_zero] at he
    simp [Pos.Raw.extract.go₂, pos_eq he.symm]
  | c :: cs, i, e, k + 1, hk, he => by
    rw [pre_succ_cons] at he
    have hpos := c.utf8Size_pos
    simp only [Pos.Raw.extract.go₂, pos_ne (show i.byteIdx ≠ e.byteIdx by omega), ↓reduceIte,
      List.take_succ_cons]
    congr 1
    apply go₂_take cs (i + c) e k (by simp at hk; omega)
    rw [Pos.Raw.byteIdx_add_char]
    omega

/-- `go₂` takes a prefix of its list. -/
theorem go₂_prefix : ∀ (cs : List Char) (i e : Pos.Raw), Pos.Raw.extract.go₂ cs i e <+: cs
  | [], _, _ => by simp [Pos.Raw.extract.go₂]
  | c :: cs, i, e => by
    simp only [Pos.Raw.extract.go₂]
    split
    · exact List.nil_prefix
    · obtain ⟨t, ht⟩ := go₂_prefix cs (i + c) e
      exact ⟨t, by simp [ht]⟩

/-- `go₁` either never meets `b` or meets it at a boundary. -/
theorem go₁_cases : ∀ (cs : List Char) (i b e : Pos.Raw),
    Pos.Raw.extract.go₁ cs i b e = [] ∨
      ∃ k, k ≤ cs.length ∧ b.byteIdx = i.byteIdx + pre cs k ∧
        Pos.Raw.extract.go₁ cs i b e = Pos.Raw.extract.go₂ (cs.drop k) b e
  | [], _, _, _ => by simp [Pos.Raw.extract.go₁]
  | c :: cs, i, b, e => by
    simp only [Pos.Raw.extract.go₁]
    split
    · next hb =>
      subst hb
      exact Or.inr ⟨0, by simp, by simp [pre_zero], by simp⟩
    · rcases go₁_cases cs (i + c) b e with h | ⟨k, hk, hb, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨k + 1, by simp; omega, ?_, by simpa using h⟩
        rw [pre_succ_cons, hb, Pos.Raw.byteIdx_add_char]
        omega

/-- `go₁` meets a boundary `b` there. -/
theorem go₁_at : ∀ (cs : List Char) (i b e : Pos.Raw) (k : Nat), k ≤ cs.length →
    b.byteIdx = i.byteIdx + pre cs k →
    Pos.Raw.extract.go₁ cs i b e = Pos.Raw.extract.go₂ (cs.drop k) b e
  | [], _, _, _, _, _, _ => by simp [Pos.Raw.extract.go₁, Pos.Raw.extract.go₂]
  | c :: cs, i, b, e, 0, _, hb => by
    simp only [pre_zero, Nat.add_zero] at hb
    simp [Pos.Raw.extract.go₁, pos_eq hb.symm]
  | c :: cs, i, b, e, k + 1, hk, hb => by
    rw [pre_succ_cons] at hb
    have hpos := c.utf8Size_pos
    simp only [Pos.Raw.extract.go₁, pos_ne (show i.byteIdx ≠ b.byteIdx by omega), ↓reduceIte,
      List.drop_succ_cons]
    apply go₁_at cs (i + c) b e k (by simp at hk; omega)
    rw [Pos.Raw.byteIdx_add_char]
    omega

theorem prefix_sum_le {xs ys : List Char} (h : xs <+: ys) :
    (xs.map Char.utf8Size).sum ≤ (ys.map Char.utf8Size).sum := by
  obtain ⟨zs, rfl⟩ := h
  simp

theorem drop_sum (cs : List Char) (k : Nat) :
    ((cs.drop k).map Char.utf8Size).sum = (cs.map Char.utf8Size).sum - pre cs k := by
  have h := List.take_append_drop k cs
  have : (cs.map Char.utf8Size).sum =
      ((cs.take k).map Char.utf8Size).sum + ((cs.drop k).map Char.utf8Size).sum := by
    conv => lhs; rw [← h]
    rw [List.map_append, List.sum_append]
  unfold pre
  omega

/-- Any extract holds at most the bytes after its start. -/
theorem extract_le_rest (s : String) (b e : Pos.Raw) :
    (b.extract s e).utf8ByteSize ≤ s.utf8ByteSize - b.byteIdx := by
  show (if e.byteIdx ≤ b.byteIdx then "" else
    ofList (Pos.Raw.extract.go₁ s.toList 0 b e)).utf8ByteSize ≤ _
  split
  · simp
  · rw [utf8_sum, String.toList_ofList, utf8_sum s]
    rcases go₁_cases s.toList 0 b e with h | ⟨k, _, hb, h⟩
    · rw [h]
      simp
    · rw [h]
      have hp := prefix_sum_le (go₂_prefix (s.toList.drop k) b e)
      rw [drop_sum] at hp
      simp only [Pos.Raw.byteIdx_zero, Nat.zero_add] at hb
      omega

theorem pre_mono : ∀ (cs : List Char) (a c : Nat), a < c → c ≤ cs.length →
    pre cs a < pre cs c
  | [], _, _, h, hc => by simp at hc; omega
  | x :: cs, 0, c + 1, _, _ => by
    have := x.utf8Size_pos
    rw [pre_zero, pre_succ_cons]
    omega
  | x :: cs, a + 1, c + 1, h, hc => by
    rw [pre_succ_cons, pre_succ_cons]
    have := pre_mono cs a c (by omega) (by simp at hc; omega)
    omega
  | _ :: _, _ + 1, 0, h, _ => by omega
  | _ :: _, 0, 0, h, _ => by omega

theorem pre_drop : ∀ (cs : List Char) (a c : Nat), a ≤ c →
    pre (cs.drop a) (c - a) = pre cs c - pre cs a
  | [], a, c, _ => by simp [pre]
  | x :: cs, 0, c, _ => by simp [pre_zero]
  | x :: cs, a + 1, c + 1, h => by
    rw [List.drop_succ_cons, pre_succ_cons, pre_succ_cons,
      show c + 1 - (a + 1) = c - a by omega, pre_drop cs a c (by omega)]
    omega
  | x :: cs, a + 1, 0, h => by omega

theorem pre_succ_get : ∀ (cs : List Char) (k : Nat) (c : Char), cs[k]? = some c →
    pre cs (k + 1) = pre cs k + c.utf8Size
  | [], _, _, h => by simp at h
  | x :: cs, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [pre_succ_cons, pre_zero, pre_zero]
    omega
  | x :: cs, k + 1, c, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [pre_succ_cons, pre_succ_cons, pre_succ_get cs k c h]
    omega

/-- An extract between boundaries holds exactly the bytes between them. -/
theorem extract_between (s : String) (b e : Pos.Raw) (kb ke : Nat) (hke : ke ≤ s.toList.length)
    (hb : b.byteIdx = pre s.toList kb) (he : e.byteIdx = pre s.toList ke) :
    (b.extract s e).utf8ByteSize ≤ e.byteIdx - b.byteIdx := by
  show (if e.byteIdx ≤ b.byteIdx then "" else
    ofList (Pos.Raw.extract.go₁ s.toList 0 b e)).utf8ByteSize ≤ _
  split
  · simp
  · next hlt =>
    have hk : kb < ke := by
      by_cases hkk : kb < ke
      · exact hkk
      · by_cases heq : kb = ke
        · subst heq; omega
        · have := pre_mono s.toList ke kb (by omega) (by
            by_cases hkb : kb ≤ s.toList.length
            · exact hkb
            · exfalso
              have h1 := pre_le_sum s.toList kb
              have h2 : pre s.toList kb = (s.toList.map Char.utf8Size).sum := by
                unfold pre
                rw [List.take_of_length_le (by omega)]
              have h3 := pre_le_sum s.toList ke
              omega)
          omega
    rw [utf8_sum, String.toList_ofList,
      go₁_at s.toList 0 b e kb (by omega) (by simp [hb]),
      go₂_take (s.toList.drop kb) b e (ke - kb) (by simp; omega)
        (by rw [pre_drop s.toList kb ke (by omega)]; omega)]
    show pre (s.toList.drop kb) (ke - kb) ≤ _
    rw [pre_drop s.toList kb ke (by omega)]
    omega

/-- The legacy `splitOnAux s ":"` loop from a boundary `b`: the parts so far (+ one separator
each) fit `b`, the rest of the string the rest. -/
theorem loop (s : String) : ∀ (m : Nat) (b i : Pos.Raw) (r : List String),
    s.utf8ByteSize - i.byteIdx < m → b.byteIdx ≤ i.byteIdx →
    (∃ kb, kb ≤ s.toList.length ∧ b.byteIdx = pre s.toList kb) →
    (r.map fun p => p.utf8ByteSize + 1).sum ≤ b.byteIdx →
    ((String.splitOnAux s ":" b i 0 r).map fun p => p.utf8ByteSize + 1).sum ≤
      s.utf8ByteSize + 1
  | 0, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, b, i, r, hm, hbi, ⟨kb, hkb, hb⟩, hr => by
    have hu := utf8_sum s
    have hbu := pre_le_sum s.toList kb
    rw [String.splitOnAux.eq_1]
    by_cases hend : i.atEnd s = true
    · simp only [hend, ↓reduceIte, List.map_reverse, List.sum_reverse, List.map_cons,
        List.sum_cons]
      have := extract_le_rest s b i
      omega
    · simp only [hend, Bool.false_eq_true, ↓reduceIte]
      have hlt : i.byteIdx < s.utf8ByteSize := by
        simp only [Pos.Raw.atEnd, decide_eq_true_eq] at hend
        omega
      have hcolon : (0 : Pos.Raw).get ":" = ':' := by decide
      rw [hcolon]
      by_cases hc : i.get s = ':'
      · have hcol1 : (':' : Char).utf8Size = 1 := by decide
        have hnext : i.next s = ⟨i.byteIdx + 1⟩ := by
          apply pos_eq
          simp only [Pos.Raw.next, hc, Pos.Raw.byteIdx_add_char, hcol1]
        have hj : (0 : Pos.Raw).next ":" = ⟨1⟩ := by decide
        have hjend : (⟨1⟩ : Pos.Raw).atEnd ":" = true := by decide
        simp only [hc, beq_self_eq_true, ↓reduceIte, hnext, hj, hjend]
        have hunoff : (⟨i.byteIdx + 1⟩ : Pos.Raw).unoffsetBy ⟨1⟩ = i := by
          apply pos_eq
          simp
        rw [hunoff]
        obtain ⟨k, hk, hi, hck⟩ := getAux_colon s.toList 0 i hc
        simp only [Pos.Raw.byteIdx_zero, Nat.zero_add] at hi
        have hsucc := pre_succ_get s.toList k ':' hck
        have hcol : (':' : Char).utf8Size = 1 := by decide
        have hext := extract_between s b i kb k (by omega) hb hi
        apply loop s m ⟨i.byteIdx + 1⟩ ⟨i.byteIdx + 1⟩ _ (by simp; omega) (Nat.le_refl _)
          ⟨k + 1, by omega, by simp; omega⟩
        simp only [List.map_cons, List.sum_cons]
        omega
      · have hne : (i.get s == ':') = false := by simpa using hc
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hunoff : i.unoffsetBy 0 = i := by
          apply pos_eq
          simp
        rw [hunoff]
        have hstep : i.byteIdx + 1 ≤ (i.next s).byteIdx := by
          have := (i.get s).utf8Size_pos
          simp only [Pos.Raw.next, Pos.Raw.byteIdx_add_char]
          omega
        exact loop s m b (i.next s) r (by omega) (by omega) ⟨kb, hkb, hb⟩ hr

/-- `String.splitOn s ":"`: the parts + one separator each fit the string's bytes + 1. -/
theorem split_facts (s : String) :
    ((s.splitOn ":").map fun part => part.utf8ByteSize + 1).sum ≤ s.utf8ByteSize + 1 := by
  have hsep : (":" == "") = false := by decide
  simp only [String.splitOn, hsep, Bool.false_eq_true, ↓reduceIte]
  exact loop s (s.utf8ByteSize + 1) 0 0 [] (by simp) (Nat.le_refl _)
    ⟨0, Nat.zero_le _, by simp [pre_zero]⟩ (by simp)

end FvapiProof.Store.CostSplit
