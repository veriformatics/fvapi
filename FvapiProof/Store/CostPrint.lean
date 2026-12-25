import FvapiProof.Store.CostBound
import FvapiProof.Json.Decode
import FvapiProof.Json.Print

/-! E-A40 slice 2a (iv): `print` of a value decoded from `n` bytes fits `printBound n`. Every
printed cell (a non-escaped string byte, a digit) and every printed byte traces to input bytes
through the grammar (`ValueP`): a cell to one input byte, a printed byte to at most 6 (a raw DEL
prints as `\u007f`); `canon` only reorders members. -/

namespace FvapiProof.Store.CostPrint

open Fvapi.Json FvapiSpec.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.Cost FvapiProof.Store.CostJson FvapiProof.Store.CostGraph
open FvapiProof.Store.CostBound

/-! ### Measures -/

mutual
/-- Cells `printExtra` allocates: unescaped string bytes + digits. -/
def cells : Value → Nat
  | .int n => (Nat.toDigits 10 n.natAbs).length
  | .str s => strCells s
  | .arr xs => cellsList xs
  | .obj ms => cellsMembers ms
  | _ => 0
def cellsList : List Value → Nat
  | [] => 0
  | v :: vs => cells v + cellsList vs
def cellsMembers : List (String × Value) → Nat
  | [] => 0
  | (k, v) :: ms => strCells k + cells v + cellsMembers ms
end

mutual
/-- Integers past `LEAN_MAX_SMALL_INT` (GMP temporaries in `pushInt`). -/
def bigs : Value → Nat
  | .int n => if n.natAbs ≤ 2147483647 then 0 else 1
  | .arr xs => bigsList xs
  | .obj ms => bigsMembers ms
  | _ => 0
def bigsList : List Value → Nat
  | [] => 0
  | v :: vs => bigs v + bigsList vs
def bigsMembers : List (String × Value) → Nat
  | [] => 0
  | (_, v) :: ms => bigs v + bigsMembers ms
end

theorem printIntCharge_le (n : Int) :
    printIntCharge n ≤ times (Nat.toDigits 10 n.natAbs).length cell +
      times (if n.natAbs ≤ 2147483647 then 0 else 1) ⟨1, 5, 72⟩ := by
  unfold printIntCharge
  by_cases hs : n.natAbs ≤ 2147483647
  · have hn : ¬ n < -2147483648 := by rcases Int.natAbs_eq n with h | h <;> omega
    have hm : ¬ n = -2147483648 := by rcases Int.natAbs_eq n with h | h <;> omega
    simp only [hs, hn, hm, ↓reduceIte]
    rw [add_empty', add_empty']
    exact le_add_right' _ _
  · simp only [hs, ↓reduceIte]
    rw [add_assoc']
    refine add_le_add' (le_rfl' _) ?_
    have h1 : times 1 ({ objects := 1, others := 5, bytes := 72 } : Charge) = ⟨1, 5, 72⟩ := rfl
    rw [h1]
    split
    · decide
    · split
      · simp only [ofNatCharge]
        decide
      · decide

mutual
theorem printExtra_le : ∀ v : Value,
    printExtra v ≤ times (cells v) cell + times (bigs v) ⟨1, 5, 72⟩
  | .null => empty_le _
  | .bool _ => empty_le _
  | .int n => by simpa only [printExtra, cells, bigs] using printIntCharge_le n
  | .str s => by
    simp only [printExtra, cells, bigs]
    exact le_add_right' _ _
  | .arr xs => by simpa only [printExtra, cells, bigs] using printListExtra_le xs
  | .obj ms => by simpa only [printExtra, cells, bigs] using printMembersExtra_le ms
theorem printListExtra_le : ∀ xs : List Value,
    printListExtra xs ≤ times (cellsList xs) cell + times (bigsList xs) ⟨1, 5, 72⟩
  | [] => empty_le _
  | v :: vs => by
    simp only [printListExtra, cellsList, bigsList]
    calc printExtra v + printListExtra vs
        ≤ (times (cells v) cell + times (bigs v) ⟨1, 5, 72⟩) +
            (times (cellsList vs) cell + times (bigsList vs) ⟨1, 5, 72⟩) :=
          add_le_add' (printExtra_le v) (printListExtra_le vs)
      _ = times (cells v + cellsList vs) cell + times (bigs v + bigsList vs) ⟨1, 5, 72⟩ := by
          rw [add_times, add_times]; ac_rfl
theorem printMembersExtra_le : ∀ ms : List (String × Value),
    printMembersExtra ms ≤ times (cellsMembers ms) cell + times (bigsMembers ms) ⟨1, 5, 72⟩
  | [] => empty_le _
  | (k, v) :: ms => by
    simp only [printMembersExtra, cellsMembers, bigsMembers]
    calc times (strCells k) cell + printExtra v + printMembersExtra ms
        ≤ times (strCells k) cell + (times (cells v) cell + times (bigs v) ⟨1, 5, 72⟩) +
            (times (cellsMembers ms) cell + times (bigsMembers ms) ⟨1, 5, 72⟩) :=
          add_le_add' (add_le_add' (le_rfl' _) (printExtra_le v)) (printMembersExtra_le ms)
      _ = times (strCells k + cells v + cellsMembers ms) cell +
            times (bigs v + bigsMembers ms) ⟨1, 5, 72⟩ := by
          rw [add_times, add_times, add_times]; ac_rfl
end

theorem toDigits_ten (n : Nat) (h : 2147483647 < n) : 10 ≤ (Nat.toDigits 10 n).length := by
  by_cases hl : (Nat.toDigits 10 n).length ≤ 9
  · have := (Nat.length_toDigits_le_iff (b := 10) (k := 9) (by decide) (by decide)).mp hl
    omega
  · omega

mutual
theorem bigs_le : ∀ v : Value, 10 * bigs v ≤ cells v
  | .null => by simp [bigs, cells]
  | .bool _ => by simp [bigs, cells]
  | .int n => by
    simp only [bigs, cells]
    split
    · omega
    · next h => have := toDigits_ten n.natAbs (by omega); omega
  | .str _ => by simp [bigs, cells]
  | .arr xs => by simpa only [bigs, cells] using bigsList_le xs
  | .obj ms => by simpa only [bigs, cells] using bigsMembers_le ms
theorem bigsList_le : ∀ xs : List Value, 10 * bigsList xs ≤ cellsList xs
  | [] => by simp [bigsList, cellsList]
  | v :: vs => by
    have := bigs_le v
    have := bigsList_le vs
    simp only [bigsList, cellsList]
    omega
theorem bigsMembers_le : ∀ ms : List (String × Value), 10 * bigsMembers ms ≤ cellsMembers ms
  | [] => by simp [bigsMembers, cellsMembers]
  | (_, v) :: ms => by
    have := bigs_le v
    have := bigsMembers_le ms
    simp only [bigsMembers, cellsMembers]
    omega
end

/-! ### Grammar: cells and printed bytes per consumed byte -/

theorem ws_le : ∀ {cs rest : List UInt8}, Ws cs rest → rest.length ≤ cs.length
  | _, _, .stop _ => Nat.le_refl _
  | _, _, .skip _ h => by have := ws_le h; simp; omega

theorem pushCharCells_le (c : Char) : pushCharCells c ≤ c.utf8Size := by
  unfold pushCharCells
  split <;> omega

theorem hex4_len : ∀ {cs : List UInt8} {n : Nat} {rest : List UInt8}, Hex4 cs n rest →
    rest.length + 4 = cs.length
  | _, _, _, .mk _ _ _ _ => by simp

theorem pushCharCells_four (c : Char) : pushCharCells c ≤ 4 :=
  Nat.le_trans (pushCharCells_le c) c.utf8Size_le_four

theorem short_cells {c : Char} (h : c.utf8Size = 1) (tail : List UInt8) (b : UInt8) :
    pushCharCells c ≤ (b :: tail).length - tail.length + 1 ∧ tail.length < (b :: tail).length := by
  have := pushCharCells_le c
  simp only [List.length_cons]
  omega

theorem escape_cells : ∀ {cs : List UInt8} {c : Char} {rest : List UInt8}, Escape cs c rest →
    pushCharCells c ≤ cs.length - rest.length + 1 ∧ rest.length < cs.length
  | _, _, _, .quote => short_cells (by decide) _ _
  | _, _, _, .backslash => short_cells (by decide) _ _
  | _, _, _, .slash => short_cells (by decide) _ _
  | _, _, _, .backspace => short_cells (by decide) _ _
  | _, _, _, .formfeed => short_cells (by decide) _ _
  | _, _, _, .newline => short_cells (by decide) _ _
  | _, _, _, .ret => short_cells (by decide) _ _
  | _, _, _, .tab => short_cells (by decide) _ _
  | _, _, _, .unit (n := n) h _ => by
    have := hex4_len h
    have := pushCharCells_four (Char.ofNat n)
    simp only [List.length_cons]
    omega
  | _, _, _, .pair h₁ h₂ _ _ _ _ => by
    have := hex4_len h₁
    have := hex4_len h₂
    simp only [List.length_cons] at *
    exact ⟨Nat.le_trans (pushCharCells_four _) (by omega), by omega⟩

theorem strBody_cells : ∀ {cs : List UInt8} {chs : List Char} {rest : List UInt8},
    StrBody cs chs rest →
    (chs.map pushCharCells).sum + rest.length + 1 ≤ cs.length
  | _, _, _, .close => by simp
  | _, _, _, .raw (c := c) _ _ _ h => by
    have := strBody_cells h
    have := pushCharCells_le c
    simp only [List.map_cons, List.sum_cons, List.length_append, String.length_utf8EncodeChar]
    omega
  | _, _, _, .esc he h => by
    have := strBody_cells h
    have := escape_cells he
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem strBody_text : ∀ {cs : List UInt8} {chs : List Char} {rest : List UInt8},
    StrBody cs chs rest →
    (chs.flatMap escapeChar).length + 1 + 6 * rest.length ≤ 6 * cs.length
  | _, _, _, .close => by simp; omega
  | _, _, _, .raw (c := c) _ _ _ h => by
    have := strBody_text h
    have := FvapiProof.Store.Formats.escape_length_le c
    have := c.utf8Size_pos
    simp only [List.flatMap_cons, List.length_append, String.length_utf8EncodeChar]
    omega
  | _, _, _, .esc (c := c) he h => by
    have := strBody_text h
    have := escape_cells he
    have := FvapiProof.Store.Formats.escape_length_le c
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem strLit_cells {cs : List UInt8} {s : String} {rest : List UInt8} (h : StrLit cs s rest) :
    strCells s + rest.length + 2 ≤ cs.length := by
  cases h with
  | mk hb =>
    have := strBody_cells hb
    simp only [strCells, String.toList_ofList, List.length_cons]
    omega

theorem strLit_text {cs : List UInt8} {s : String} {rest : List UInt8} (h : StrLit cs s rest) :
    (strText s).length + 6 * rest.length ≤ 6 * cs.length := by
  cases h with
  | mk hb =>
    have := strBody_text hb
    simp only [strText, String.toList_ofList, List.length_cons, List.length_append,
      List.length_nil]
    omega

theorem digit_le {d : UInt8} (hd : isDigit d = true) : (d - 0x30).toNat ≤ 9 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  rw [UInt8.toNat_sub_of_le _ _ hd.1]
  have h1 := UInt8.le_iff_toNat_le.mp hd.2
  have h2 : (0x39 : UInt8).toNat = 57 := rfl
  have h3 : (0x30 : UInt8).toNat = 48 := rfl
  omega

theorem digitRun_lt : ∀ {acc : Nat} {cs : List UInt8} {n : Nat} {rest : List UInt8},
    DigitRun acc cs n rest →
    n < (acc + 1) * 10 ^ (cs.length - rest.length) ∧ rest.length < cs.length
  | acc, _, _, rest, .last (d := d) hd _ => by
    have := digit_le hd
    simp only [List.length_cons, Nat.add_sub_cancel_left, Nat.pow_one]
    omega
  | acc, _, n, rest, .more (d := d) (cs := cs) hd h => by
    obtain ⟨hlt, hlen⟩ := digitRun_lt h
    have hd9 := digit_le hd
    simp only [List.length_cons]
    refine ⟨?_, by omega⟩
    have hexp : cs.length + 1 - rest.length = (cs.length - rest.length) + 1 := by omega
    rw [hexp, Nat.pow_succ]
    have hstep : 10 * acc + (d - 0x30).toNat + 1 ≤ (acc + 1) * 10 := by omega
    calc n < (10 * acc + (d - 0x30).toNat + 1) * 10 ^ (cs.length - rest.length) := hlt
      _ ≤ ((acc + 1) * 10) * 10 ^ (cs.length - rest.length) := Nat.mul_le_mul_right _ hstep
      _ = (acc + 1) * (10 ^ (cs.length - rest.length) * 10) := by
          rw [Nat.mul_assoc, Nat.mul_comm 10]

theorem intLit_len {cs : List UInt8} {n : Int} {rest : List UInt8} (h : IntLit cs n rest) :
    (Nat.toDigits 10 n.natAbs).length + (if n < 0 then 1 else 0) + rest.length ≤
      cs.length := by
  cases h with
  | zero =>
    have h0 : (Nat.toDigits 10 0).length = 1 := by decide
    simp only [Int.natAbs_zero, h0, Int.lt_irrefl, ↓reduceIte, List.length_cons]
    omega
  | @pos d cs' _ m _ _ hr _ =>
    obtain ⟨hlt, hlen⟩ := digitRun_lt hr
    have hd := (Nat.length_toDigits_le_iff (b := 10) (n := m)
      (k := (d :: cs').length - rest.length) (by decide) (by omega)).mpr (by simpa using hlt)
    have hneg : ¬ ((m : Int) < 0) := by omega
    simp only [Int.natAbs_natCast, hneg, ↓reduceIte]
    omega
  | @neg d cs' _ m _ _ hr _ =>
    obtain ⟨hlt, hlen⟩ := digitRun_lt hr
    have hd := (Nat.length_toDigits_le_iff (b := 10) (n := m)
      (k := (d :: cs').length - rest.length) (by decide) (by omega)).mpr (by simpa using hlt)
    simp only [Int.natAbs_neg, Int.natAbs_natCast, List.length_cons] at *
    split <;> omega

theorem canonicalList_cons_le (v : Value) (vs : List Value) :
    (canonicalList (v :: vs)).length ≤ (canonical v).length + 1 + (canonicalList vs).length := by
  cases vs with
  | nil => simp [canonicalList]
  | cons w ws => simp [canonicalList]; omega

theorem canonicalMembers_cons_le (k : String) (v : Value) (ms : List (String × Value)) :
    (canonicalMembers ((k, v) :: ms)).length ≤
      (strText k).length + 1 + (canonical v).length + 1 + (canonicalMembers ms).length := by
  cases ms with
  | nil => simp [canonicalMembers]; omega
  | cons m ms' => obtain ⟨k', v'⟩ := m; simp [canonicalMembers]; omega

mutual
theorem valueP_cells : ∀ {cs : List UInt8} {v : Value} {rest : List UInt8}, ValueP cs v rest →
    cells v + rest.length ≤ cs.length
  | _, _, _, .nullLit => by simp [cells]; omega
  | _, _, _, .trueLit => by simp [cells]; omega
  | _, _, _, .falseLit => by simp [cells]; omega
  | _, _, _, .int h => by have := intLit_len h; simp only [cells]; omega
  | _, _, _, .str h => by have := strLit_cells h; simp only [cells]; omega
  | _, _, _, .arrEmpty h => by
    have := ws_le h
    simp only [cells, cellsList, List.length_cons] at *
    omega
  | _, _, _, .arr hw he => by
    have := ws_le hw
    have := elems_cells he
    simp only [cells, List.length_cons]
    omega
  | _, _, _, .objEmpty h => by
    have := ws_le h
    simp only [cells, cellsMembers, List.length_cons] at *
    omega
  | _, _, _, .obj hw hm => by
    have := ws_le hw
    have := members_cells hm
    simp only [cells, List.length_cons]
    omega
theorem elems_cells : ∀ {cs : List UInt8} {xs : List Value} {rest : List UInt8},
    Elems cs xs rest → cellsList xs + rest.length + 1 ≤ cs.length
  | _, _, _, .last hv hw => by
    have := valueP_cells hv
    have := ws_le hw
    simp only [cellsList, List.length_cons] at *
    omega
  | _, _, _, .cons hv hw hw' he => by
    have := valueP_cells hv
    have := ws_le hw
    have := ws_le hw'
    have := elems_cells he
    simp only [cellsList, List.length_cons] at *
    omega
theorem members_cells : ∀ {cs : List UInt8} {ms : List (String × Value)} {rest : List UInt8},
    Members cs ms rest → cellsMembers ms + rest.length + 1 ≤ cs.length
  | _, _, _, .last hk hw₁ hw₂ hv hw₃ => by
    have := strLit_cells hk
    have := ws_le hw₁
    have := ws_le hw₂
    have := valueP_cells hv
    have := ws_le hw₃
    simp only [cellsMembers, List.length_cons] at *
    omega
  | _, _, _, .cons hk hw₁ hw₂ hv hw₃ hw₄ hm => by
    have := strLit_cells hk
    have := ws_le hw₁
    have := ws_le hw₂
    have := valueP_cells hv
    have := ws_le hw₃
    have := ws_le hw₄
    have := members_cells hm
    simp only [cellsMembers, List.length_cons] at *
    omega
end

mutual
theorem valueP_text : ∀ {cs : List UInt8} {v : Value} {rest : List UInt8}, ValueP cs v rest →
    (canonical v).length + 6 * rest.length ≤ 6 * cs.length
  | _, _, _, .nullLit => by simp [canonical]; omega
  | _, _, _, .trueLit => by simp [canonical]; omega
  | _, _, _, .falseLit => by simp [canonical]; omega
  | _, _, _, .int h => by
    have := intLit_len h
    simp only [canonical, intText, List.length_append, List.length_map]
    split <;> simp_all <;> omega
  | _, _, _, .str h => by simpa only [canonical] using strLit_text h
  | _, _, _, .arrEmpty h => by
    have := ws_le h
    simp only [canonical, canonicalList, List.length_cons, List.length_append,
      List.length_nil] at *
    omega
  | _, _, _, .arr hw he => by
    have := ws_le hw
    have := elems_text he
    simp only [canonical, List.length_cons, List.length_append, List.length_nil]
    omega
  | _, _, _, .objEmpty h => by
    have := ws_le h
    simp only [canonical, canonicalMembers, List.length_cons, List.length_append,
      List.length_nil] at *
    omega
  | _, _, _, .obj hw hm => by
    have := ws_le hw
    have := members_text hm
    simp only [canonical, List.length_cons, List.length_append, List.length_nil]
    omega
theorem elems_text : ∀ {cs : List UInt8} {xs : List Value} {rest : List UInt8},
    Elems cs xs rest → (canonicalList xs).length + 1 + 6 * rest.length ≤ 6 * cs.length
  | _, _, _, .last hv hw => by
    have := valueP_text hv
    have := ws_le hw
    simp only [canonicalList, List.length_cons] at *
    omega
  | _, _, _, .cons (v := v) (vs := vs) hv hw hw' he => by
    have := valueP_text hv
    have := ws_le hw
    have := ws_le hw'
    have := elems_text he
    have := canonicalList_cons_le v vs
    simp only [List.length_cons] at *
    omega
theorem members_text : ∀ {cs : List UInt8} {ms : List (String × Value)} {rest : List UInt8},
    Members cs ms rest → (canonicalMembers ms).length + 1 + 6 * rest.length ≤ 6 * cs.length
  | _, _, _, .last hk hw₁ hw₂ hv hw₃ => by
    have := strLit_text hk
    have := ws_le hw₁
    have := ws_le hw₂
    have := valueP_text hv
    have := ws_le hw₃
    simp only [canonicalMembers, List.length_cons, List.length_append] at *
    omega
  | _, _, _, .cons (k := k) (v := v) (ms := ms) hk hw₁ hw₂ hv hw₃ hw₄ hm => by
    have := strLit_text hk
    have := ws_le hw₁
    have := ws_le hw₂
    have := valueP_text hv
    have := ws_le hw₃
    have := ws_le hw₄
    have := members_text hm
    have := canonicalMembers_cons_le k v ms
    simp only [List.length_cons] at *
    omega
end

/-! ### `FvapiSpec.Json.canon` reorders members alone -/

theorem cellsMembers_eq : ∀ ms : List (String × Value),
    cellsMembers ms = (ms.map fun kv => strCells kv.1 + cells kv.2).sum
  | [] => rfl
  | (k, v) :: ms => by
    simp only [cellsMembers, List.map_cons, List.sum_cons, cellsMembers_eq ms]

theorem bigsMembers_eq : ∀ ms : List (String × Value),
    bigsMembers ms = (ms.map fun kv => bigs kv.2).sum
  | [] => rfl
  | (k, v) :: ms => by simp only [bigsMembers, List.map_cons, List.sum_cons, bigsMembers_eq ms]

mutual
theorem canon_measures : ∀ v : Value, cells (FvapiSpec.Json.canon v) = cells v ∧
    bigs (FvapiSpec.Json.canon v) = bigs v ∧
    (canonical (FvapiSpec.Json.canon v)).length = (canonical v).length
  | .null => ⟨rfl, rfl, rfl⟩
  | .bool _ => ⟨rfl, rfl, rfl⟩
  | .int _ => ⟨rfl, rfl, rfl⟩
  | .str _ => ⟨rfl, rfl, rfl⟩
  | .arr xs => by
    obtain ⟨h₁, h₂, h₃⟩ := canonList_measures xs
    simp only [FvapiSpec.Json.canon, cells, bigs, canonical, List.length_cons, List.length_append,
      h₁, h₂, h₃,
      and_self]
  | .obj ms => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := canonMembers_measures ms
    have hp := List.mergeSort_perm (FvapiSpec.Json.canonMembers ms)
      (fun a b => Decidable.decide (a.1 ≤ b.1))
    simp only [FvapiSpec.Json.canon, cells, bigs, canonical, List.length_cons, List.length_append,
      List.length_nil, cellsMembers_eq, bigsMembers_eq,
      FvapiProof.Store.Formats.canonical_members_length]
    refine ⟨?_, ?_, ?_⟩
    · rw [(hp.map _).sum_nat, h₁]
    · rw [(hp.map _).sum_nat, h₂]
    · rw [(hp.map _).sum_nat, hp.length_eq, h₃, h₄]
theorem canonList_measures : ∀ xs : List Value,
    cellsList (FvapiSpec.Json.canonList xs) = cellsList xs ∧
    bigsList (FvapiSpec.Json.canonList xs) = bigsList xs ∧
    (canonicalList (FvapiSpec.Json.canonList xs)).length = (canonicalList xs).length
  | [] => ⟨rfl, rfl, rfl⟩
  | v :: vs => by
    obtain ⟨h₁, h₂, h₃⟩ := canon_measures v
    obtain ⟨h₄, h₅, h₆⟩ := canonList_measures vs
    have hlen : ∀ ys : List Value, (FvapiSpec.Json.canonList ys).length = ys.length := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih => simp [FvapiSpec.Json.canonList, ih]
    refine ⟨by simp only [FvapiSpec.Json.canonList, cellsList, h₁, h₄],
      by simp only [FvapiSpec.Json.canonList, bigsList, h₂, h₅], ?_⟩
    rw [canonicalList_length, canonicalList_length]
    rw [canonicalList_length, canonicalList_length] at h₆
    simp only [FvapiSpec.Json.canonList, List.map_cons, List.sum_cons, List.length_cons, h₃,
      hlen] at h₆ ⊢
    omega
theorem canonMembers_measures : ∀ ms : List (String × Value),
    ((FvapiSpec.Json.canonMembers ms).map fun kv => strCells kv.1 + cells kv.2) =
      (ms.map fun kv => strCells kv.1 + cells kv.2) ∧
    ((FvapiSpec.Json.canonMembers ms).map fun kv => bigs kv.2) = (ms.map fun kv => bigs kv.2) ∧
    ((FvapiSpec.Json.canonMembers ms).map FvapiProof.Store.Formats.memberCost) =
      (ms.map FvapiProof.Store.Formats.memberCost) ∧
    (FvapiSpec.Json.canonMembers ms).length = ms.length
  | [] => ⟨rfl, rfl, rfl, rfl⟩
  | (k, v) :: ms => by
    obtain ⟨h₁, h₂, h₃⟩ := canon_measures v
    obtain ⟨h₄, h₅, h₆, h₇⟩ := canonMembers_measures ms
    simp only [FvapiSpec.Json.canonMembers, List.map_cons, List.length_cons, h₁, h₂, h₄, h₅, h₆, h₇,
      FvapiProof.Store.Formats.memberCost, h₃, and_self]
end

/-! ### Decoded values -/

theorem decoded_text {b : ByteArray} {w : Value} (h : decode b = .ok w) :
    ∃ v, w = FvapiSpec.Json.canon v ∧ Text b.data.toList v := by
  have ho := (FvapiProof.Json.decode_exact b (.ok w)).mp h
  cases ho with
  | ok _ ht _ _ => exact ⟨_, rfl, ht⟩

theorem decoded_measures {b : ByteArray} {w : Value} (h : decode b = .ok w) :
    cells w ≤ b.size ∧ (canonical w).length ≤ 6 * b.size := by
  obtain ⟨v, rfl, r₁, r₂, hw₁, hv, hw₂⟩ := decoded_text h
  obtain ⟨hc, _, ht⟩ := canon_measures v
  have h₁ := ws_le hw₁
  have h₂ := valueP_cells hv
  have h₃ := valueP_text hv
  have hsize : b.data.toList.length = b.size := Array.length_toList
  rw [hc, ht]
  omega

/-! ### The print bound -/

theorem toByteArrayCharge_go_mono {n m : Nat} (h : n ≤ m) (cap held : Nat) :
    toByteArrayCharge.go n cap held ≤ toByteArrayCharge.go m cap held := by
  conv => lhs; rw [toByteArrayCharge.go]
  conv => rhs; rw [toByteArrayCharge.go]
  by_cases hm : held < m
  · simp only [hm, ↓reduceIte]
    by_cases hn : held < n
    · simp only [hn, ↓reduceIte]
      split
      · exact toByteArrayCharge_go_mono h cap (held + 1)
      · exact add_le_add' (le_rfl' _) (toByteArrayCharge_go_mono h _ (held + 1))
    · simp only [hn, ↓reduceIte]
      exact empty_le _
  · have hn : ¬ held < n := by omega
    simp only [hm, hn, ↓reduceIte]
    exact le_rfl' _
termination_by m - held

theorem toByteArrayCharge_mono {n m : Nat} (h : n ≤ m) :
    toByteArrayCharge n ≤ toByteArrayCharge m :=
  toByteArrayCharge_go_mono h 0 0

/-- `print` of a value decoded from `b` fits `printBound |b|`. -/
theorem print_le {b : ByteArray} {w : Value} (h : decode b = .ok w) :
    printCharge w ≤ printBound b.size := by
  obtain ⟨hc, ht⟩ := decoded_measures h
  have hb := bigs_le w
  have hsize : (print w).size = (canonical w).length := by
    have := congrArg List.length (FvapiProof.Json.print_exact w)
    rw [Array.length_toList] at this
    exact this
  unfold printCharge printBound
  refine add_le_add' (by rw [hsize]; exact toByteArrayCharge_mono (by unfold printedBound; omega))
    (le_trans' (printExtra_le w) (le_at ?_))
  show times scale _ ≤ times b.size (perBytes ⟨11, 5, 312⟩ 10) + times scale ⟨1, 6, 80⟩
  simp only [perBytes, scale, le_def, add_objects, add_others, add_bytes, times_objects,
    times_others, times_bytes, ceilDiv_objects, ceilDiv_others, ceilDiv_bytes, cell_objects,
    cell_others, cell_bytes]
  omega

end FvapiProof.Store.CostPrint


