import FvapiSelf.Json

/-! The one-walk check implies the reviewed validity. -/

namespace FvapiProof.Json

open Fvapi.Json

mutual
theorem validIn_sound (d : Nat) (v : Value) (ok : validIn d v = true) :
    FvapiSpec.Json.intsFit v = true ∧ FvapiSpec.Json.stringsFit v = true ∧
      FvapiSpec.Json.depth v ≤ d ∧ FvapiSpec.Json.keysAscend v = true := by
  cases v with
  | null => simp [FvapiSpec.Json.intsFit, FvapiSpec.Json.stringsFit, FvapiSpec.Json.depth,
      FvapiSpec.Json.keysAscend]
  | bool _ => simp [FvapiSpec.Json.intsFit, FvapiSpec.Json.stringsFit, FvapiSpec.Json.depth,
      FvapiSpec.Json.keysAscend]
  | int n =>
    simp only [validIn] at ok
    simp only [FvapiSpec.Json.intsFit, FvapiSpec.Json.stringsFit, FvapiSpec.Json.depth,
      FvapiSpec.Json.keysAscend]
    exact ⟨ok, trivial, Nat.zero_le _, trivial⟩
  | str s =>
    simp only [validIn] at ok
    simp only [FvapiSpec.Json.intsFit, FvapiSpec.Json.stringsFit, FvapiSpec.Json.depth,
      FvapiSpec.Json.keysAscend]
    exact ⟨trivial, ok, Nat.zero_le _, trivial⟩
  | arr xs =>
    cases d with
    | zero => simp [validIn] at ok
    | succ d =>
      simp only [validIn] at ok
      obtain ⟨ints, strings, deep, keys⟩ := validList_sound d xs ok
      simp only [FvapiSpec.Json.intsFit, FvapiSpec.Json.stringsFit, FvapiSpec.Json.depth,
        FvapiSpec.Json.keysAscend]
      exact ⟨ints, strings, by omega, keys⟩
  | obj ms =>
    cases d with
    | zero => simp [validIn] at ok
    | succ d =>
      simp only [validIn] at ok
      obtain ⟨ints, strings, deep, keys, sorted, _⟩ := validMembers_sound d none ms ok
      simp only [FvapiSpec.Json.intsFit, FvapiSpec.Json.stringsFit, FvapiSpec.Json.depth,
        FvapiSpec.Json.keysAscend]
      exact ⟨ints, strings, by omega, by simp [sorted, keys]⟩
theorem validList_sound (d : Nat) (vs : List Value) (ok : validList d vs = true) :
    FvapiSpec.Json.intsFitList vs = true ∧ FvapiSpec.Json.stringsFitList vs = true ∧
      FvapiSpec.Json.depthList vs ≤ d ∧ FvapiSpec.Json.keysAscendList vs = true := by
  cases vs with
  | nil => simp [FvapiSpec.Json.intsFitList, FvapiSpec.Json.stringsFitList,
      FvapiSpec.Json.depthList, FvapiSpec.Json.keysAscendList]
  | cons v vs =>
    simp only [validList, Bool.and_eq_true] at ok
    obtain ⟨i, s, h, k⟩ := validIn_sound d v ok.1
    obtain ⟨is, ss, hs, ks⟩ := validList_sound d vs ok.2
    simp only [FvapiSpec.Json.intsFitList, FvapiSpec.Json.stringsFitList,
      FvapiSpec.Json.depthList, FvapiSpec.Json.keysAscendList, i, is, s, ss, k, ks,
      Bool.and_self, true_and, and_true]
    omega
theorem validMembers_sound (d : Nat) (before : Option String) (ms : List (String × Value))
    (ok : validMembers d before ms = true) :
    FvapiSpec.Json.intsFitMembers ms = true ∧ FvapiSpec.Json.stringsFitMembers ms = true ∧
      FvapiSpec.Json.depthMembers ms ≤ d ∧ FvapiSpec.Json.keysAscendMembers ms = true ∧
      (ms.map (·.1)).Pairwise (· < ·) ∧ ∀ b ∈ before, ∀ k ∈ ms.map (·.1), b < k := by
  cases ms with
  | nil => simp [FvapiSpec.Json.intsFitMembers, FvapiSpec.Json.stringsFitMembers,
      FvapiSpec.Json.depthMembers, FvapiSpec.Json.keysAscendMembers]
  | cons m ms =>
    obtain ⟨key, v⟩ := m
    simp only [validMembers, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨first, size⟩, head⟩, tail⟩ := ok
    obtain ⟨i, s, h, k⟩ := validIn_sound d v head
    obtain ⟨is, ss, hs, ks, sorted, above⟩ := validMembers_sound d (some key) ms tail
    have size : decide (key.utf8ByteSize ≤ FvapiSpec.Json.maxStringBytes) = true :=
      decide_eq_true size
    refine ⟨by simp [FvapiSpec.Json.intsFitMembers, i, is],
      by simp only [FvapiSpec.Json.stringsFitMembers, size, s, ss, Bool.and_self], ?_,
      by simp [FvapiSpec.Json.keysAscendMembers, k, ks], ?_, ?_⟩
    · simp only [FvapiSpec.Json.depthMembers]
      omega
    · exact List.pairwise_cons.mpr ⟨fun other inside => above key rfl other inside, sorted⟩
    · intro b is other inside
      cases before with
      | none => cases is
      | some was =>
        cases is
        have first : b < key := by simpa using first
        rcases List.mem_cons.mp inside with same | later
        · rw [same]
          exact first
        · exact String.lt_trans first (above key rfl other later)
end

theorem valid_sound {v : Value} (ok : valid v = true) : FvapiSpec.Json.Valid v :=
  validIn_sound maxDepth v ok

end FvapiProof.Json
