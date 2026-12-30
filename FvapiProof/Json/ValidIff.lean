import FvapiProof.Json.Valid

/-! The one-walk check takes every value that is valid by the reviewed words. -/

namespace FvapiProof.Json

open Fvapi.Json

mutual
theorem validIn_complete (d : Nat) (v : Value) (ints : FvapiSpec.Json.intsFit v = true)
    (strings : FvapiSpec.Json.stringsFit v = true) (deep : FvapiSpec.Json.depth v ≤ d)
    (keys : FvapiSpec.Json.keysAscend v = true) : validIn d v = true := by
  cases v with
  | null => simp only [validIn]
  | bool _ => simp only [validIn]
  | int n =>
    simp only [validIn]
    simp only [FvapiSpec.Json.intsFit] at ints
    exact ints
  | str s =>
    simp only [validIn]
    simp only [FvapiSpec.Json.stringsFit] at strings
    exact strings
  | arr xs =>
    simp only [FvapiSpec.Json.intsFit] at ints
    simp only [FvapiSpec.Json.stringsFit] at strings
    simp only [FvapiSpec.Json.depth] at deep
    simp only [FvapiSpec.Json.keysAscend] at keys
    cases d with
    | zero => omega
    | succ d =>
      simp only [validIn]
      exact validList_complete d xs ints strings (by omega) keys
  | obj ms =>
    simp only [FvapiSpec.Json.intsFit] at ints
    simp only [FvapiSpec.Json.stringsFit] at strings
    simp only [FvapiSpec.Json.depth] at deep
    simp only [FvapiSpec.Json.keysAscend, Bool.and_eq_true, decide_eq_true_eq] at keys
    cases d with
    | zero => omega
    | succ d =>
      simp only [validIn]
      exact validMembers_complete d none ms ints strings (by omega) keys.2 keys.1 (by simp)
theorem validList_complete (d : Nat) (vs : List Value)
    (ints : FvapiSpec.Json.intsFitList vs = true)
    (strings : FvapiSpec.Json.stringsFitList vs = true)
    (deep : FvapiSpec.Json.depthList vs ≤ d)
    (keys : FvapiSpec.Json.keysAscendList vs = true) : validList d vs = true := by
  cases vs with
  | nil => simp only [validList]
  | cons v vs =>
    simp only [FvapiSpec.Json.intsFitList, Bool.and_eq_true] at ints
    simp only [FvapiSpec.Json.stringsFitList, Bool.and_eq_true] at strings
    simp only [FvapiSpec.Json.depthList] at deep
    simp only [FvapiSpec.Json.keysAscendList, Bool.and_eq_true] at keys
    simp only [validList, Bool.and_eq_true]
    exact ⟨validIn_complete d v ints.1 strings.1 (by omega) keys.1,
      validList_complete d vs ints.2 strings.2 (by omega) keys.2⟩
theorem validMembers_complete (d : Nat) (before : Option String) (ms : List (String × Value))
    (ints : FvapiSpec.Json.intsFitMembers ms = true)
    (strings : FvapiSpec.Json.stringsFitMembers ms = true)
    (deep : FvapiSpec.Json.depthMembers ms ≤ d)
    (keys : FvapiSpec.Json.keysAscendMembers ms = true)
    (sorted : (ms.map (·.1)).Pairwise (· < ·))
    (above : ∀ b ∈ before, ∀ k ∈ ms.map (·.1), b < k) :
    validMembers d before ms = true := by
  cases ms with
  | nil => simp only [validMembers]
  | cons m ms =>
    obtain ⟨key, v⟩ := m
    simp only [FvapiSpec.Json.intsFitMembers, Bool.and_eq_true] at ints
    simp only [FvapiSpec.Json.stringsFitMembers, Bool.and_eq_true, decide_eq_true_eq] at strings
    simp only [FvapiSpec.Json.depthMembers] at deep
    simp only [FvapiSpec.Json.keysAscendMembers, Bool.and_eq_true] at keys
    obtain ⟨first, later⟩ := List.pairwise_cons.mp sorted
    simp only [validMembers, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, strings.1.1⟩, validIn_complete d v ints.1 strings.1.2 (by omega) keys.1⟩,
      validMembers_complete d (some key) ms ints.2 strings.2 (by omega) keys.2 later ?_⟩
    · cases before with
      | none => rfl
      | some b => exact decide_eq_true (above b rfl key (by simp))
    · intro b is k inside
      cases is
      exact first k inside
end

theorem valid_iff {v : Value} : valid v = true ↔ FvapiSpec.Json.Valid v :=
  ⟨valid_sound, fun ⟨ints, strings, deep, keys⟩ =>
    validIn_complete maxDepth v ints strings deep keys⟩

end FvapiProof.Json
