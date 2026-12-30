import FvapiProof.Http.Head

/-! Where the first empty line ends (domain Http, claims `Heads`, `Follows`). -/
namespace FvapiProof.Http

open Fvapi.Http FvapiSpec.Http

theorem at_iff {text : Bytes} {n : Nat} : At text (n + 4) ↔ text[n]? = some 13 ∧
    text[n + 1]? = some 10 ∧ text[n + 2]? = some 13 ∧ text[n + 3]? = some 10 := by
  constructor
  · rintro ⟨front, back, rfl, size⟩
    obtain rfl : front.length = n := by omega
    have shape : front ++ crlf ++ crlf ++ back = front ++ 13 :: 10 :: 13 :: 10 :: back := by
      simp [crlf]
    rw [shape]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [List.getElem?_append_right (by omega)]
    · rw [Nat.sub_self]
      rfl
    all_goals
      rw [Nat.add_sub_cancel_left]
      rfl
  · rintro ⟨a, b, c, d⟩
    obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨_, b⟩ := List.getElem?_eq_some_iff.mp b
    obtain ⟨_, c⟩ := List.getElem?_eq_some_iff.mp c
    obtain ⟨_, d⟩ := List.getElem?_eq_some_iff.mp d
    refine ⟨text.take n, text.drop (n + 4), ?_, by rw [List.length_take]; omega⟩
    have : text.drop n = 13 :: 10 :: 13 :: 10 :: text.drop (n + 4) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), a, b, c, d]
    conv => lhs; rw [← List.take_append_drop n text, this]
    simp [crlf]

theorem at_four {text : Bytes} {n : Nat} (is : At text n) : 4 ≤ n ∧ n ≤ text.length := by
  obtain ⟨front, back, rfl, size⟩ := is
  simp only [List.length_append]
  have : crlf.length = 2 := rfl
  omega

/-- What comes behind changes no place that is there. -/
theorem at_append {a b : Bytes} {n : Nat} (inside : n ≤ a.length) : At (a ++ b) n ↔ At a n := by
  by_cases four : 4 ≤ n
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' four
    rw [at_iff, at_iff, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · exact ⟨fun is => absurd (at_four is).1 four, fun is => absurd (at_four is).1 four⟩

theorem ended_iff {input : Bytes} : Ended input ↔ ∃ n, n ≤ headLimit ∧ At input n :=
  ⟨fun ⟨front, back, is, short⟩ => ⟨_, short, front, back, is, rfl⟩,
    fun ⟨_, short, front, back, is, size⟩ => ⟨front, back, is, size ▸ short⟩⟩

theorem byte_there {held : ByteArray} {i : Nat} (inside : i < held.size) :
    held.data.toList[i]? = some (held[i]'inside) := by
  rw [List.getElem?_eq_getElem (by simpa using inside)]
  rfl

theorem emptyLine_some {held : ByteArray} {start stop n : Nat}
    (is : emptyLine held start stop = some n) : At held.data.toList n ∧ start + 4 ≤ n ∧
      n ≤ stop ∧ stop ≤ held.size ∧ ∀ m, start + 4 ≤ m → At held.data.toList m → n ≤ m := by
  fun_induction emptyLine held start stop with
  | case1 start inside own =>
    simp only [Option.some.injEq] at is
    subst is
    refine ⟨at_iff.mpr ?_, Nat.le_refl _, inside.1, inside.2, fun m h _ => h⟩
    rw [byte_there (by omega), byte_there (by omega), byte_there (by omega),
      byte_there (by omega), own.1, own.2.1, own.2.2.1, own.2.2.2]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | case2 start inside other ih =>
    obtain ⟨there, far, short, whole, first⟩ := ih is
    refine ⟨there, by omega, short, whole, fun m far own => ?_⟩
    by_cases here : m = start + 4
    · subst here
      have := at_iff.mp own
      rw [byte_there (by omega), byte_there (by omega), byte_there (by omega),
        byte_there (by omega)] at this
      simp only [Option.some.injEq] at this
      exact absurd this other
    · exact first m (by omega) own
  | case3 => simp at is

theorem emptyLine_none {held : ByteArray} {start stop : Nat}
    (is : emptyLine held start stop = none) (whole : stop ≤ held.size) :
    ∀ n, start + 4 ≤ n → n ≤ stop → ¬At held.data.toList n := by
  fun_induction emptyLine held start stop with
  | case1 => simp at is
  | case2 start inside other ih =>
    intro n far short own
    by_cases here : n = start + 4
    · subst here
      have := at_iff.mp own
      rw [byte_there (by omega), byte_there (by omega), byte_there (by omega),
        byte_there (by omega)] at this
      simp only [Option.some.injEq] at this
      exact absurd this other
    · exact ih is n (by omega) short own
  | case3 start inside =>
    intro n far short _
    omega

end FvapiProof.Http
