import FvapiProof.Http.Machine
import FvapiProof.Http.Reply
import FvapiSelf.Http

/-! The claims of domain Http. -/
namespace FvapiProof.Http.Claims

open Fvapi.Http FvapiSpec.Http

theorem heads : FvapiSelf.Http.Heads := by
  refine ⟨fun _ _ _ => readHead_iff, fun text rest a b one other => ?_, fun text head is => ?_⟩
  · have less := spells_first other (rest := []) (by
      rw [List.append_nil]
      exact (at_append (Nat.le_refl _)).mpr (spells_ends one))
    have : rest = [] := by
      rw [List.length_append] at less
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [List.append_nil] at other
    exact ⟨spells_one one other, rfl⟩
  · constructor
    · obtain ⟨front, back, shape, size⟩ := spells_ends is
      have : back = [] := by
        have := congrArg List.length shape
        simp only [List.length_append] at this
        have : crlf.length = 2 := rfl
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ⟨front, by simpa using shape⟩
    · intro rest front back shape
      exact spells_first is ⟨front, back, shape, rfl⟩

theorem follows : FvapiSelf.Http.Follows := fun _ _ _ _ run => Http.follows run

theorem replies : FvapiSelf.Http.Replies :=
  ⟨replyText_said, fun _ _ _ _ lo hi some new => Http.replies lo hi some new,
    fun _ _ _ _ _ _ => goes_on⟩

theorem holds : FvapiSelf.Http.Holds := fun _ _ _ _ run => Http.holds run

end FvapiProof.Http.Claims
