import FvapiProof.Http.Head

/-! What a head says of its message + where a head ends, against the reviewed text (domain Http,
claim `Heads`). -/
namespace FvapiProof.Http

open Fvapi.Http FvapiSpec.Http

/-! ## Words between commas -/

theorem blank_lower (b : UInt8) : blank (if 65 ≤ b && b ≤ 90 then b + 32 else b) = blank b := by
  by_cases own : (65 ≤ b && b ≤ 90) = true
  · rw [ite_eq_left own]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at own
    have big : (b + 32).toNat = b.toNat + 32 := by
      rw [UInt8.toNat_add]
      have : (90 : UInt8).toNat = 90 := rfl
      have : (32 : UInt8).toNat = 32 := rfl
      omega
    have not : ∀ c d : UInt8, 32 < c.toNat → d.toNat ≤ 32 → decide (c = d) = false := by
      intro c d far near
      simp only [decide_eq_false_iff_not]
      rintro rfl
      omega
    have : (65 : UInt8).toNat = 65 := rfl
    simp only [blank]
    rw [not _ 32 (by omega) (by decide), not _ 9 (by omega) (by decide),
      not _ 32 (by omega) (by decide), not _ 9 (by omega) (by decide)]
  · rw [ite_eq_right own]

theorem lower_ends (text : Bytes) : (lower text).head?.any blank = text.head?.any blank ∧
    (lower text).getLast?.any blank = text.getLast?.any blank := by
  simp only [lower, List.head?_map, List.getLast?_map, Option.any_map, blank_lower, and_self]

theorem named_iff {values : List Bytes} {word : String}
    (first : ¬(ascii word).head?.any blank) (last : ¬(ascii word).getLast?.any blank) :
    named values word ↔ Names values word := by
  simp only [named, Names, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨text, there, member, inside, is⟩
    obtain ⟨before, after, split, front, back, _, _⟩ := trim_split member
    exact ⟨text, there, member, inside, before, trim member, after, split, front, back, is⟩
  · rintro ⟨text, there, member, inside, before, own, after, split, front, back, is⟩
    refine ⟨text, there, member, inside, ?_⟩
    rw [← is, (lower_ends own).1] at first
    rw [← is, (lower_ends own).2] at last
    rw [split, trim_of front back first last, is]

/-! ## The frame -/

theorem length_iff {values : List Bytes} {n : Nat} : length? values = some n ↔
    (values = [] ∧ n = 0) ∨
      ∃ digits, values = [digits] ∧ digits ≠ [] ∧ digits.all digit ∧ n = number digits := by
  unfold length?
  split
  · refine ⟨fun is => .inl ⟨rfl, (Option.some.inj is).symm⟩, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨_, no, _⟩)
    · rfl
    · simp at no
  · rename_i digits
    split
    · rename_i fine
      simp only [Option.some.injEq, List.cons.injEq, reduceCtorEq, and_true, false_and, false_or]
      exact ⟨fun is => ⟨digits, rfl, fine.1, fine.2, is.symm⟩, fun ⟨_, same, _, _, is⟩ => by
        rw [is, same]⟩
    · rename_i bad
      simp only [reduceCtorEq, List.cons.injEq, and_true, false_and, false_or, false_iff]
      rintro ⟨_, rfl, some, all, _⟩
      exact bad ⟨some, all⟩
  · rename_i none one
    simp only [reduceCtorEq, false_iff]
    rintro (⟨h, _⟩ | ⟨digits, h, _⟩)
    · exact none h
    · exact one digits h

theorem frame_iff {head : Head} {frame : Frame} : frame? head = some frame ↔ Frames head frame := by
  have close := named_iff (values := head.values "connection") (word := "close")
    (by decide) (by decide)
  have expects := named_iff (values := head.values "expect") (word := "100-continue")
    (by decide) (by decide)
  constructor
  · intro is
    unfold frame? at is
    split at is
    · rename_i host length isHost isCoding isLength
      split at is
      · rename_i fine
        simp only [Option.some.injEq] at is
        subst is
        exact ⟨⟨host, isHost, fine⟩, isCoding, length_iff.mp isLength, close, expects⟩
      · simp at is
    · simp at is
  · rintro ⟨⟨host, isHost, fine⟩, isCoding, isLength, isClose, isExpects⟩
    unfold frame?
    rw [isHost, isCoding, length_iff.mpr isLength]
    simp only
    rw [ite_eq_left fine]
    obtain ⟨length, last, waits⟩ := frame
    simp only [Option.some.injEq, Frame.mk.injEq, true_and]
    exact ⟨Bool.eq_iff_iff.mpr (close.trans isClose.symm),
      Bool.eq_iff_iff.mpr (expects.trans isExpects.symm)⟩

theorem readHead_iff {text : ByteArray} {head : Head} {frame : Frame} :
    readHead text = some (head, frame) ↔ Spells text.data.toList head ∧ Frames head frame := by
  simp only [readHead, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, headOf_iff, frame_iff]
  constructor
  · rintro ⟨_, spells, _, frames, rfl, rfl⟩
    exact ⟨spells, frames⟩
  · rintro ⟨spells, frames⟩
    exact ⟨head, spells, frame, frames, rfl, rfl⟩

end FvapiProof.Http
