import Fvapi.Json.Stream
import FvapiProof.Json.Print.Builder
import FvapiProof.Json.Size

/-! SW-N26s: the resumable printer's steps, concatenated, = the canonical text (`step_rest`,
`drain_eq`); every run ends (`step_measure`). -/

namespace FvapiProof.Json.Stream

open Fvapi.Json Fvapi.Json.Stream FvapiSpec.Json FvapiProof.Json

/-- The canonical bytes a frame still owes. -/
def restF : Frame → List UInt8
  | .val v => canonical v
  | .elems vs => vs.flatMap fun v => 0x2C :: canonical v
  | .members ms => ms.flatMap fun m => 0x2C :: strText m.1 ++ 0x3A :: canonical m.2
  | .str s => s.copy.toList.flatMap escapeChar ++ [0x22]
  | .byte b => [b]

/-- The bytes a stack still owes. -/
def rest (fs : List Frame) : List UInt8 := fs.flatMap restF

theorem canonicalList_cons (x : Value) : ∀ (xs : List Value),
    canonicalList (x :: xs) = canonical x ++ xs.flatMap fun v => 0x2C :: canonical v
  | [] => by simp [canonicalList]
  | y :: ys => by
    show canonical x ++ 0x2C :: canonicalList (y :: ys) = _
    rw [canonicalList_cons y ys]
    simp

theorem canonicalMembers_cons (k : String) (x : Value) : ∀ (ms : List (String × Value)),
    canonicalMembers ((k, x) :: ms) =
      strText k ++ 0x3A :: canonical x ++
        ms.flatMap fun m => 0x2C :: strText m.1 ++ 0x3A :: canonical m.2
  | [] => by simp [canonicalMembers]
  | (k', y) :: ms => by
    show strText k ++ 0x3A :: canonical x ++ 0x2C :: canonicalMembers ((k', y) :: ms) = _
    rw [canonicalMembers_cons k' y ms]
    simp

theorem empty_data : (ByteArray.empty).data.toList = [] := rfl

/-- One step pays its bytes off the stack's debt. -/
theorem step_rest : ∀ (fs : List Frame) (b : ByteArray) (fs' : List Frame),
    step fs = some (b, fs') → b.data.toList ++ rest fs' = rest fs := by
  intro fs b fs' h
  match fs, h with
  | .byte c :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF]
  | .str s :: fs, h =>
    simp only [step] at h
    cases hc : s.front? with
    | none =>
      rw [hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e : s.copy.toList = [] := by
        rw [String.Slice.front?_eq] at hc
        cases hl : s.copy.toList with
        | nil => rfl
        | cons _ _ => rw [hl] at hc; cases hc
      simp [rest, restF, e]
    | some c =>
      rw [hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e : s.copy.toList = c :: (s.drop 1).copy.toList := by
        rw [String.Slice.toList_copy_drop]
        rw [String.Slice.front?_eq] at hc
        cases hl : s.copy.toList with
        | nil => rw [hl] at hc; cases hc
        | cons d ds => rw [hl] at hc; cases hc; rfl
      simp only [rest, List.flatMap_cons, restF]
      rw [e]
      simp [pushChar_exact, List.append_assoc]
  | .elems [] :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF]
  | .elems (v :: vs) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, List.append_assoc]
  | .members [] :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF]
  | .members ((k, v) :: ms) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, strText, String.copy_toSlice, List.append_assoc]
  | .val (.str s) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, canonical, strText, String.copy_toSlice, List.append_assoc]
  | .val (.arr []) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, canonical, canonicalList]
  | .val (.arr (x :: xs)) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, canonical, canonicalList_cons, List.append_assoc]
  | .val (.obj []) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, canonical, canonicalMembers]
  | .val (.obj ((k, x) :: ms)) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, canonical, canonicalMembers_cons, strText, String.copy_toSlice,
      List.append_assoc]
  | .val .null :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, printTo_exact]
  | .val (.bool t) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, printTo_exact]
  | .val (.int n) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rest, restF, printTo_exact]

/-- A stack's measure: three per owed byte, one per frame (each step lowers it). -/
def measure (fs : List Frame) : Nat := 3 * (rest fs).length + fs.length

theorem escapeChar_pos (c : Char) : 0 < (escapeChar c).length := by
  rw [← FvapiProof.Json.Size.charSize_eq]
  unfold charSize
  repeat' (first | split | simp [Char.utf8Size_pos])

theorem step_measure : ∀ (fs : List Frame) (b : ByteArray) (fs' : List Frame),
    step fs = some (b, fs') → measure fs' < measure fs := by
  intro fs b fs' h
  have hr := step_rest fs b fs' h
  have hl : b.data.toList.length + (rest fs').length = (rest fs).length := by
    rw [← List.length_append, hr]
  unfold measure
  match fs, h with
  | .byte c :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .str s :: fs, h =>
    simp only [step] at h
    cases hc : s.front? with
    | none =>
      rw [hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp at hl ⊢
      omega
    | some c =>
      rw [hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb := pushChar_exact ByteArray.empty c
      have hp := escapeChar_pos c
      have : (pushChar ByteArray.empty c).data.toList.length = (escapeChar c).length := by
        rw [hb]
        simp
      simp only [List.length_cons] at hl ⊢
      omega
  | .elems [] :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .elems (v :: vs) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .members [] :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .members ((k, v) :: ms) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .val (.str s) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .val (.arr []) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .val (.arr (x :: xs)) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .val (.obj []) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .val (.obj ((k, x) :: ms)) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl ⊢
    omega
  | .val .null :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [printTo_exact, canonical] at hl ⊢
    omega
  | .val (.bool t) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases t <;> simp [printTo_exact, canonical] at hl ⊢ <;> omega
  | .val (.int n) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd : 0 < (Nat.toDigits 10 n.natAbs).length :=
      List.length_pos_iff.mpr Nat.toDigits_ne_nil
    simp [printTo_exact, canonical] at hl ⊢
    omega

theorem step_cons_some (f : Frame) (fs : List Frame) : (step (f :: fs)).isSome := by
  match f with
  | .byte _ => rfl
  | .str s =>
    simp only [step]
    cases s.front? <;> rfl
  | .elems [] => rfl
  | .elems (_ :: _) => rfl
  | .members [] => rfl
  | .members ((_, _) :: _) => rfl
  | .val .null => rfl
  | .val (.bool _) => rfl
  | .val (.int _) => rfl
  | .val (.str _) => rfl
  | .val (.arr []) => rfl
  | .val (.arr (_ :: _)) => rfl
  | .val (.obj []) => rfl
  | .val (.obj ((_, _) :: _)) => rfl

/-- Every step's bytes in order until the stack is empty (the writer drains the same steps). -/
def drain (fs : List Frame) : List UInt8 :=
  match _h : step fs with
  | none => []
  | some (b, fs') => b.data.toList ++ drain fs'
termination_by measure fs
decreasing_by exact step_measure fs b fs' _h

theorem drain_lt : ∀ (n : Nat) (fs : List Frame), measure fs < n → drain fs = rest fs
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, fs, hn => by
    unfold drain
    split
    · rename_i h
      cases fs with
      | nil => rfl
      | cons f fs =>
        have := step_cons_some f fs
        rw [h] at this
        cases this
    · rename_i b fs' h
      rw [drain_lt n fs' (by have := step_measure fs b fs' h; omega), step_rest fs b fs' h]

/-- A drained stack's bytes = its debt. -/
theorem drain_eq (fs : List Frame) : drain fs = rest fs :=
  drain_lt (measure fs + 1) fs (Nat.lt_succ_self _)

/-- The resumable printer over one value: its drained bytes = `print v`. -/
theorem drain_print (v : Value) : drain [.val v] = (print v).data.toList := by
  rw [drain_eq]
  simp [rest, restF, print, printTo_exact]

#print axioms step_rest
#print axioms step_measure
#print axioms drain_eq
#print axioms drain_print

end FvapiProof.Json.Stream
