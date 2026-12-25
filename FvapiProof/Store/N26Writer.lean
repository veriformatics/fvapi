import FvapiProof.Json.Stream
import FvapiProof.Json.Size
import Fvapi.Store.DevProtocol

/-! Store walks SW-N26s b: the streamed frame writer's pure core. `writeFrameStreamed` writes the
length line from `printSize` and then the resumable printer's steps in order (the IO loop only
groups them into blocks); both = the frozen `writeFrame`'s whole print. -/

namespace FvapiProof.Store.N26Writer

open Fvapi.Json Fvapi.Json.Stream FvapiProof.Json.Stream
open FvapiSpec.Json (escapeChar)

/-- The header the streamed writer prints: its length line = the frozen print's size, its steps'
bytes in order = the frozen print. -/
theorem streamed_header (v : Value) :
    printSize v = (print v).size ∧ drain [.val v] = (print v).data.toList :=
  ⟨FvapiProof.Json.Size.printSize_eq v, drain_print v⟩

/-- A step's bytes: at most 6 (an escaped character, a punctuation pair, a literal), or one
integer's digits. -/
theorem step_size (fs : List Frame) (b : ByteArray) (fs' : List Frame)
    (h : step fs = some (b, fs')) :
    b.size ≤ 6 ∨ ∃ n : Int, b = printTo .empty (.int n) := by
  match fs, h with
  | .byte c :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; simp
  | .str s :: fs, h =>
    simp only [step] at h
    cases hc : s.front? with
    | none =>
      rw [hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left; simp
    | some c =>
      rw [hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left
      have e := FvapiProof.Json.pushChar_exact ByteArray.empty c
      have l : (pushChar ByteArray.empty c).size = (escapeChar c).length := by
        rw [← ByteArray.size_data, ← Array.length_toList, e]
        simp
      rw [l, ← FvapiProof.Json.Size.charSize_eq]
      have u := Char.utf8Size_le_four c
      unfold charSize
      repeat' (first | split | simp | omega)
  | .elems [] :: fs, h | .members [] :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; simp
  | .elems (_ :: _) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; simp
  | .members ((_, _) :: _) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; simp
  | .val (.str _) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; simp
  | .val (.arr []) :: fs, h | .val (.obj []) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; simp
  | .val (.arr (_ :: _)) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; simp
  | .val (.obj ((_, _) :: _)) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; simp
  | .val .null :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; simp [printTo]
  | .val (.bool t) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left; cases t <;> simp [printTo]
  | .val (.int n) :: fs, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    right; exact ⟨n, rfl⟩

#print axioms streamed_header
#print axioms step_size

end FvapiProof.Store.N26Writer
