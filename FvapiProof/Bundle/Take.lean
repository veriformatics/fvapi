import FvapiSelf.Bundle
import FvapiProof.Bundle.Manifest

/-! What a client's tests say. -/
namespace FvapiProof.Bundle

open Fvapi.Bundle
open FvapiSpec.Bundle (Counts Gathered Refers Fine)

theorem counts_iff (hash : Bytes → String) (most bytes : Nat) (sha256 : String) (object : Bytes) :
    counts hash most bytes sha256 object = true ↔ Counts hash most bytes sha256 object := by
  simp only [counts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨size, some_⟩, bound⟩, digest⟩ => ⟨size, some_, bound, digest⟩,
    fun ⟨size, some_, bound, digest⟩ => ⟨⟨⟨size, some_⟩, bound⟩, digest⟩⟩

theorem piece_iff (hash : Bytes → String) (each : Export) (place : Nat) (object : Bytes) :
    pieceCounts hash each place object = true ↔ ∃ sha256, each.pieces[place]? = some sha256 ∧
      Counts hash 4194304 (FvapiSpec.Bundle.sizeAt each place) sha256 object := by
  rw [pieceCounts]
  cases each.pieces[place]? with
  | none => simp
  | some sha256 =>
    simp only [counts_iff, Option.some.injEq, exists_eq_left']
    exact Iff.rfl

theorem pieces_iff (hash : Bytes → String) (each : Export) : ∀ (objects : List Bytes) (place : Nat),
    place ≤ each.pieces.length →
    (piecesCount hash each place objects = true ↔
      place + objects.length = each.pieces.length ∧
        ∀ at_ object, objects[at_]? = some object →
          pieceCounts hash each (place + at_) object = true)
  | [], place, _ => by simp [piecesCount]
  | object :: rest, place, within => by
    rw [piecesCount, Bool.and_eq_true]
    constructor
    · rintro ⟨first, more⟩
      have inside : place + 1 ≤ each.pieces.length := by
        obtain ⟨_, there, _⟩ := (piece_iff ..).mp first
        obtain ⟨short, _⟩ := List.getElem?_eq_some_iff.mp there
        exact short
      obtain ⟨count, all⟩ := (pieces_iff hash each rest (place + 1) inside).mp more
      refine ⟨by rw [List.length_cons]; omega, fun at_ item there => ?_⟩
      cases at_ with
      | zero => cases there; exact first
      | succ at_ =>
        rw [show place + (at_ + 1) = place + 1 + at_ from by omega]
        exact all at_ item there
    · rintro ⟨count, all⟩
      rw [List.length_cons] at count
      refine ⟨all 0 object rfl, (pieces_iff hash each rest (place + 1) (by omega)).mpr
        ⟨by omega, fun at_ item there => ?_⟩⟩
      rw [show place + 1 + at_ = place + (at_ + 1) from by omega]
      exact all (at_ + 1) item there

theorem join_same (objects : List Bytes) :
    join objects = ⟨(objects.flatMap (·.data.toList)).toArray⟩ := by
  apply oct_inj
  suffices ∀ front : Bytes, oct (objects.foldl (· ++ ·) front) =
      oct front ++ objects.flatMap (·.data.toList) from this .empty
  induction objects with
  | nil => intro front; simp
  | cons object rest more =>
    intro front
    rw [List.foldl_cons, more, List.flatMap_cons, ← List.append_assoc, oct_append]

theorem join_size (objects : List Bytes) :
    (join objects).size = (objects.map ByteArray.size).sum := by
  rw [join_same]
  change (objects.flatMap (·.data.toList)).toArray.size = _
  rw [List.size_toArray, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun _ _ => Array.length_toList)

/-! What a table says of a member. -/

theorem fields_shape : ∀ {fields : List Fvapi.Wire.Field} {value child : Fvapi.Json.Value}
    {name : String} {required : Bool} {kind : Fvapi.Wire.Schema},
    FvapiSpec.Wire.FieldsShape fields value → (name, required, kind) ∈ fields →
      value.get? name = some child → FvapiSpec.Wire.Shape kind child
  | (_, _, _) :: _, _, _, _, _, _, ⟨first, more⟩, member, there => by
    rcases List.mem_cons.mp member with same | member
    · cases same
      rw [there] at first
      exact first
    · exact fields_shape more member there

theorem record_shape {fields : List Fvapi.Wire.Field} {rules : List Fvapi.Wire.Rule}
    {value : Fvapi.Json.Value} (shape : FvapiSpec.Wire.Shape (.record fields rules) value) :
    FvapiSpec.Wire.FieldsShape fields value := by
  cases value with
  | obj members => exact shape
  | null | bool _ | int _ | str _ | arr _ => exact shape.elim

theorem items_shape {least most : Nat} {kind : Fvapi.Wire.Schema} {items : List Fvapi.Json.Value}
    (shape : FvapiSpec.Wire.Shape (.array least most kind) (.arr items)) :
    ∀ item ∈ items, FvapiSpec.Wire.Shape kind item := shape.2.2

theorem export_some {manifest : Manifest} (fine : Fine manifest) {each : Export}
    (member : each ∈ manifest.exports) : 0 < each.bytes := by
  have there : (FvapiSpec.Bundle.value manifest).get? "exports" =
      some (.arr (manifest.exports.map Manifest.exportValue)) := by
    rw [← value_same, Manifest.value, get_object]; rfl
  have all := items_shape (fields_shape (record_shape fine.shape)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) there)
  have own := fields_shape (record_shape (all _ (List.mem_map_of_mem member)))
    (.tail _ (.head _)) (child := .int each.bytes) (by rw [Manifest.exportValue, get_object]; rfl)
  have : (1 : Int) ≤ each.bytes := own.1
  omega

/-- The pieces' sizes add up to the whole. -/
theorem sizes_sum {each : Export} (some_ : 0 < each.bytes)
    (count : each.pieces.length = (each.bytes + 4194303) / 4194304) :
    ((List.range each.pieces.length).map (FvapiSpec.Bundle.sizeAt each)).sum = each.bytes ∧
      ∀ place < each.pieces.length, 0 < FvapiSpec.Bundle.sizeAt each place ∧
        FvapiSpec.Bundle.sizeAt each place ≤ 4194304 := by
  obtain ⟨front, long⟩ : ∃ front, each.pieces.length = front + 1 :=
    ⟨each.pieces.length - 1, by omega⟩
  constructor
  · have same : (List.range front).map (FvapiSpec.Bundle.sizeAt each) =
        List.replicate front 4194304 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun size member => ?_⟩
      obtain ⟨place, inside, rfl⟩ := List.mem_map.mp member
      rw [FvapiSpec.Bundle.sizeAt, ite_eq_left]
      have := List.mem_range.mp inside
      omega
    rw [long, List.range_succ, List.map_append, List.sum_append, same, List.sum_replicate_nat,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, FvapiSpec.Bundle.sizeAt,
      ite_eq_right (by omega)]
    omega
  · intro place inside
    rw [FvapiSpec.Bundle.sizeAt]
    split <;> omega

/-! What the service said. -/

theorem unpacked_same (bundle : Bundle) :
    unpacked bundle = ((FvapiSpec.Bundle.content bundle).map (·.bytes.size)).sum := by
  have long : (Manifest.print bundle.manifest).size =
      (FvapiSpec.Bundle.print bundle.manifest).length := by
    rw [← print_length, Array.length_toList]; rfl
  rw [unpacked, long]
  rfl

theorem refers_iff (hash : Bytes → String) (packed : Bytes) (bundle : Bundle)
    (answer : Fvapi.Json.Value) :
    refers hash packed bundle answer = true ↔ Refers hash packed bundle answer := by
  simp only [refers, Bool.and_eq_true, decide_eq_true_eq, unpacked_same, Refers]
  cases answer.get? "bundle" with
  | none =>
    refine ⟨fun both => ?_, fun ⟨_, there, _⟩ => by cases there⟩
    have : Fvapi.Json.Value.null.get? "sha256" = some (.str (hash packed)) := both.1.1
    cases this
  | some said => exact ⟨fun ⟨⟨name, size⟩, sum⟩ => ⟨said, rfl, name, size, sum⟩,
      fun ⟨_, there, name, size, sum⟩ => by cases there; exact ⟨⟨name, size⟩, sum⟩⟩

theorem own_same : Manifest.entryFields.map Prod.fst = FvapiSpec.Bundle.own := rfl

namespace Claims

theorem takes : FvapiSelf.Bundle.Takes := by
  intro hash
  refine ⟨counts_iff hash 16777216, piece_iff hash, fun each objects => ?_, ?_⟩
  · rw [exportCounts, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, join_size,
      join_same, pieces_iff hash each objects 0 (Nat.zero_le _), Nat.zero_add]
    constructor
    · rintro ⟨⟨⟨count, all⟩, size⟩, digest⟩
      refine ⟨count, fun place object sha256 there named => ?_, size, digest⟩
      obtain ⟨other, named_, counts_⟩ :=
        (piece_iff ..).mp (Nat.zero_add place ▸ all place object there)
      rw [named] at named_
      cases named_
      exact counts_
    · rintro ⟨count, all, size, digest⟩
      refine ⟨⟨⟨count, fun place object there => ?_⟩, size⟩, digest⟩
      obtain ⟨short, _⟩ := List.getElem?_eq_some_iff.mp there
      rw [Nat.zero_add]
      exact (piece_iff ..).mpr ⟨_, List.getElem?_eq_getElem (count ▸ short),
        all place object _ there (List.getElem?_eq_getElem (count ▸ short))⟩
  · exact fun manifest fine each member =>
      sizes_sum (export_some fine member) (fine.holds each member).2

theorem agrees : FvapiSelf.Bundle.Agrees := by
  intro hash packed bundle answer
  constructor
  · rw [hitAgrees, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      refers_iff, and_assoc]
  · rw [entryAgrees, Bool.and_eq_true, refers_iff, List.all_eq_true]
    refine and_congr_left fun _ => ?_
    rw [← own_same, List.forall_mem_map]
    simp only [decide_eq_true_eq]

end Claims
end FvapiProof.Bundle
