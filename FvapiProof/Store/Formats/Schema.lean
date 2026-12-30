import FvapiRef.Store.Fixtures
import FvapiSpec.Store
import FvapiSpec.Store.Formats

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats


open Fvapi.Json

@[simp] theorem kind_back (k : Fvapi.Store.Kind) : Convert.kindBack (Convert.kind k) = k := by
  cases k <;> rfl

@[simp] theorem kind_forward (k : FvapiSpec.Store.Kind) :
    Convert.kind (Convert.kindBack k) = k := by
  cases k <;> rfl

@[simp] theorem kind_name (k : Fvapi.Store.Kind) :
    FvapiSpec.Store.kindName (Convert.kind k) = Fvapi.Store.kindName k := by
  cases k <;> rfl

theorem kind_of_name (name : String) :
    (Fvapi.Store.kindOfName name).map Convert.kind = FvapiSpec.Store.kindOfName name := by
  have all : FvapiSpec.Store.kinds = Fvapi.Store.kinds.map Convert.kind := rfl
  unfold FvapiSpec.Store.kindOfName Fvapi.Store.kindOfName
  rw [all, List.find?_map]
  simp only [Function.comp_def, kind_name]

theorem kind_of_name_back (name : String) :
    (FvapiSpec.Store.kindOfName name).map Convert.kindBack = Fvapi.Store.kindOfName name := by
  rw [← kind_of_name, Option.map_map]
  simp only [Function.comp_def, kind_back]
  cases Fvapi.Store.kindOfName name <;> rfl

@[simp] theorem fields_names (fs : List Fvapi.Store.Field) :
    (Convert.fieldsOf fs).map Prod.fst = fs.map Prod.fst := by
  induction fs with
  | nil => rfl
  | cons f rest ih => obtain ⟨name, needed, item⟩ := f; simp [Convert.fieldsOf, ih]

@[simp] theorem member_equal (v : Value) (name : String) :
    FvapiSpec.Store.member v name = Fvapi.Store.member v name := by
  cases v <;> rfl

@[simp] theorem text_equal (v : Value) (name : String) :
    FvapiSpec.Store.textAt v name = Fvapi.Store.textAt v name := by
  simp only [FvapiSpec.Store.textAt, Fvapi.Store.textAt, member_equal]
  cases Fvapi.Store.member v name with
  | none => rfl
  | some child => cases child <;> rfl

@[simp] theorem number_equal (v : Value) (name : String) :
    FvapiSpec.Store.numberAt v name = Fvapi.Store.numberAt v name := by
  simp only [FvapiSpec.Store.numberAt, Fvapi.Store.numberAt, member_equal]
  cases Fvapi.Store.member v name with
  | none => rfl
  | some child => cases child <;> rfl

@[simp] theorem array_equal (v : Value) (name : String) :
    FvapiSpec.Store.arrayAt v name = Fvapi.Store.arrayAt v name := by
  simp only [FvapiSpec.Store.arrayAt, Fvapi.Store.arrayAt, member_equal]
  cases Fvapi.Store.member v name with
  | none => rfl
  | some child => cases child <;> rfl

@[simp] theorem field_equal (v : Value) (name : String) :
    FvapiSpec.Store.field v name = Fvapi.Store.field v name := by
  simp only [FvapiSpec.Store.field, Fvapi.Store.field, member_equal]

theorem scalar_exact (k : Fvapi.Store.Scalar) (v : Value) :
    Fvapi.Store.ScalarDenotes k v ↔ FvapiSpec.Store.ScalarDenotes (Convert.scalar k) v := by
  cases k <;> cases v <;> rfl

mutual
theorem schema_exact (s : Fvapi.Store.Schema) (v : Value) :
    Fvapi.Store.Denotes s v ↔ FvapiSpec.Store.Denotes (Convert.schema s) v := by
  cases s with
  | scalar k => exact scalar_exact k v
  | array lo hi item =>
    cases v <;> simp only [Fvapi.Store.Denotes, Convert.schema, FvapiSpec.Store.Denotes]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr_right fun _ => schema_exact item x))
  | record fs =>
    cases v <;> simp only [Fvapi.Store.Denotes, Convert.schema, FvapiSpec.Store.Denotes]
    simp only [fields_names]
    exact and_congr Iff.rfl (and_congr Iff.rfl (fields_exact fs _))
  | union branches => exact branches_exact branches v
  | object => cases v <;> rfl

theorem fields_exact (fields : List Fvapi.Store.Field) (v : Value) :
    Fvapi.Store.FieldsDenote fields v ↔
      FvapiSpec.Store.FieldsDenote (Convert.fieldsOf fields) v := by
  cases fields with
  | nil => rfl
  | cons f rest =>
    obtain ⟨name, needed, item⟩ := f
    simp only [Fvapi.Store.FieldsDenote, Convert.fieldsOf, FvapiSpec.Store.FieldsDenote,
      member_equal]
    apply and_congr _ (fields_exact rest v)
    cases Fvapi.Store.member v name with
    | none => rfl
    | some child => exact schema_exact item child

theorem branches_exact (branches : List Fvapi.Store.Schema) (v : Value) :
    Fvapi.Store.BranchDenotes branches v ↔
      FvapiSpec.Store.BranchDenotes (Convert.branchesOf branches) v := by
  cases branches with
  | nil => rfl
  | cons item rest =>
    exact or_congr (schema_exact item v) (branches_exact rest v)
end

set_option maxRecDepth 4096 in
theorem payload_schema (k : Fvapi.Store.Kind) :
    Convert.schema (Fvapi.Store.payloadSchema k) =
      FvapiSpec.Store.payloadSchema (Convert.kind k) := by
  cases k <;> rfl

theorem envelope_schema : Convert.schema (Fvapi.Store.envelopeSchema .object) =
    FvapiSpec.Store.envelopeSchema .object := rfl

theorem current_schema : Convert.schema Fvapi.Store.currentSchema =
    FvapiSpec.Store.currentSchema := rfl

theorem effect_schema : Convert.schema Fvapi.Store.effectSchema =
    FvapiSpec.Store.effectSchema := rfl

theorem ref_schema (k : Fvapi.Store.Kind) :
    Convert.schema (Fvapi.Store.refSchema k) = FvapiSpec.Store.refSchema (Convert.kind k) := by
  simp only [Fvapi.Store.refSchema, Convert.schema, Convert.fieldsOf, Fvapi.Store.required,
    Fvapi.Store.atom, Fvapi.Store.literal, Convert.scalar, FvapiSpec.Store.refSchema,
    FvapiSpec.Store.required, FvapiSpec.Store.atom, FvapiSpec.Store.literal, kind_name]

theorem segment_kind (name : String) :
    (Fvapi.Store.SegmentKind name).map Convert.kind = FvapiSpec.Store.SegmentKind name := by
  by_cases h1 : name = "requests" <;> by_cases h2 : name = "answers" <;>
    by_cases h3 : name = "changes" <;> by_cases h4 : name = "attempts" <;>
    by_cases h5 : name = "evidence" <;>
    simp [Fvapi.Store.SegmentKind, FvapiSpec.Store.SegmentKind, h1, h2, h3, h4, h5, Convert.kind]

theorem children_adjacent_exact : ∀ values : List Value,
    Fvapi.Store.ChildrenAdjacent values ↔ FvapiSpec.Store.ChildrenAdjacent values
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | before :: after :: rest => by
    simp only [Fvapi.Store.ChildrenAdjacent, FvapiSpec.Store.ChildrenAdjacent, number_equal]
    exact and_congr Iff.rfl (children_adjacent_exact (after :: rest))

theorem children_local_exact (v : Value) :
    Fvapi.Store.ChildrenLocal v ↔ FvapiSpec.Store.ChildrenLocal v := by
  simp only [Fvapi.Store.ChildrenLocal, FvapiSpec.Store.ChildrenLocal, array_equal,
    number_equal, children_adjacent_exact]

theorem packing_local_exact (v : Value) :
    Fvapi.Store.PackingLocal v ↔ FvapiSpec.Store.PackingLocal v := by
  simp only [Fvapi.Store.PackingLocal, Fvapi.Store.EdgesPacked, Fvapi.Store.childKind,
    FvapiSpec.Store.PackingLocal, FvapiSpec.Store.childKind, array_equal, number_equal, text_equal,
    field_equal]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  by_cases leaf : Fvapi.Store.numberAt v "level" = 0
  · simp only [leaf, ↓reduceIte, Nat.pow_zero, true_implies]
    exact ⟨fun all => ⟨all, fun edge inside => all edge (List.dropLast_subset _ inside)⟩, And.left⟩
  · simp only [leaf, ↓reduceIte, false_implies, true_and]

theorem authority_ordinals_exact (v : Value) :
    Fvapi.Store.AuthorityOrdinals v ↔ FvapiSpec.Store.AuthorityOrdinals v := Iff.rfl

/-- Production → spec P22 key atoms (E-A56 local chunk rule). -/
def keyAtomOut : Fvapi.Store.KeyAtom → FvapiSpec.Store.KeyAtom
  | .absent => .absent | .text value => .text value | .number value => .number value

@[simp] theorem key_atom_out_absent : keyAtomOut .absent = .absent := rfl
@[simp] theorem key_atom_out_text (value : String) : keyAtomOut (.text value) = .text value := rfl
@[simp] theorem key_atom_out_number (value : Nat) : keyAtomOut (.number value) = .number value :=
  rfl

theorem key_less_out : ∀ (a b : List Fvapi.Store.KeyAtom),
    Fvapi.Store.KeyLess a b ↔ FvapiSpec.Store.KeyLess (a.map keyAtomOut) (b.map keyAtomOut)
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | x :: xs, y :: ys => by
    have atom : Fvapi.Store.AtomLess x y ↔
        FvapiSpec.Store.AtomLess (keyAtomOut x) (keyAtomOut y) := by
      cases x <;> cases y <;> rfl
    have same : keyAtomOut x = keyAtomOut y ↔ x = y := by
      cases x <;> cases y <;> simp [keyAtomOut]
    simp only [Fvapi.Store.KeyLess, FvapiSpec.Store.KeyLess, List.map_cons, atom, same,
      key_less_out xs ys]

theorem keys_ascending_out : ∀ keys : List (List Fvapi.Store.KeyAtom),
    Fvapi.Store.KeysAscending keys ↔
      FvapiSpec.Store.KeysAscending (keys.map fun key => key.map keyAtomOut)
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: rest => by
    have tail := keys_ascending_out (b :: rest)
    simp only [List.map_cons] at tail
    simp only [Fvapi.Store.KeysAscending, FvapiSpec.Store.KeysAscending, List.map_cons,
      key_less_out a b]
    exact and_congr Iff.rfl tail

theorem text_atom_out (v : Value) (name : String) :
    keyAtomOut (Fvapi.Store.textAtom v name) = FvapiSpec.Store.textAtom v name := by
  simp only [Fvapi.Store.textAtom, FvapiSpec.Store.textAtom, member_equal]
  cases Fvapi.Store.member v name with
  | none => rfl
  | some child => cases child <;> rfl

theorem item_key_out (name : String) (item : Value) :
    (Fvapi.Store.itemKeyOf name item).map keyAtomOut = FvapiSpec.Store.itemKeyOf name item := by
  unfold Fvapi.Store.itemKeyOf FvapiSpec.Store.itemKeyOf
  by_cases e1 : name = "entries"
  · simp [e1]
  by_cases e2 : name = "entry-heads"
  · simp [e2]
  by_cases e3 : name = "spec"
  · simp [e3]
  by_cases e4 : name = "digest"
  · simp [e4]
  by_cases e5 : name = "subject"
  · simp [e5]
  by_cases e6 : name = "rows"
  · simp [e6]
  by_cases e7 : name = "open-miss"
  · simp [e7, text_atom_out]
  · simp [e1, e2, e3, e4, e5, e6, e7]

theorem payload_local (k : Fvapi.Store.Kind) (v : Value) :
    Fvapi.Store.PayloadLocal k v ↔ FvapiSpec.Store.PayloadLocal (Convert.kind k) v := by
  cases k <;> try rfl
  case segment =>
    simp only [Fvapi.Store.PayloadLocal, Convert.kind, FvapiSpec.Store.PayloadLocal,
      text_equal, field_equal, number_equal, array_equal]
    apply and_congr Iff.rfl (and_congr Iff.rfl ?_)
    split
    · apply and_congr ?_ (authority_ordinals_exact v)
      exact forall_congr' fun item => imp_congr_right fun _ =>
        and_congr ((schema_exact _ item).trans (by rw [effect_schema])) Iff.rfl
    · constructor
      · rintro ⟨k, hk, items⟩
        refine ⟨Convert.kind k, ?_, ?_⟩
        · rw [← segment_kind, hk]; rfl
        · intro item member
          simpa only [ref_schema] using (schema_exact _ item).mp (items item member)
      · rintro ⟨k, hk, items⟩
        refine ⟨Convert.kindBack k, ?_, ?_⟩
        · have same := segment_kind (Fvapi.Store.textAt (Fvapi.Store.field v "stream") "name")
          rw [hk] at same
          cases h : Fvapi.Store.SegmentKind _ with
          | none => simp [h] at same
          | some actual =>
            simp only [h, Option.map_some, Option.some.injEq] at same
            rw [← same, kind_back]
        · intro item member
          apply (schema_exact _ item).mpr
          simpa only [ref_schema, kind_forward] using items item member
  case historyNode =>
    simp only [Fvapi.Store.PayloadLocal, Convert.kind, FvapiSpec.Store.PayloadLocal,
      number_equal, array_equal, children_local_exact, packing_local_exact]
  case indexChunk =>
    simp only [Fvapi.Store.PayloadLocal, Convert.kind, FvapiSpec.Store.PayloadLocal,
      text_equal, array_equal, keys_ascending_out, List.map_map, Function.comp_def,
      item_key_out]

theorem payload_admissible (k : Fvapi.Store.Kind) (v : Value) :
    Fvapi.Store.PayloadAdmissible k v ↔
      FvapiSpec.Store.PayloadAdmissible (Convert.kind k) v := by
  exact and_congr ((schema_exact _ v).trans (by rw [payload_schema])) (payload_local k v)

@[simp] theorem object_valid (ref : FvapiSpec.Store.ObjectRef) :
    (Convert.objectBack ref).Valid ↔ ref.Valid := by
  cases ref <;> rfl

@[simp] theorem object_bytes (ref : FvapiSpec.Store.ObjectRef) :
    (Convert.objectBack ref).bytes = ref.bytes := by
  cases ref <;> rfl

@[simp] theorem object_digest (ref : FvapiSpec.Store.ObjectRef) :
    (Convert.objectBack ref).digest = Convert.digestBack ref.digest := by
  cases ref <;> rfl

@[simp] theorem digest_back_injective (left right : FvapiSpec.Store.Digest) :
    Convert.digestBack left = Convert.digestBack right ↔ left = right := by
  cases left
  cases right
  simp [Convert.digestBack]

end FvapiProof.Store.Formats
