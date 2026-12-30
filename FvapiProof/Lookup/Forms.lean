import FvapiProof.Json.Corollaries
import FvapiProof.Lookup.Command
import FvapiProof.Store.Formats.Bounds
import FvapiProof.Store.SnapshotLocal

/-! A record put together by name (`Value.object`): its members give it its form (`Denotes`), its
place in the JSON profile, + the bytes that it is stored as. -/
namespace FvapiProof.Lookup.Forms

open Fvapi.Json (Value)
open FvapiSpec.Store
open FvapiSpec.Json (depthMembers intsFitMembers keysAscendMembers maxStringBytes stringsFitMembers)
open FvapiProof.Store.Formats (scalar_exact)
open FvapiProof.Store.Startup (member_some_mem)

/-! ## In the profile -/

/-- In the profile, no more than `d` levels deep. -/
structure Fits (d : Nat) (value : Value) : Prop where
  ints : FvapiSpec.Json.intsFit value = true
  strings : FvapiSpec.Json.stringsFit value = true
  depth : FvapiSpec.Json.depth value ≤ d
  keys : FvapiSpec.Json.keysAscend value = true

theorem fits_valid {value : Value} : Fits 32 value ↔ FvapiSpec.Json.Valid value :=
  ⟨fun ⟨ints, strings, depth, keys⟩ => ⟨ints, strings, depth, keys⟩,
    fun ⟨ints, strings, depth, keys⟩ => ⟨ints, strings, depth, keys⟩⟩

theorem Fits.wider {d e : Nat} {value : Value} (fits : Fits d value) (less : d ≤ e) :
    Fits e value := ⟨fits.ints, fits.strings, Nat.le_trans fits.depth less, fits.keys⟩

theorem fits_null {d : Nat} : Fits d .null := ⟨rfl, rfl, Nat.zero_le _, rfl⟩

theorem fits_int {d n : Nat} (small : n ≤ maxNumber) : Fits d (.int n) :=
  ⟨decide_eq_true small, rfl, Nat.zero_le _, rfl⟩

theorem fits_str {d : Nat} {text : String} (short : text.utf8ByteSize ≤ maxStringBytes) :
    Fits d (.str text) := ⟨rfl, decide_eq_true short, Nat.zero_le _, rfl⟩

theorem members_fit {d : Nat} : ∀ {members : List (String × Value)},
    (∀ given ∈ members, given.1.utf8ByteSize ≤ maxStringBytes ∧ Fits d given.2) →
    intsFitMembers members = true ∧ stringsFitMembers members = true ∧
      depthMembers members ≤ d ∧ keysAscendMembers members = true
  | [], _ => ⟨rfl, rfl, Nat.zero_le _, rfl⟩
  | (name, value) :: rest, all => by
    obtain ⟨short, here⟩ := all _ (List.mem_cons_self ..)
    obtain ⟨ints, strings, depth, keys⟩ :=
      members_fit fun given inside => all given (List.mem_cons_of_mem _ inside)
    simp only [intsFitMembers, stringsFitMembers, depthMembers, keysAscendMembers, here.ints, ints,
      here.strings, strings, here.keys, keys, Bool.and_true, decide_eq_true_eq, and_true, true_and]
    exact ⟨short, Nat.max_le.mpr ⟨here.depth, depth⟩⟩

theorem fits_members {d : Nat} : ∀ {members : List (String × Value)},
    intsFitMembers members = true → stringsFitMembers members = true →
    depthMembers members ≤ d → keysAscendMembers members = true →
    ∀ given ∈ members, Fits d given.2
  | [], _, _, _, _, _, inside => nomatch inside
  | (name, value) :: rest, ints, strings, depth, keys, given, inside => by
    simp only [intsFitMembers, stringsFitMembers, depthMembers, keysAscendMembers,
      Bool.and_eq_true, decide_eq_true_eq] at ints strings depth keys
    obtain ⟨here, after⟩ := Nat.max_le.mp depth
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨ints.1, strings.1.2, here, keys.1⟩
    · exact fits_members ints.2 strings.2 after keys.2 given inside

theorem member_fits {d : Nat} {value child : Value} {name : String} (fits : Fits (d + 1) value)
    (found : member value name = some child) : Fits d child := by
  cases value with
  | null | bool _ | int _ | str _ | arr _ => cases found
  | obj members =>
    obtain ⟨ints, strings, depth, keys⟩ := fits
    refine fits_members ints strings ?_ ((Bool.and_eq_true_iff.mp keys).2) _
      (member_some_mem members name child found)
    simp only [FvapiSpec.Json.depth] at depth
    omega

theorem field_fits {d : Nat} {value : Value} (name : String) (fits : Fits (d + 1) value) :
    Fits d (field value name) := by
  unfold field
  cases found : member value name with
  | none => exact fits_null
  | some child => exact member_fits fits found

theorem list_fits {d : Nat} : ∀ {items : List Value}, (∀ item ∈ items, Fits d item) →
    Fits (d + 1) (.arr items)
  | [], _ => ⟨rfl, rfl, by simp [FvapiSpec.Json.depth, FvapiSpec.Json.depthList], rfl⟩
  | item :: rest, all => by
    have here := all item (List.mem_cons_self ..)
    obtain ⟨ints, strings, depth, keys⟩ :=
      list_fits fun other inside => all other (List.mem_cons_of_mem _ inside)
    simp only [FvapiSpec.Json.intsFit, FvapiSpec.Json.stringsFit, FvapiSpec.Json.depth,
      FvapiSpec.Json.keysAscend] at ints strings depth keys
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [FvapiSpec.Json.intsFit, FvapiSpec.Json.intsFitList, here.ints, ints, Bool.and_true]
    · simp only [FvapiSpec.Json.stringsFit, FvapiSpec.Json.stringsFitList, here.strings, strings,
        Bool.and_true]
    · simp only [FvapiSpec.Json.depth, FvapiSpec.Json.depthList]
      have := here.depth
      omega
    · simp only [FvapiSpec.Json.keysAscend, FvapiSpec.Json.keysAscendList, here.keys, keys,
        Bool.and_true]

private theorem strict {a b : String} (le : a ≤ b) (ne : a ≠ b) : a < b := by
  rcases Decidable.em (a < b) with less | not
  · exact less
  · exact absurd (String.le_antisymm le (String.not_lt.mp not)) ne

theorem object_fits {d : Nat} {given : List (String × Value)} (names : List String)
    (named : given.map Prod.fst = names) (once : names.Nodup)
    (short : ∀ name ∈ names, name.utf8ByteSize ≤ maxStringBytes)
    (each : ∀ member ∈ given, Fits d member.2) : Fits (d + 1) (Value.object given) := by
  subst named
  obtain ⟨sorted, is, same, ascends, -⟩ := FvapiProof.Json.object_law given
  rw [is]
  obtain ⟨ints, strings, depth, keys⟩ := members_fit fun member inside =>
    have inside := same.mem_iff.mp inside
    ⟨short _ (List.mem_map_of_mem inside), each member inside⟩
  refine ⟨ints, strings, ?_, ?_⟩
  · simp only [FvapiSpec.Json.depth]
    omega
  · simp only [FvapiSpec.Json.keysAscend, keys, Bool.and_true, decide_eq_true_eq]
    have apart : (sorted.map Prod.fst).Nodup := (same.map Prod.fst).nodup_iff.mpr once
    refine (List.pairwise_map.mpr ascends).imp₂ (fun _ _ le ne => strict le ne) apart

/-! ## Its form -/

theorem object_denotes {fields : List Field} {given : List (String × Value)}
    (names allowed : List String) (named : given.map Prod.fst = names)
    (listed : fields.map Prod.fst = allowed) (once : names.Nodup) (known : names ⊆ allowed)
    (each : FieldsDenote fields (Value.object given)) :
    Denotes (.record fields) (Value.object given) := by
  subst named listed
  obtain ⟨sorted, is, same, -, -⟩ := FvapiProof.Json.object_law given
  rw [is] at each ⊢
  exact ⟨(same.map Prod.fst).nodup_iff.mpr once, fun member inside =>
    known (List.mem_map_of_mem (same.mem_iff.mp inside)), each⟩

theorem with_field {name : String} {needed : Bool} {schema : Schema} {rest : List Field}
    {value child : Value} (is : member value name = some child) (good : Denotes schema child)
    (after : FieldsDenote rest value) :
    FieldsDenote ((name, needed, schema) :: rest) value := by
  unfold FieldsDenote
  rw [is]
  exact ⟨good, after⟩

theorem without_field {name : String} {schema : Schema} {rest : List Field} {value : Value}
    (is : member value name = none) (after : FieldsDenote rest value) :
    FieldsDenote ((name, false, schema) :: rest) value := by
  unfold FieldsDenote
  rw [is]
  exact ⟨rfl, after⟩

/-! ## Records of the store -/

theorem at_json (fields : List (String × Value)) (name : String) :
    member (jsonObject fields) name =
      (fields.find? fun field => field.1 == name).map Prod.snd := at_name fields name

theorem depth_members {d : Nat} : ∀ {members : List (String × Value)},
    (∀ given ∈ members, FvapiSpec.Json.depth given.2 ≤ d) → depthMembers members ≤ d
  | [], _ => Nat.zero_le _
  | (_, _) :: _, all => by
    simp only [depthMembers]
    exact Nat.max_le.mpr ⟨all _ (List.mem_cons_self ..),
      depth_members fun given inside => all given (List.mem_cons_of_mem _ inside)⟩

/-- A record of scalars has one level. -/
theorem scalars_flat {d : Nat} {fields : List Field} {value : Value}
    (scalars : ∀ field ∈ fields, ∃ kind, field.2.2 = .scalar kind)
    (shape : Denotes (.record fields) value) (fits : Fits d value) : Fits 1 value := by
  refine ⟨fits.ints, fits.strings, ?_, fits.keys⟩
  cases value with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj members =>
    have flat : depthMembers members ≤ 0 := depth_members fun given inside => by
      obtain ⟨field, among, named⟩ := List.mem_map.mp (shape.2.1 given inside)
      obtain ⟨name, needed, schema⟩ := field
      obtain ⟨kind, is⟩ := scalars _ among
      cases is
      have there := FvapiProof.Store.Formats.member_of_mem members shape.1 given inside
      rw [← named] at there
      have good := FvapiProof.Store.SnapshotLocal.field_denotes shape among there
      obtain ⟨_, child⟩ := given
      cases child with
      | arr _ | obj _ => cases kind <;> cases good
      | null | bool _ | int _ | str _ => exact Nat.le_refl 0
    simp only [FvapiSpec.Json.depth]
    omega

/-- An envelope's names. -/
abbrev headers : List String := ["format", "kind", "version", "requires", "payload"]

theorem envelope_denotes {kind : Kind} {schema : Schema} {payload : Value}
    (is : Denotes schema payload) :
    Denotes (envelopeSchema schema) (makeEnvelope kind payload) := by
  have format : Denotes (atom .label) (.str "fvapi.store.v1") :=
    (scalar_exact .label _).mp (by decide)
  have named : Denotes (atom .ident) (.str (kindName kind)) := by
    cases kind <;> exact (scalar_exact .ident _).mp (by decide)
  have version : Denotes (atom .positive) (.int 1) := (scalar_exact .positive _).mp (by decide)
  have requires : Denotes (.array 0 32 (atom .ident)) (.arr []) :=
    ⟨Nat.le_refl 0, Nat.zero_le _, nofun⟩
  exact object_denotes headers headers rfl rfl (by decide) (by decide) <|
    with_field ((at_name _ _).trans rfl) format <|
    with_field ((at_name _ _).trans rfl) named <|
    with_field ((at_name _ _).trans rfl) version <|
    with_field ((at_name _ _).trans rfl) requires <|
    with_field ((at_name _ _).trans rfl) is trivial

/-- A payload that has its form + its place in the profile = the record of its canonical text. -/
theorem record_encoded {kind : Kind} {payload : Value} (admissible : PayloadAdmissible kind payload)
    (object : Denotes .object payload) (fits : Fits 31 payload) :
    RecordEncoding kind payload (FvapiSpec.Json.canonical (makeEnvelope kind payload)) := by
  have valid : FvapiSpec.Json.Valid (makeEnvelope kind payload) := by
    refine fits_valid.mp (object_fits headers rfl (by decide) (by decide) fun given inside => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl
    · exact fits_str (by decide)
    · exact fits_str (by cases kind <;> decide)
    · exact fits_int (n := 1) (by decide)
    · exact list_fits nofun
    · exact fits
  have at_ : ∀ name, member (makeEnvelope kind payload) name = _ := at_json _
  refine ⟨makeEnvelope kind payload, ⟨FvapiProof.Json.round_trip _ valid, valid, rfl,
    envelope_denotes object, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, admissible⟩
  · simp only [arrayAt, at_]
    exact .nil
  · simp only [textAt, at_]
    rfl
  · simp only [textAt, at_]
    exact FvapiProof.Store.SnapshotLocal.kind_of_name kind
  · simp only [numberAt, at_]
    rfl
  · simp only [arrayAt, at_]
    rfl
  · simp only [field, at_]
    rfl

/-- Its text is neither empty nor longer than a reference can say. -/
theorem encoded_size {kind : Kind} {payload : Value} (is : Denotes (payloadSchema kind) payload)
    (allowed : FvapiProof.Store.Formats.generationSchema (envelopeSchema (payloadSchema kind)) =
      true) (small : recordBound kind ≤ maxNumber) :
    1 ≤ (FvapiSpec.Json.canonical (makeEnvelope kind payload)).length ∧
      (FvapiSpec.Json.canonical (makeEnvelope kind payload)).length ≤ maxNumber := by
  refine ⟨?_, Nat.le_trans (FvapiProof.Store.Formats.schema_length_bound _ _ allowed
    (envelope_denotes is)) small⟩
  simp [makeEnvelope, jsonObject, FvapiSpec.Json.canonical]

end FvapiProof.Lookup.Forms
