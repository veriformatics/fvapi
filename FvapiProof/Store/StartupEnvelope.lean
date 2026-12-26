import FvapiProof.Store.StartupCurrent

namespace FvapiProof.Store.Startup

open FvapiSpec.Store Fvapi.Json

theorem kind_name_of_parse (name : String) (kind : Kind) (parsed : kindOfName name = some kind) :
    name = kindName kind := by
  unfold kindOfName at parsed
  obtain ⟨matched, _⟩ := List.find?_eq_some_iff_append.mp parsed
  exact (beq_iff_eq.mp matched).symm

theorem absent_record_member (fields : List Field) (members : List (String × Value))
    (shape : Denotes (.record fields) (.obj members)) (name : String)
    (absent : name ∉ fields.map Prod.fst) : member (.obj members) name = none := by
  cases found : member (.obj members) name with
  | none => rfl
  | some child =>
    have present := member_some_mem members name child found
    exact False.elim (absent (shape.2.1 (name, child) present))

theorem record_encoding_canonical (kind : Kind) (payload : Value) (bytes : Bytes)
    (encoded : RecordEncoding kind payload bytes) :
    bytes = FvapiSpec.Json.canonical (makeEnvelope kind payload) := by
  obtain ⟨envelope, generic, supported, payloadAt, _⟩ := encoded
  have shape := generic.2.2.2.1
  have ordered := generic.2.1.2.2.2
  have byteAt := generic.2.2.1
  cases envelope with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj members =>
    have fields : FieldsDenote [required "format" (atom .label), required "kind" (atom .ident),
        required "version" (atom .positive), required "requires" (.array 0 32 (atom .ident)),
        required "payload" .object] (.obj members) := shape.2.2
    obtain ⟨formatValue, formatAt, formatShape⟩ := required_member fields
      (show required "format" (atom .label) ∈ _ by simp)
    obtain ⟨kindValue, kindAt, kindShape⟩ := required_member fields
      (show required "kind" (atom .ident) ∈ _ by simp)
    obtain ⟨versionValue, versionAt, versionShape⟩ := required_member fields
      (show required "version" (atom .positive) ∈ _ by simp)
    obtain ⟨requiresValue, requiresAt, requiresShape⟩ := required_member fields
      (show required "requires" (.array 0 32 (atom .ident)) ∈ _ by simp)
    obtain ⟨payloadValue, payloadPresent, _⟩ := required_member fields
      (show required "payload" .object ∈ _ by simp)
    have payloadSame : payloadValue = payload := by
      simpa only [field, payloadPresent, Option.getD_some] using payloadAt
    subst payloadValue
    cases formatValue <;> simp only [atom, Denotes, ScalarDenotes] at formatShape
    rename_i format
    cases kindValue <;> simp only [atom, Denotes, ScalarDenotes] at kindShape
    rename_i name
    cases versionValue <;> simp only [atom, Denotes, ScalarDenotes] at versionShape
    rename_i version
    cases requiresValue <;> simp only [Denotes] at requiresShape
    rename_i requirements
    have formatSame : format = "fvapi.store.v1" := by
      simpa only [Supported, textAt, formatAt] using supported.1
    have nameSame : name = kindName kind := kind_name_of_parse name kind (by
      simpa only [textAt, kindAt] using supported.2.1)
    have versionNat : version.toNat = 1 := by
      simpa only [numberAt, versionAt] using supported.2.2.1
    have versionSame : version = 1 := by omega
    have requiresSame : requirements = [] := by
      simpa only [arrayAt, requiresAt] using supported.2.2.2
    subst format
    subst name
    subst version
    subst requirements
    let expected : List (String × Value) := [("format", .str "fvapi.store.v1"),
      ("kind", .str (kindName kind)), ("payload", payload), ("requires", .arr []),
      ("version", .int 1)]
    have payloadOrder := member_keys_ascend (.obj members) payload "payload" ordered payloadPresent
    have expectedOrder : FvapiSpec.Json.keysAscend (.obj expected) = true := by
      simp only [expected, FvapiSpec.Json.keysAscend, FvapiSpec.Json.keysAscendMembers,
        List.map_cons, List.map_nil, payloadOrder]
      decide
    have equality : Value.obj members = .obj expected := by
      apply sorted_object_ext members expected ordered expectedOrder
      intro fieldName
      by_cases isFormat : fieldName = "format"
      · subst fieldName
        rw [formatAt]
        simp [expected, member, List.find?]
      by_cases isKind : fieldName = "kind"
      · subst fieldName
        rw [kindAt]
        simp [expected, member, List.find?]
      by_cases isPayload : fieldName = "payload"
      · subst fieldName
        rw [payloadPresent]
        simp [expected, member, List.find?]
      by_cases isRequires : fieldName = "requires"
      · subst fieldName
        rw [requiresAt]
        simp [expected, member, List.find?]
      by_cases isVersion : fieldName = "version"
      · subst fieldName
        rw [versionAt]
        simp [expected, member, List.find?]
      have notKnown : fieldName ∉ ["format", "kind", "version", "requires", "payload"] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact fun h => h.elim isFormat (fun h => h.elim isKind
          (fun h => h.elim isVersion (fun h => h.elim isRequires isPayload)))
      have absent := absent_record_member _ members shape fieldName notKnown
      rw [absent]
      have formatDifferent : ("format" == fieldName) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm isFormat)
      have kindDifferent : ("kind" == fieldName) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm isKind)
      have payloadDifferent : ("payload" == fieldName) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm isPayload)
      have requiresDifferent : ("requires" == fieldName) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm isRequires)
      have versionDifferent : ("version" == fieldName) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm isVersion)
      simp [expected, member, List.find?, formatDifferent, kindDifferent, payloadDifferent,
        requiresDifferent, versionDifferent]
    have expectedAt : Value.obj expected = makeEnvelope kind payload := by
      simp [expected, makeEnvelope, jsonObject, List.mergeSort]
    rw [equality, expectedAt] at byteAt
    exact byteAt

theorem reencode_record (kind : Fvapi.Store.Kind) (payload : Value) (bytes : Bytes)
    (decoded : EnvelopeOutcome (FvapiSpec.Store.Formats.Convert.kind kind) bytes (.ok payload)) :
    FvapiSpec.StoreModel.toBytes (Fvapi.Store.encodeRecord kind payload) = bytes := by
  have encoded : RecordEncoding (FvapiSpec.Store.Formats.Convert.kind kind) payload bytes := by
    cases decoded with
    | ok generic supported admissible => exact ⟨_, generic, supported, rfl, admissible⟩
  rw [FvapiProof.Store.Formats.encode_record_exact]
  exact (record_encoding_canonical _ payload bytes encoded).symm

#print axioms kind_name_of_parse
#print axioms absent_record_member
#print axioms record_encoding_canonical
#print axioms reencode_record

end FvapiProof.Store.Startup
