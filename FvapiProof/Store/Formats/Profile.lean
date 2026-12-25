import FvapiProof.Store.Formats.Cache
import FvapiProof.Store.Formats.Graph

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store Fvapi.Json

theorem target_names_exact (raw : Value) :
    Fvapi.Store.canonicalTargetNames raw = canonicalTargetNames raw := by
  simp only [Fvapi.Store.canonicalTargetNames, canonicalTargetNames, field_equal, array_equal]
  rfl

theorem profile_identities_exact (descriptor raw execution targets : Value) :
    Fvapi.Store.profileIdentities descriptor raw execution targets = true ↔
      ProfileIdentities descriptor raw execution targets := by
  simp only [Fvapi.Store.profileIdentities, ProfileIdentities, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, field_equal, text_equal, array_equal, target_names_exact]
  constructor
  · rintro ⟨⟨profile, build, runtime, runtimeHash, executable, source, targets, captured⟩, names⟩
    exact ⟨profile, build, runtime, names, runtimeHash, executable, source, targets, captured⟩
  · rintro ⟨profile, build, runtime, names, runtimeHash, executable, source, targets, captured⟩
    exact ⟨⟨profile, build, runtime, runtimeHash, executable, source, targets, captured⟩, names⟩

theorem execution_schema :
    Convert.schema Fvapi.Store.executionBlobSchema = executionBlobSchema := rfl

theorem targets_schema : Convert.schema Fvapi.Store.targetsBlobSchema = targetsBlobSchema := rfl

theorem canonical_bytes_exact (bytes : Bytes) (value : Value) :
    (match Fvapi.Json.decode bytes.toByteArray with
     | .ok decoded => if bytes = (Fvapi.Json.print decoded).data.toList then some decoded else none
     | _ => none) =
        some value ↔ FvapiSpec.Json.Outcome bytes (.ok value) ∧ FvapiSpec.Json.Valid value ∧
          bytes = FvapiSpec.Json.canonical value := by
  cases decoded : Fvapi.Json.decode bytes.toByteArray with
  | error error =>
    have absent : ¬ FvapiSpec.Json.Outcome bytes (.ok value) := by
      intro good
      have actual : Fvapi.Json.decode bytes.toByteArray = .ok value := by
        apply (FvapiProof.Json.decode_exact _ _).mpr
        simpa only [List.toList_data_toByteArray] using good
      rw [decoded] at actual
      cases actual
    simp [absent]
  | ok actual =>
    have outcome : FvapiSpec.Json.Outcome bytes (.ok actual) := by
      simpa only [List.toList_data_toByteArray] using
        (FvapiProof.Json.decode_exact _ _).mp decoded
    have valid := FvapiProof.Json.decode_valid _ _ decoded
    by_cases canonical : bytes = (Fvapi.Json.print actual).data.toList
    · simp only [ite_eq_left canonical, Option.some.injEq]
      constructor
      · intro same
        cases same
        exact ⟨outcome, valid, canonical.trans (FvapiProof.Json.print_exact _)⟩
      · rintro ⟨other, _, _⟩
        exact json_decode_unique outcome other
    · simp only [ite_eq_right canonical, reduceCtorEq, false_iff]
      rintro ⟨other, _, encoded⟩
      have same := json_decode_unique outcome other
      cases same
      exact canonical (encoded.trans (FvapiProof.Json.print_exact _).symm)

theorem canonical_blob_exact (world : Fvapi.Store.World) (reference value : Value) :
    Fvapi.Store.canonicalBlob? world reference = some value ↔
      CanonicalBlobValue (Convert.world world) reference value := by
  have projected := object_ref_of reference
  unfold Fvapi.Store.canonicalBlob?
  cases found : Fvapi.Store.objectRefOf reference with
  | none =>
    simp only [found, Option.map_none] at projected
    simp [CanonicalBlobValue, ← projected]
  | some ref =>
    cases ref with
    | record ref =>
      simp only [found, Option.map_some, Convert.object] at projected
      simp [CanonicalBlobValue, ← projected]
    | blob ref =>
      simp only [found, Option.map_some, Convert.object] at projected
      cases bytesAt : world.bytes (.blob ref) with
      | none =>
        simp [CanonicalBlobValue, ← projected, Convert.world, Convert.objectBack,
          blob_roundtrip_prod, bytesAt]
      | some bytes =>
        cases decoded : Fvapi.Json.decode bytes.toByteArray with
        | error error =>
          simpa [CanonicalBlobValue, ← projected, Convert.world, Convert.objectBack,
            blob_roundtrip_prod, bytesAt, decoded] using canonical_bytes_exact bytes value
        | ok actual =>
          simpa [CanonicalBlobValue, ← projected, Convert.world, Convert.objectBack,
            blob_roundtrip_prod, bytesAt, decoded] using canonical_bytes_exact bytes value

theorem execution_denotes (value : Value) :
    Fvapi.Store.Denotes Fvapi.Store.executionBlobSchema value ↔
      Denotes executionBlobSchema value :=
  (schema_exact _ value).trans (by rw [execution_schema])

theorem targets_denotes (value : Value) :
    Fvapi.Store.Denotes Fvapi.Store.targetsBlobSchema value ↔
      Denotes targetsBlobSchema value :=
  (schema_exact _ value).trans (by rw [targets_schema])

theorem profile_details_exact (world : Fvapi.Store.World) (descriptor raw value : Value) :
    Fvapi.Store.profileDetails? world descriptor raw = some value ↔
      (∃ execution targets,
        CanonicalBlobValue (Convert.world world) (field (field descriptor "execution") "blob")
          execution ∧ Denotes executionBlobSchema execution ∧
        CanonicalBlobValue (Convert.world world)
          (field (field (field descriptor "comparator") "targets") "blob") targets ∧
        Denotes targetsBlobSchema targets ∧ ProfileIdentities descriptor raw execution targets) ∧
      raw = value := by
  unfold Fvapi.Store.profileDetails?
  simp only [field_equal, ← canonical_blob_exact, ← execution_denotes, ← targets_denotes,
    ← profile_identities_exact]
  cases executionAt : Fvapi.Store.canonicalBlob? world
      (Fvapi.Store.field (Fvapi.Store.field descriptor "execution") "blob") with
  | none => simp
  | some execution =>
    cases targetsAt : Fvapi.Store.canonicalBlob? world
        (Fvapi.Store.field (Fvapi.Store.field (Fvapi.Store.field descriptor "comparator")
          "targets") "blob") with
    | none => simp
    | some targets =>
      by_cases accepted :
          (decide (Fvapi.Store.Denotes Fvapi.Store.executionBlobSchema execution ∧
            Fvapi.Store.Denotes Fvapi.Store.targetsBlobSchema targets) &&
            Fvapi.Store.profileIdentities descriptor raw execution targets) = true
      · simp_all [Bool.and_eq_true, and_assoc]
      · simp_all [Bool.and_eq_true, and_assoc]

#print axioms profile_identities_exact
#print axioms canonical_blob_exact

theorem outcome_decode_bytes (bytes : Bytes) (result : Except DecodeError Value) :
    FvapiSpec.Json.Outcome bytes result ↔ Fvapi.Json.decode bytes.toByteArray = result := by
  simpa only [List.toList_data_toByteArray] using
    (FvapiProof.Json.decode_exact bytes.toByteArray result).symm

theorem hash_print_exact (hash : Fvapi.Store.Hash) (value : Value) :
    (Convert.hash hash (FvapiSpec.Json.canonical value)).hex =
      (hash (Fvapi.Json.print value).data.toList).hex := by
  rw [FvapiProof.Json.print_exact]
  rfl

theorem profile_raw_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (descriptor value : Value) : Fvapi.Store.profileRaw? hash world descriptor = some value ↔
      ProfileBytes (Convert.hash hash) (Convert.world world) descriptor value := by
  have projected := object_ref_of
    (Fvapi.Store.field (Fvapi.Store.field descriptor "profile") "blob")
  unfold Fvapi.Store.profileRaw? ProfileBytes
  simp only [field_equal, text_equal, number_equal, outcome_decode_bytes, hash_print_exact]
  cases found : Fvapi.Store.objectRefOf
      (Fvapi.Store.field (Fvapi.Store.field descriptor "profile") "blob") with
  | none =>
    simp only [found, Option.map_none] at projected
    simp [← projected]
  | some ref =>
    cases ref with
    | record ref =>
      simp only [found, Option.map_some, Convert.object] at projected
      simp [← projected]
    | blob ref =>
      simp only [found, Option.map_some, Convert.object] at projected
      cases bytesAt : world.bytes (.blob ref) with
      | none =>
        simp [← projected, Convert.world, Convert.objectBack, blob_roundtrip_prod, bytesAt]
      | some bytes =>
        cases decoded : Fvapi.Json.decode bytes.toByteArray with
        | error error =>
          simp [← projected, Convert.world, Convert.objectBack, blob_roundtrip_prod, bytesAt,
            decoded]
        | ok actual =>
          cases actual with
          | null | bool _ | int _ | str _ | arr _ =>
            simp [← projected, Convert.world, Convert.objectBack, blob_roundtrip_prod, bytesAt,
              decoded]
          | obj members =>
            by_cases headers : Fvapi.Store.numberAt (.obj members) "version" = 2 ∧
                Fvapi.Store.textAt (.obj members) "id" =
                  Fvapi.Store.textAt descriptor "profile_id" ∧
                Fvapi.Store.textAt descriptor "profile_id" = "sha256:" ++
                  (hash (Fvapi.Json.print
                    (.obj (members.filter fun kv => kv.1 != "id"))).data.toList).hex
            · by_cases same : value = .obj members
              · subst value
                simpa [← projected, Convert.world, Convert.objectBack, blob_roundtrip_prod,
                  bytesAt, decoded, headers, field_equal] using
                  profile_details_exact world descriptor (.obj members) (.obj members)
              · have absent : Fvapi.Store.profileDetails? world descriptor (.obj members) ≠
                    some value := by
                  intro present
                  exact same ((profile_details_exact world descriptor (.obj members) value).mp
                    present).2.symm
                simp [← projected, Convert.world, Convert.objectBack, blob_roundtrip_prod,
                  bytesAt, decoded, headers, same, absent]
            · by_cases same : value = .obj members
              · subst value
                simp [← projected, Convert.world, Convert.objectBack, blob_roundtrip_prod,
                  bytesAt, decoded, headers]
                intro version identity digest
                exact False.elim (headers ⟨version, identity, digest⟩)
              · simp [← projected, Convert.world, Convert.objectBack, blob_roundtrip_prod,
                  bytesAt, decoded, headers, same]

#print axioms profile_raw_exact

theorem cross_record_profile_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (production : Fvapi.Store.State) (model : State) (descriptor : Value) :
    Fvapi.Store.crossRecord hash production world .verificationProfile descriptor = true ↔
      CrossRecord (Convert.hash hash) model (Convert.world world)
        .verificationProfile descriptor := by
  simp only [Fvapi.Store.crossRecord, CrossRecord]
  cases found : Fvapi.Store.profileRaw? hash world descriptor with
  | none =>
    have absent : ∀ raw, ¬ ProfileBytes (Convert.hash hash) (Convert.world world)
        descriptor raw := by
      intro raw valid
      have accepted := (profile_raw_exact hash world descriptor raw).mpr valid
      rw [found] at accepted
      cases accepted
    simp [absent]
  | some raw =>
    have valid := (profile_raw_exact hash world descriptor raw).mp found
    simp only [Option.isSome_some, true_iff]
    exact ⟨raw, valid⟩

#print axioms cross_record_profile_exact

end FvapiProof.Store.Formats
