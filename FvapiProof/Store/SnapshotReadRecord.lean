import FvapiProof.Store.SnapshotReadBridge
import FvapiProof.Store.Formats.Model

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreModel FvapiProof.Store.Formats

theorem observeWorldBytes (data : Fvapi.Store.CandidateData) (reference : Fvapi.Store.ObjectRef) :
    data.observe (Fvapi.Store.objectKey reference) =
      ((data.world.bytes reference).map Fvapi.Store.SourceRead.bytes).getD .missing := rfl

theorem readObjectOfOutcome (hash : Hash) (reference : Fvapi.Store.ObjectRef)
    (source : Fvapi.Store.SourceRead) (value : Fvapi.Store.ObjectValue)
    (relation : ObjectRead hash (Convert.object reference) (Convert.source source)
      (.ok (Convert.value value))) :
    Fvapi.Store.readObject (Convert.hashBack hash) reference source = .ok value := by
  have computed := (read_object_exact hash (Convert.object reference) (Convert.source source)
    (.ok (Convert.value value))).mpr relation
  have returned := congrArg (fun result : Except ReadError ObjectValue =>
    (result.mapError Convert.errorBack).map Convert.valueBack) computed
  simp only [Convert.read, object_roundtrip_prod, source_roundtrip_prod] at returned
  cases actual : Fvapi.Store.readObject (Convert.hashBack hash) reference source with
  | error error => simp [actual, Except.map, Except.mapError] at returned
  | ok result =>
    simpa only [actual, Except.map, Except.mapError, value_roundtrip_prod] using returned

theorem recordSnapshotStored (hash : Hash) (data : Fvapi.Store.CandidateData)
    (reference : Fvapi.Store.AnyRecordRef)
    (stored : Stored hash (Convert.world data.world) (.record (Convert.record reference))) :
    ∃ payload, (Convert.world data.world).records (Convert.record reference) = some payload ∧
      Fvapi.Store.recordSnapshot data reference (Convert.hashBack hash) = .ok (jsonObject [
        ("record", refValue (Convert.record reference)), ("payload", payload)]) := by
  obtain ⟨valid, bytes, found, length, digest, payload, record, encoding⟩ := stored
  have nativeBytes : data.world.bytes (.record reference) = some (fromBytes bytes) := by
    simp only [Convert.world, Convert.objectBack, record_roundtrip_prod] at found
    obtain ⟨native, located, rfl⟩ := Option.map_eq_some_iff.mp found
    exact located
  have observed : data.observe (Fvapi.Store.objectKey (.record reference)) =
      .bytes (fromBytes bytes) := by
    rw [observeWorldBytes, nativeBytes]
    rfl
  have envelope := (envelope_success_exact (Convert.kind reference.kind) payload bytes).mpr encoding
  have read : ObjectRead hash (Convert.object (.record reference))
      (Convert.source (data.observe (Fvapi.Store.objectKey (.record reference))))
      (.ok (Convert.value (.record reference.kind payload))) := by
    rw [observed]
    exact ObjectRead.record rfl valid length digest envelope
  have actual := readObjectOfOutcome hash (.record reference) _ (.record reference.kind payload)
    read
  refine ⟨payload, record, ?_⟩
  have referenceValue : refValue (Convert.record reference) = Fvapi.Store.refValue reference := by
    simpa only [model_record] using ref_value_exact reference
  simp only [Fvapi.Store.recordSnapshot, actual, referenceValue]
  rfl

end FvapiProof.Store.Snapshot
