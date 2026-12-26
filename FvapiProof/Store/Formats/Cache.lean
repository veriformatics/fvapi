import Fvapi.Store.Graph
import FvapiProof.Store.Formats.Codec
import FvapiProof.Store.Formats.Bridge

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store Fvapi.Json
open FvapiSpec.StoreModel (toBytes)

theorem key_of_object (ref : Fvapi.Store.ObjectRef) :
    Convert.key (Fvapi.Store.objectKey ref) = objectKey (Convert.object ref) := by
  cases ref <;> rfl

theorem key_back_of_object (ref : ObjectRef) :
    Fvapi.Store.objectKey (Convert.objectBack ref) = Convert.keyBack (objectKey ref) := by
  cases ref <;> rfl

theorem key_beq (left right : Fvapi.Store.ObjectKey) :
    (Convert.key left == Convert.key right) = (left == right) := by
  change decide (Convert.key left = Convert.key right) = decide (left = right)
  by_cases same : left = right
  · subst right
    simp
  · have different : Convert.key left ≠ Convert.key right := by
      intro equality
      apply same
      simpa only [key_roundtrip_prod] using congrArg Convert.keyBack equality
    simp [same, different]

theorem cached_exact (cache : Fvapi.Store.ReadCache) (key : Fvapi.Store.ObjectKey) :
    (Fvapi.Store.cached cache key).map Convert.cacheEntry =
      cached (Convert.cache cache) (Convert.key key) := by
  unfold Fvapi.Store.cached cached Convert.cache
  rw [List.find?_map]
  simp only [Function.comp_def, Convert.cacheEntry, key_beq]

theorem cached_back_exact (cache : Fvapi.Store.ReadCache) (key : ObjectKey) :
    cached (Convert.cache cache) key =
      (Fvapi.Store.cached cache (Convert.keyBack key)).map Convert.cacheEntry := by
  simpa only [key_roundtrip_spec] using (cached_exact cache (Convert.keyBack key)).symm

theorem cache_world_exact (cache : Fvapi.Store.ReadCache) :
    CacheWorld (Convert.cache cache) (Convert.world (Fvapi.Store.cacheWorld cache)) := by
  constructor
  · intro ref
    simp only [Convert.world, Fvapi.Store.cacheWorld, key_back_of_object,
      cached_back_exact, Option.map_map, Function.comp_def, Convert.cacheEntry]
  · intro ref payload
    cases found : Fvapi.Store.cached cache
        (Fvapi.Store.objectKey (.record (Convert.recordBack ref))) with
    | none => simp [Convert.world, Fvapi.Store.cacheWorld, Convert.objectBack, found]
    | some entry =>
      have found' : Fvapi.Store.cached cache ⟨.record, Convert.digestBack ref.digest⟩ =
          some entry := found
      have exact := decode_record_exact (Convert.kindBack ref.kind) (toBytes entry.bytes)
        (.ok payload)
      simp only [kind_forward, FvapiSpec.StoreModel.bytesRoundTrip] at exact
      cases decoded : Fvapi.Store.decodeRecord (Convert.kindBack ref.kind) entry.bytes with
      | error error =>
        simpa [Convert.world, Fvapi.Store.cacheWorld, Convert.objectBack, Fvapi.Store.objectKey,
          Convert.recordBack, found', decoded, Except.mapError] using exact
      | ok value =>
        simpa [Convert.world, Fvapi.Store.cacheWorld, Convert.objectBack, Fvapi.Store.objectKey,
          Convert.recordBack, found', decoded, Except.mapError] using exact

private theorem option_value_ext (left right : Option Value)
    (same : ∀ value, left = some value ↔ right = some value) : left = right := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some value => have impossible := (same value).mpr rfl; cases impossible
  | some value => exact ((same value).mp rfl).symm

theorem cache_world_unique {cache : ReadCache} {left right : World}
    (hl : CacheWorld cache left) (hr : CacheWorld cache right) : left = right := by
  have bytes : left.bytes = right.bytes :=
    funext fun ref => (hl.1 ref).trans (hr.1 ref).symm
  have records : left.records = right.records := by
    funext ref
    apply option_value_ext
    intro payload
    rw [hl.2 ref payload, hr.2 ref payload, bytes]
  cases left
  cases right
  cases bytes
  cases records
  rfl

theorem cache_world_payload_valid (cache : Fvapi.Store.ReadCache)
    (ref : Fvapi.Store.AnyRecordRef) (payload : Value)
    (found : (Fvapi.Store.cacheWorld cache).records ref = some payload) :
    Fvapi.Store.PayloadAdmissible ref.kind payload := by
  simp only [Fvapi.Store.cacheWorld] at found
  cases selected : Fvapi.Store.cached cache (Fvapi.Store.objectKey (.record ref)) with
  | none => simp [selected] at found
  | some entry =>
    cases decoded : Fvapi.Store.decodeRecord ref.kind entry.bytes with
    | error error => simp [selected, decoded] at found
    | ok actual =>
      simp [selected, decoded] at found
      cases found
      have outcome : EnvelopeOutcome (Convert.kind ref.kind) (toBytes entry.bytes)
          (.ok payload) :=
        (decode_record_exact ref.kind (toBytes entry.bytes) (.ok payload)).mp (by
          rw [FvapiSpec.StoreModel.bytesRoundTrip, decoded]
          rfl)
      cases outcome with
      | ok _ _ admissible => exact (payload_admissible ref.kind _).mpr admissible

#print axioms cache_world_exact
#print axioms cache_world_unique
#print axioms cache_world_payload_valid

end FvapiProof.Store.Formats
