import FvapiProof.Store.Formats.Cache
import FvapiProof.Store.Formats.ModelValues

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreModel FvapiProof.Store.Formats

@[simp] theorem model_kind_back (kind : Kind) : fromKind kind = Convert.kindBack kind := by
  cases kind <;> rfl

@[simp] theorem model_record_back (reference : AnyRecordRef) :
    fromAnyRecordRef reference = Convert.recordBack reference := by
  simp only [fromAnyRecordRef, Convert.recordBack, model_kind_back]
  rfl

@[simp] theorem model_object (reference : Fvapi.Store.ObjectRef) :
    toObjectRef reference = Convert.object reference := by
  cases reference <;> simp only [toObjectRef, Convert.object, model_blob, model_record]

@[simp] theorem model_object_back (reference : ObjectRef) :
    fromObjectRef reference = Convert.objectBack reference := by
  cases reference <;> simp only [fromObjectRef, Convert.objectBack, model_record_back]
  rfl

@[simp] theorem model_world (world : Fvapi.Store.World) : toWorld world = Convert.world world := by
  simp only [toWorld, Convert.world, model_object_back, model_record_back]

@[simp] theorem model_world_back (world : World) : fromWorld world = Convert.worldBack world := by
  simp only [fromWorld, Convert.worldBack, model_object, model_record]

theorem snapshotBridge : SnapshotBridge where
  toBound := by
    intro world bound
    obtain ⟨cache, rfl⟩ := bound
    refine ⟨Convert.cache cache, ?_⟩
    rw [model_world]
    exact cache_world_exact cache
  fromBound := by
    intro world bound
    obtain ⟨cache, selected⟩ := bound
    let native := Convert.cacheBack cache
    have rebuilt : CacheWorld cache (Convert.world (Fvapi.Store.cacheWorld native)) := by
      simpa only [native, cache_roundtrip_spec] using cache_world_exact native
    have same := cache_world_unique selected rebuilt
    refine ⟨native, ?_⟩
    rw [same, model_world_back, world_roundtrip_prod]

#print axioms snapshotBridge
#print axioms model_world
#print axioms model_world_back

end FvapiProof.Store.Snapshot
