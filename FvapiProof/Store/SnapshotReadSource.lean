import FvapiProof.Store.SnapshotReadRecord
import FvapiProof.Store.TraversalWorld
import FvapiProof.Store.TraversalComplete

open private Fvapi.Store.snapshotSource from FvapiRef.Store.Collections

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreModel FvapiProof.Store.Formats

theorem snapshotWorldKeyed (snapshot : Fvapi.Store.SnapshotData)
    (left right : Fvapi.Store.ObjectRef) (same : Fvapi.Store.objectKey left =
      Fvapi.Store.objectKey right) : snapshot.world.bytes left = snapshot.world.bytes right := by
  obtain ⟨cache, world⟩ := snapshot.worldBinding
  rw [world]
  simp only [Fvapi.Store.cacheWorld, same]

theorem snapshotSourceWorld (snapshot : Fvapi.Store.SnapshotData) :
    FvapiProof.Store.Traversal.SourceWorld
      (fun key => Convert.source (Fvapi.Store.snapshotSource snapshot (Convert.keyBack key)))
      (Convert.world snapshot.world) := by
  obtain ⟨cache, world⟩ := snapshot.worldBinding
  have cached : CacheWorld (Convert.cache cache) (Convert.world snapshot.world) := by
    rw [world]
    exact cache_world_exact cache
  constructor
  · intro reference
    cases reference with
    | blob reference =>
      let probe : Fvapi.Store.ObjectRef := .blob ⟨Convert.digestBack reference.digest, 0⟩
      have same : snapshot.world.bytes (Convert.objectBack (.blob reference)) =
          snapshot.world.bytes probe := snapshotWorldKeyed snapshot _ _ rfl
      simp only [Convert.objectBack] at same
      simp only [Convert.world, Convert.objectBack, objectKey, Convert.keyBack,
        Convert.spaceBack, Fvapi.Store.snapshotSource]
      rw [same]
      cases snapshot.world.bytes probe <;> rfl
    | record reference =>
      let probe : Fvapi.Store.ObjectRef := .record ⟨.generation, Convert.digestBack
        reference.digest, 1⟩
      have same : snapshot.world.bytes (Convert.objectBack (.record reference)) =
          snapshot.world.bytes probe := snapshotWorldKeyed snapshot _ _ rfl
      simp only [Convert.objectBack] at same
      simp only [Convert.world, Convert.objectBack, objectKey, Convert.keyBack,
        Convert.spaceBack, Fvapi.Store.snapshotSource]
      rw [same]
      cases snapshot.world.bytes probe <;> rfl
  · intro reference payload
    rw [cached.2 reference payload]
    constructor
    · rintro ⟨bytes, present, outcome⟩
      exact ⟨bytes, present, (envelope_success_exact reference.kind payload bytes).mp outcome⟩
    · rintro ⟨bytes, present, encoding⟩
      exact ⟨bytes, present, (envelope_success_exact reference.kind payload bytes).mpr encoding⟩

theorem snapshotClosureReadable (hash : Hash) (limits : Limits)
    (snapshot : Fvapi.Store.SnapshotData)
    (representation : Representation hash limits (toState snapshot.state)
      (toAddress snapshot.address) (Convert.world snapshot.world) (toRecordRef snapshot.root)) :
    ∃ cache reads, VisitList hash
      (fun key => Convert.source (Fvapi.Store.snapshotSource snapshot (Convert.keyBack key))) []
      [.record (toRecordRef snapshot.root).erase] (.ok cache) reads :=
  FvapiProof.Store.Traversal.closure_success hash _ (Convert.world snapshot.world)
    (snapshotSourceWorld snapshot) _ representation.2.2.2.2.1

end FvapiProof.Store.Snapshot
