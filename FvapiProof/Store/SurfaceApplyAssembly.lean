import FvapiProof.Store.SurfaceApplyExact
import FvapiProof.Store.SurfaceApplyConformance
import FvapiProof.Store.SnapshotAllocation

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel FvapiSpec.Store.Formats

/-- All fields delegate to actual adapters, including the closed snapshot/allocator bridge. -/
def bindProductionSurfaceFields (implementation : Fvapi.Store.OwnerPolicy) (caller : String)
    (base : PureSurface) : PureSurface :=
  bindSnapshotSurfaceFields implementation caller FvapiProof.Store.Snapshot.snapshotBridge
    (bindAllocation base)

theorem productionSurfaceFieldsIndependent (implementation : Fvapi.Store.OwnerPolicy)
    (caller : String) (first second : PureSurface) :
    bindProductionSurfaceFields implementation caller first =
      bindProductionSurfaceFields implementation caller second := rfl

theorem surfaceConformsOfRemaining (implementation : Fvapi.Store.OwnerPolicy)
    (policy : OwnerPolicy) (bridge : OwnerBridge implementation policy) (laws : policy.Laws)
    (caller : String) (base : PureSurface)
    (historyAppend : HistoryAppendExactFor (bindHistory caller base))
    (snapshot : SnapshotExactFor (bindModelFields
      (bindSnapshotFields FvapiProof.Store.Snapshot.snapshotBridge base)))
    (startup : StartupExactFor (FvapiProof.Store.Startup.bind base)) :
    SurfaceConforms policy (bindProductionSurfaceFields implementation caller base) :=
  snapshotSurfaceConformsOfComponents applyPreserves implementation policy bridge laws caller
    FvapiProof.Store.Snapshot.snapshotBridge (bindAllocation base) historyAppend snapshot startup
    (FvapiProof.Store.Snapshot.allocationFieldsExact base).2.2

/-- Spec non-vacuity only; shipped conformance uses the actual implementation + OwnerBridge. -/
theorem pureSurfaceRealizableOfRemaining (caller : String) (base : PureSurface)
    (historyAppend : HistoryAppendExactFor (bindHistory caller base))
    (snapshot : SnapshotExactFor (bindModelFields
      (bindSnapshotFields FvapiProof.Store.Snapshot.snapshotBridge base)))
    (startup : StartupExactFor (FvapiProof.Store.Startup.bind base)) :
    FvapiSpec.StoreCoherence.PureSurfaceRealizable :=
  pureSurfaceRealizableOfSnapshotComponents applyPreserves caller
    FvapiProof.Store.Snapshot.snapshotBridge (bindAllocation base) historyAppend snapshot startup
    (FvapiProof.Store.Snapshot.allocationFieldsExact base).2.2

#print axioms productionSurfaceFieldsIndependent
#print axioms surfaceConformsOfRemaining
#print axioms pureSurfaceRealizableOfRemaining

end FvapiProof.Store.Model
