import FvapiProof.Store.SurfaceBatchExact
import FvapiProof.Store.SurfaceCheckpoint
import FvapiProof.Store.SurfaceSeek
import FvapiProof.Store.Startup
import FvapiProof.Store.Formats
import FvapiProof.Store.Model.Adapter

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel FvapiSpec.Store.Formats

/-- The append half alone stays open; production seek is already exact. -/
def HistoryAppendExactFor (surface : PureSurface) : Prop :=
  ∀ old added, old.Valid →
    ((∃ next, AppendDirectory old next added) → ∃ actual,
      surface.appendDirectory old added = .ok actual ∧ AppendDirectory old actual added) ∧
    ((∀ next, ¬ AppendDirectory old next added) →
      surface.appendDirectory old added = .error .invalid)

/-- Cursor allocation is outside SnapshotExactFor; counter/reservation are already exact. -/
def CursorAllocationExactFor (surface : PureSurface) : Prop :=
  ∀ limits table now context position retained pinned entropy result, limits.Valid →
    CursorTableValid table → EntropyValid entropy →
    (surface.allocateCursor limits table now context position retained pinned entropy = result ↔
      CursorAllocation limits table now context position retained pinned entropy result)

/-- Supplied base carries the unresolved snapshot fields, never default/stub functions. -/
def bindSurfaceFields (implementation : Fvapi.Store.OwnerPolicy) (caller : String)
    (base : PureSurface) : PureSurface :=
  bindPublicFields implementation (bindTypedFields implementation
    (FvapiProof.Store.Startup.bind (bindHistory caller
      (bindCheckpoint (bindIndex (bindFormats (bindModelFields base)))))))

theorem surfaceConformsOfComponents (preserves : FvapiSpec.StoreCoherence.ApplyPreserves)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (laws : policy.Laws) (caller : String)
    (base : PureSurface)
    (historyAppend : HistoryAppendExactFor (bindHistory caller base))
    (snapshot : SnapshotExactFor (bindModelFields base))
    (startup : StartupExactFor (FvapiProof.Store.Startup.bind base))
    (cursorAllocation : CursorAllocationExactFor base) :
    SurfaceConforms policy (bindSurfaceFields implementation caller base) := by
  refine ⟨laws, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change EnvelopeExactFor (bindFormats base)
    exact FvapiProof.Store.Formats.envelope_exact base
  · change CurrentExactFor (bindFormats base)
    exact FvapiProof.Store.Formats.current_exact base
  · change TypedProposalExactFor policy
      (bindPublicFields implementation (bindTypedFields implementation base))
    exact typedFieldsExactOfPreserves preserves implementation policy bridge laws base
  · change ApplyExactFor policy (bindPublicFields implementation base)
    exact publicFieldsExact implementation policy bridge base
  · change BatchExactFor policy (bindPublicFields implementation base)
    exact publicBatchFieldsExactOfPreserves preserves implementation policy bridge base laws
  · change StartupExactFor (FvapiProof.Store.Startup.bind base)
    exact startup
  · change IndexExactFor (bindIndex base)
    exact indexFieldExact base
  · change CheckpointExactFor (bindCheckpoint base)
    exact checkpointFieldExact base
  · constructor
    · change HistoryAppendExactFor (bindHistory caller base)
      exact historyAppend
    · exact FvapiProof.Store.History.productionSeekExact base caller
  · change SnapshotExactFor (bindModelFields base)
    exact snapshot
  · change AllocationExactFor (bindModelFields base)
    exact ⟨counterFieldExact base, reserveFieldExact base, cursorAllocation⟩

/-- Logical realization only: classical Bool reflection is not a shipped owner-policy factory. -/
theorem ownerBridgeRealizable (policy : OwnerPolicy) :
    ∃ implementation, OwnerBridge implementation policy := by
  classical
  refine ⟨{
    lookup := fun state request => decide (policy.lookup (toState state) (toLookup request))
    check := fun state request => decide (policy.check (toState state) (toCheck request))
    workflow := fun state row request => decide
      (policy.workflow (toState state) (toRow row) (toUpdate request))
    admission := fun state request => decide
      (policy.admission (toState state) (toAdmission request))
    issuance := fun state caller receipt => decide (policy.issuance (toState state) caller receipt)
    semanticFailure := fun state request => decide
      (policy.semanticFailure (toState state) (toSemanticFailure request))
    provision := fun state ref => decide
      (policy.provision (toState state) (toAnyRecordRef ref)) }, ?_⟩
  simp [OwnerBridge]

/-- Mathematical existence remains conditional on every explicitly unproved component. -/
theorem pureSurfaceRealizableOfComponents (preserves : FvapiSpec.StoreCoherence.ApplyPreserves)
    (caller : String) (base : PureSurface)
    (historyAppend : HistoryAppendExactFor (bindHistory caller base))
    (snapshot : SnapshotExactFor (bindModelFields base))
    (startup : StartupExactFor (FvapiProof.Store.Startup.bind base))
    (cursorAllocation : CursorAllocationExactFor base) :
    FvapiSpec.StoreCoherence.PureSurfaceRealizable := by
  intro policy laws
  obtain ⟨implementation, bridge⟩ := ownerBridgeRealizable policy
  exact ⟨bindSurfaceFields implementation caller base,
    surfaceConformsOfComponents preserves implementation policy bridge laws caller base
      historyAppend snapshot startup cursorAllocation⟩

/-- E-A38 snapshot operations also delegate to their actual facade; allocation stays explicit. -/
def bindSnapshotSurfaceFields (implementation : Fvapi.Store.OwnerPolicy) (caller : String)
    (snapshotBridge : SnapshotBridge) (base : PureSurface) : PureSurface :=
  bindSurfaceFields implementation caller (bindSnapshotFields snapshotBridge base)

theorem snapshotSurfaceConformsOfComponents (preserves : FvapiSpec.StoreCoherence.ApplyPreserves)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (laws : policy.Laws) (caller : String)
    (snapshotBridge : SnapshotBridge) (base : PureSurface)
    (historyAppend : HistoryAppendExactFor (bindHistory caller base))
    (snapshot : SnapshotExactFor (bindModelFields (bindSnapshotFields snapshotBridge base)))
    (startup : StartupExactFor (FvapiProof.Store.Startup.bind base))
    (cursorAllocation : CursorAllocationExactFor base) :
    SurfaceConforms policy
      (bindSnapshotSurfaceFields implementation caller snapshotBridge base) :=
  surfaceConformsOfComponents preserves implementation policy bridge laws caller
    (bindSnapshotFields snapshotBridge base) historyAppend snapshot startup cursorAllocation

theorem pureSurfaceRealizableOfSnapshotComponents
    (preserves : FvapiSpec.StoreCoherence.ApplyPreserves)
    (caller : String) (snapshotBridge : SnapshotBridge) (base : PureSurface)
    (historyAppend : HistoryAppendExactFor (bindHistory caller base))
    (snapshot : SnapshotExactFor (bindModelFields (bindSnapshotFields snapshotBridge base)))
    (startup : StartupExactFor (FvapiProof.Store.Startup.bind base))
    (cursorAllocation : CursorAllocationExactFor base) :
    FvapiSpec.StoreCoherence.PureSurfaceRealizable :=
  pureSurfaceRealizableOfComponents preserves caller (bindSnapshotFields snapshotBridge base)
    historyAppend snapshot startup cursorAllocation

#print axioms surfaceConformsOfComponents
#print axioms ownerBridgeRealizable
#print axioms pureSurfaceRealizableOfComponents
#print axioms snapshotSurfaceConformsOfComponents
#print axioms pureSurfaceRealizableOfSnapshotComponents

end FvapiProof.Store.Model
