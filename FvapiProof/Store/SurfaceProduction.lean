import FvapiProof.Store.SurfaceApplyAssembly
import FvapiProof.Store.SurfaceHistoryAppend
import FvapiProof.Store.SnapshotExact
import FvapiProof.Store.StartupExact

/-! The shipped store surface conforms to the reviewed spec. Remaining premises = owner
policy (bridge + laws) and E-A28's visible native residuals: SHA-256 output shape and a
validated outer node caller. -/
namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel FvapiSpec.Store.Formats

theorem productionSurfaceConforms (implementation : Fvapi.Store.OwnerPolicy)
    (policy : OwnerPolicy) (bridge : OwnerBridge implementation policy) (laws : policy.Laws)
    (shape : Sha256Output32) (caller : String)
    (callerValid : ScalarDenotes .token (.str caller)) (base : PureSurface) :
    SurfaceConforms policy (bindProductionSurfaceFields implementation caller base) :=
  surfaceConformsOfRemaining implementation policy bridge laws caller base
    (historyAppendExact shape caller callerValid base)
    (FvapiProof.Store.SnapshotExact.snapshot_exact base)
    (FvapiProof.Store.StartupExact.startup_exact base)

/-- Seeds `bindProductionSurfaceFields`, which overwrites every field
(`productionSurfaceFieldsIndependent`). -/
private def seed : PureSurface where
  decodeRecord _ _ := .error (.io "" 0 none)
  encodeRecord _ _ := []
  decodeCurrent _ := .error (.io "" 0 none)
  encodeCurrent _ := []
  readObject _ _ _ := .error (.io "" 0 none)
  privateApply state _ _ := (state, .error .invalid)
  privateBatch state _ := (state, [])
  decide _ _ := (.error (.semantic .invalid), [])
  decideBatch _ state _ := (state, [])
  startup _ _ _ := (.error (.io "" 0 none), [])
  index _ _ := []
  checkpoint _ _ _ _ _ := .error .invalid
  adoptCheckpoint _ _ _ _ _ := .error .invalid
  appendDirectory _ _ := .error .invalid
  seek _ _ := none
  cursor _ _ _ _ := .invalid
  page _ _ _ _ _ := ⟨[], none, 0⟩
  readSnapshot _ _ _ _ _ := .error .invalid
  pageSnapshot _ _ _ _ _ _ _ _ _ := .error .invalid
  bindCollection _ _ _ _ _ _ _ _ _ := .error .invalid
  releasePin pinned := pinned
  readPinned _ := .error .invalid
  pagePinned _ _ _ _ _ _ _ := .error .invalid
  installCursor _ _ := .error .invalid
  expireCursors _ cursors := cursors
  emitPage _ _ _ _ _ _ _ _ _ _ _ _ := .error .invalid
  allocateCursor _ _ _ _ _ _ _ _ := .error .invalid
  reserve _ _ _ := .error .commands
  counter _ _ := .error .invalid

private theorem founderToken : ScalarDenotes .token (.str "founder") :=
  (FvapiProof.Store.Formats.scalar_exact Fvapi.Store.Scalar.token (.str "founder")).mp
    (by decide)

/-- Spec non-vacuity under E-A28's output-shape premise. -/
theorem pureSurfaceRealizable (shape : Sha256Output32) :
    FvapiSpec.StoreCoherence.PureSurfaceRealizable :=
  pureSurfaceRealizableOfRemaining "founder" seed
    (historyAppendExact shape "founder" founderToken seed)
    (FvapiProof.Store.SnapshotExact.snapshot_exact seed)
    (FvapiProof.Store.StartupExact.startup_exact seed)

#print axioms productionSurfaceConforms
#print axioms pureSurfaceRealizable

end FvapiProof.Store.Model
