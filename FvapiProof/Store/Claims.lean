import FvapiSelf.Store
import FvapiProof.Store.Formats
import FvapiProof.Store.SnapshotPure
import FvapiProof.Store.SurfaceIndex
import FvapiProof.Store.TraversalCache

/-! One theorem per store claim (`verify/claims.json`, domain Store); the work = the modules
named. -/
namespace FvapiProof.Store.Claims

theorem envelope_exact : FvapiSelf.Store.EnvelopeExact := FvapiProof.Store.Formats.envelope_exact

theorem current_exact : FvapiSelf.Store.CurrentExact := FvapiProof.Store.Formats.current_exact

theorem traversal_exact : FvapiSelf.Store.TraversalExact :=
  FvapiProof.Store.Traversal.visit_list_exact

theorem index_exact : FvapiSelf.Store.IndexExact := FvapiProof.Store.Model.indexFieldExact

theorem counter_exact : FvapiSelf.Store.CounterExact := FvapiProof.Store.Model.counterExact

theorem identifier_exact : FvapiSelf.Store.IdentifierExact :=
  FvapiProof.Store.Model.allocationExact

theorem reservation_exact : FvapiSelf.Store.ReservationExact :=
  FvapiProof.Store.Model.reservationExact

theorem page_exact : FvapiSelf.Store.PageExact := FvapiProof.Store.Model.pageExact

theorem cursor_exact : FvapiSelf.Store.CursorExact := FvapiProof.Store.Model.cursorExact

theorem cursor_table_exact : FvapiSelf.Store.CursorTableExact :=
  ⟨FvapiProof.Store.Snapshot.installCursorExact, FvapiProof.Store.Snapshot.expireCursorsExact⟩

end FvapiProof.Store.Claims
