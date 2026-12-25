import FvapiProof.Store.SnapshotBridge
import FvapiProof.Store.Model.Adapter
import FvapiProof.Json.Corollaries

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreModel FvapiProof.Store.Formats

@[simp] theorem jsonValidExact (value : Fvapi.Json.Value) :
    Fvapi.Store.JsonValid value ↔ FvapiSpec.Json.Valid value := by
  constructor
  · exact FvapiProof.Json.decode_valid (Fvapi.Json.print value) value
  · exact FvapiProof.Json.print_decode value

theorem purposeSchemaExact (purpose : Fvapi.Store.Purpose) :
    Convert.schema (Fvapi.Store.purposeFilterSchema purpose) =
      purposeFilterSchema (toPurpose purpose) := by cases purpose <;> rfl

theorem purposeRouteExact (purpose : Fvapi.Store.Purpose) :
    PurposeRoute (toPurpose purpose) = Fvapi.Store.PurposeRoute purpose := by cases purpose <;> rfl

theorem cursorContextValidExact (context : Fvapi.Store.CursorContext) :
    context.Valid ↔ (toCursorContext context).Valid := by
  cases context with
  | mk store instanceId collection generation root caller purpose route filters resource version =>
    cases purpose <;>
      simp only [Fvapi.Store.CursorContext.Valid, CursorContext.Valid, toCursorContext, toPurpose,
        toRecordRef, toDigest, PurposeRoute, Fvapi.Store.PurposeRoute, jsonValidExact,
        schema_exact, Fvapi.Store.purposeFilterSchema, purposeFilterSchema,
        field_equal, text_equal, number_equal]
    all_goals rfl

theorem releasedExact (bridge : SnapshotBridge) (pin : PinnedCollection) :
    Released pin (releaseCollectionPin bridge pin) := by
  simp [Released, releaseCollectionPin, toPinnedCollection, fromPinnedCollection,
    Fvapi.Store.PinnedCollection.release]

theorem readPinnedExact (bridge : SnapshotBridge) (pin : PinnedCollection)
    (result : Except PinError (List Fvapi.Json.Value)) :
    FvapiSpec.StoreModel.readPinned bridge pin = result ↔ ReadPinned pin result := by
  cases dataAt : pin.data with
  | none =>
    have outcome : FvapiSpec.StoreModel.readPinned bridge pin = .error .closed := by
      simp [FvapiSpec.StoreModel.readPinned, Fvapi.Store.readPinned, fromPinnedCollection, dataAt,
        Except.mapError, toPinError]
    rw [outcome]
    constructor
    · intro same
      cases same
      exact .closed dataAt
    · intro relation
      cases relation with
      | closed => rfl
      | ok present => simp [dataAt] at present
  | some snapshot =>
    have outcome : FvapiSpec.StoreModel.readPinned bridge pin = .ok pin.items := by
      simp [FvapiSpec.StoreModel.readPinned, Fvapi.Store.readPinned, fromPinnedCollection, dataAt,
        Except.mapError]
    rw [outcome]
    constructor
    · intro same
      cases same
      exact .ok (by simp [dataAt])
    · intro relation
      cases relation with
      | closed absent => simp [dataAt] at absent
      | ok => rfl

theorem installCursorExact (table : List Cursor) (cursor : Cursor)
    (result : Except PinError (List Cursor)) :
    ((Fvapi.Store.installCursor (table.map fromCursor) (fromCursor cursor)).mapError toPinError).map
      (List.map toCursor) = result ↔ CursorInstall table cursor result := by
  have handles :
      (table.map fromCursor).map Fvapi.Store.Cursor.handle = table.map Cursor.handle := by
    simp only [List.map_map, Function.comp_def, fromCursor]
  have roundtrip : (table.map fromCursor).map toCursor = table := by
    simp [List.map_map, Function.comp_def]
  by_cases used : cursor.handle ∈ table.map Cursor.handle
  · have nativeUsed : (fromCursor cursor).handle ∈
        (table.map fromCursor).map Fvapi.Store.Cursor.handle := by
      simpa only [handles, fromCursor] using used
    have outcome :
        ((Fvapi.Store.installCursor (table.map fromCursor) (fromCursor cursor)).mapError
          toPinError).map (List.map toCursor) = .error .invalid := by
      simp only [Fvapi.Store.installCursor, ite_eq_left nativeUsed, Except.mapError, Except.map,
        toPinError]
    rw [outcome]
    constructor
    · intro same
      cases same
      exact .duplicate used
    · intro relation
      cases relation with
      | duplicate => rfl
      | fresh unused => exact False.elim (unused used)
  · have nativeUnused : (fromCursor cursor).handle ∉
        (table.map fromCursor).map Fvapi.Store.Cursor.handle := by
      simpa only [handles, fromCursor] using used
    have outcome :
        ((Fvapi.Store.installCursor (table.map fromCursor) (fromCursor cursor)).mapError
          toPinError).map (List.map toCursor) = .ok (table ++ [cursor]) := by
      simp only [Fvapi.Store.installCursor, ite_eq_right nativeUnused, Except.mapError, Except.map,
        List.map_append, List.map_cons, List.map_nil, cursorSpecRoundTrip, roundtrip]
    rw [outcome]
    constructor
    · intro same
      cases same
      exact .fresh used
    · intro relation
      cases relation with
      | duplicate present => exact False.elim (used present)
      | fresh => rfl

theorem expireCursorsExact (now : Nat) (table : List Cursor) :
    ExpiredCursors now table
      ((Fvapi.Store.expireCursors now (table.map fromCursor)).map toCursor) := by
  unfold ExpiredCursors Fvapi.Store.expireCursors
  rw [List.filter_map]
  change ((table.filter fun cursor => now < cursor.expires).map fromCursor).map toCursor = _
  simp [List.map_map, Function.comp_def]

#print axioms installCursorExact
#print axioms expireCursorsExact
#print axioms jsonValidExact
#print axioms cursorContextValidExact
#print axioms releasedExact
#print axioms readPinnedExact

end FvapiProof.Store.Snapshot
