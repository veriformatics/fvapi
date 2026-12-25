import FvapiProof.Store.SnapshotPageBase

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.StoreModel

theorem pagePinnedSound (bridge : SnapshotBridge) (pin : PinnedCollection) (table : List Cursor)
    (now : Nat) (handle : Option String) (limit budget : Nat)
    (size : List Fvapi.Json.Value → Bool → Nat) (valid : CursorTableValid table) :
    PinnedPage pin table now handle limit budget size
      (FvapiSpec.StoreModel.pagePinned bridge pin table now handle limit budget size) := by
  cases dataAt : pin.data with
  | none =>
    simpa [FvapiSpec.StoreModel.pagePinned, Fvapi.Store.pagePinned, fromPinnedCollection,
      dataAt, Except.map, Except.mapError, bind, pure, Except.bind, Except.pure, throwThe,
        MonadExceptOf.throw, throw, toPinError] using
      PinnedPage.closed (pin := pin) (table := table) (now := now) (handle := handle)
        (limit := limit) (budget := budget) (encodedSize := size) dataAt
  | some snapshot =>
    have present : pin.data.isSome = true := by simp [dataAt]
    by_cases controls : limit = 0 ∨ 1000 < limit ∨ budget = 0
    · simpa [FvapiSpec.StoreModel.pagePinned, Fvapi.Store.pagePinned, fromPinnedCollection,
        dataAt, controls, Except.map, Except.mapError, bind, pure, Except.bind, Except.pure,
          throwThe, MonadExceptOf.throw, throw, toPinError] using
        PinnedPage.badControls (pin := pin) (table := table) (now := now) (handle := handle)
          (encodedSize := size) present controls
    · have positive : 0 < limit := by omega
      have limitBound : limit ≤ 1000 := by omega
      have budgetPositive : 0 < budget := by omega
      cases handleAt : handle with
      | none =>
        have page := FvapiProof.Store.Model.pageExact pin.items 0 limit budget size
          (by omega) positive limitBound budgetPositive
        simpa [FvapiSpec.StoreModel.pagePinned, Fvapi.Store.pagePinned, fromPinnedCollection,
          dataAt, controls, handleAt, FvapiSpec.StoreModel.page, Except.map, Except.mapError,
            bind, pure, Except.bind, Except.pure, throwThe, MonadExceptOf.throw, throw] using
          PinnedPage.first present handleAt page
      | some token =>
        have roundtrip : (table.map fromCursor).map toCursor = table := by
          simp [List.map_map, Function.comp_def]
        have mappedValid : CursorTableValid ((table.map fromCursor).map toCursor) := by
          simpa only [roundtrip] using valid
        have decision := (FvapiProof.Store.Model.cursorExact (table.map fromCursor) now token
          (fromCursorContext pin.context) (FvapiSpec.StoreModel.cursor (table.map fromCursor)
            now token (fromCursorContext pin.context)) mappedValid).mp rfl
        cases selected : Fvapi.Store.cursor (table.map fromCursor) now token
            (fromCursorContext pin.context) with
        | invalid =>
          simp only [FvapiSpec.StoreModel.cursor, selected, toCursorResult, roundtrip,
            cursorContextSpecRoundTrip] at decision
          simpa [FvapiSpec.StoreModel.pagePinned, Fvapi.Store.pagePinned, fromPinnedCollection,
            dataAt, controls, handleAt, selected, Except.map, Except.mapError, bind, pure,
              Except.bind, Except.pure, throwThe, MonadExceptOf.throw, throw, toPinError] using
            PinnedPage.invalid (limit := limit) (budget := budget) (encodedSize := size)
              present handleAt decision
        | valid position =>
          simp only [FvapiSpec.StoreModel.cursor, selected, toCursorResult, roundtrip,
            cursorContextSpecRoundTrip] at decision
          by_cases outside : pin.items.length < position
          · simpa [FvapiSpec.StoreModel.pagePinned, Fvapi.Store.pagePinned, fromPinnedCollection,
              dataAt, controls, handleAt, selected, outside, Except.map, Except.mapError, bind,
                pure, Except.bind, Except.pure, throwThe, MonadExceptOf.throw, throw,
              toPinError] using PinnedPage.badPosition (limit := limit) (budget := budget)
                (encodedSize := size) present handleAt decision outside
          · have page := FvapiProof.Store.Model.pageExact pin.items position limit budget size
              (by omega) positive limitBound budgetPositive
            simpa [FvapiSpec.StoreModel.pagePinned, Fvapi.Store.pagePinned, fromPinnedCollection,
              dataAt, controls, handleAt, selected, outside, FvapiSpec.StoreModel.page,
              Except.map, Except.mapError, bind, pure, Except.bind, Except.pure, throwThe,
                MonadExceptOf.throw, throw] using PinnedPage.continued present handleAt decision
                page

theorem pagePinnedExact (bridge : SnapshotBridge) (pin : PinnedCollection) (table : List Cursor)
    (now : Nat) (handle : Option String) (limit budget : Nat)
    (size : List Fvapi.Json.Value → Bool → Nat) (result : Except PinError Page)
    (valid : CursorTableValid table) :
    FvapiSpec.StoreModel.pagePinned bridge pin table now handle limit budget size = result ↔
      PinnedPage pin table now handle limit budget size result := by
  have actual := pagePinnedSound bridge pin table now handle limit budget size valid
  constructor
  · intro same
    exact same ▸ actual
  · exact pinnedPageUnique valid actual

theorem pagePinnedFieldExact (bridge : SnapshotBridge) (base : PureSurface) :
    ∀ hash limits policy pin table now handle limit budget size result,
      (pin.data = none ∨ pin.Valid hash limits policy) → CursorTableValid table → 0 < limit →
        limit ≤ 1000 → 0 < budget →
      ((bindSnapshotFields bridge base).pagePinned pin table now handle limit budget size = result ↔
        PinnedPage pin table now handle limit budget size result) := by
  intro hash limits policy pin table now handle limit budget size result domain valid _ _ _
  exact pagePinnedExact bridge pin table now handle limit budget size result valid

end FvapiProof.Store.Snapshot
