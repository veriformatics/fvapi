import FvapiProof.Store.SnapshotReadBridge

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.StoreModel

theorem snapshotPageUniqueOfRead {hash : Hash} {limits : Limits} {policy : CollectionPolicy}
    {snapshot : SnapshotData} {query : Query} {position limit budget : Nat}
    {size : List Fvapi.Json.Value → Bool → Nat} {first second : Except PinError Page}
    (readUnique : ∀ a b, SnapshotRead hash limits policy snapshot query a →
      SnapshotRead hash limits policy snapshot query b → a = b)
    (left : SnapshotPage hash limits policy snapshot query position limit budget size first)
    (right : SnapshotPage hash limits policy snapshot query position limit budget size second) :
    first = second := by
  cases left <;> cases right <;> grind [pageUnique, PageExact]

theorem pageSnapshotExactOfRead (bridge : SnapshotBridge) (hash : Hash) (limits : Limits)
    (select : CollectionSelector) (policy : CollectionPolicy) (snapshot : SnapshotData)
    (query : Query) (position limit budget : Nat) (size : List Fvapi.Json.Value → Bool → Nat)
    (result : Except PinError Page)
    (readExact : ∀ result, FvapiSpec.StoreModel.readSnapshot bridge hash limits select snapshot
      query =
      result ↔ SnapshotRead hash limits policy snapshot query result) :
    FvapiSpec.StoreModel.pageSnapshot bridge hash limits select snapshot query position limit budget
      size = result ↔ SnapshotPage hash limits policy snapshot query position limit budget size
        result := by
  have actual : SnapshotPage hash limits policy snapshot query position limit budget size
      (FvapiSpec.StoreModel.pageSnapshot bridge hash limits select snapshot query position limit
        budget size) := by
    cases selected : Fvapi.Store.readSnapshot (fun bytes => fromDigest (hash (toBytes bytes)))
        (fromLimits limits) (fromCollectionSelector select) (fromSnapshotData bridge snapshot)
        (fromQuery query) with
    | error error =>
      have read := (readExact (.error (toPinError error))).mp
        (by simp [FvapiSpec.StoreModel.readSnapshot, selected, Except.mapError])
      simpa [FvapiSpec.StoreModel.pageSnapshot, Fvapi.Store.pageSnapshot, selected, Except.map,
        Except.mapError, bind, pure, Except.bind, Except.pure, throwThe, MonadExceptOf.throw, throw]
        using SnapshotPage.error (position := position) (limit := limit) (budget := budget)
          (encodedSize := size) read
    | ok items =>
      have read := (readExact (.ok items)).mp
        (by simp [FvapiSpec.StoreModel.readSnapshot, selected, Except.mapError])
      by_cases controls : items.length < position ∨ limit = 0 ∨ 1000 < limit ∨ budget = 0
      · simpa [FvapiSpec.StoreModel.pageSnapshot, Fvapi.Store.pageSnapshot, selected, controls,
          Except.map, Except.mapError, bind, pure, Except.bind, Except.pure, throwThe,
          MonadExceptOf.throw, throw, toPinError] using SnapshotPage.invalid read controls
      · have exactPage := FvapiProof.Store.Model.pageExact items position limit budget size
          (by omega) (by omega) (by omega) (by omega)
        simpa [FvapiSpec.StoreModel.pageSnapshot, Fvapi.Store.pageSnapshot, selected, controls,
          Except.map, Except.mapError, bind, pure, Except.bind, Except.pure, throwThe,
          MonadExceptOf.throw, throw, FvapiSpec.StoreModel.page] using SnapshotPage.ok read
            exactPage
  have readUnique : ∀ a b, SnapshotRead hash limits policy snapshot query a →
      SnapshotRead hash limits policy snapshot query b → a = b := by
    intro a b left right
    exact ((readExact a).mpr left).symm.trans ((readExact b).mpr right)
  constructor
  · intro same
    exact same ▸ actual
  · exact snapshotPageUniqueOfRead readUnique actual

end FvapiProof.Store.Snapshot
