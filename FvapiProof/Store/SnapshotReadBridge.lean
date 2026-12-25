import FvapiProof.Store.SnapshotPage

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreModel FvapiProof.Store.Formats

@[simp] theorem keysNonemptyExact (value : Fvapi.Json.Value) :
    Fvapi.Store.KeysNonempty value ↔ KeysNonempty value := Iff.rfl

@[simp] theorem presentExact (value : Fvapi.Json.Value) (name : String) :
    Fvapi.Store.present value name = present value name := rfl

theorem queryValidExact (query : Fvapi.Store.Query) : query.Valid ↔ (toQuery query).Valid := by
  cases query with
  | mk collection caller filters =>
    cases collection <;>
      simp [Fvapi.Store.Query.Valid, Query.Valid, toQuery, toCollection,
        Fvapi.Store.collectionFilterValid, Fvapi.Store.collectionFilterSchema,
        Fvapi.Store.purposeOfCollection, Fvapi.Store.Collection.name,
        Fvapi.Store.purposeFilterSchema, collectionFilterSchema, purposeFilterSchema,
        jsonValidExact, schema_exact, scalar_exact, and_comm, and_left_comm, and_assoc]
    all_goals first | rfl | (intros; rfl)

theorem collectionPurposeFrom (collection : Collection) (purpose : Purpose) :
    Fvapi.Store.purposeOfCollection (fromCollection collection).name = some (fromPurpose purpose) ↔
      collectionPurpose collection = some purpose := by
  cases collection <;> cases purpose <;>
    simp [Fvapi.Store.purposeOfCollection, Fvapi.Store.Collection.name, fromCollection,
      fromPurpose, collectionPurpose]

theorem generationRefFromEq (left right : RecordRef .generation) :
    fromRecordRef left = fromRecordRef right ↔ left = right := by
  rcases left with ⟨⟨leftDigest⟩, leftBytes⟩
  rcases right with ⟨⟨rightDigest⟩, rightBytes⟩
  simp [fromRecordRef, fromDigest]

theorem contextBindsExact (bridge : SnapshotBridge) (context : CursorContext) (query : Query)
    (snapshot : SnapshotData) :
    Fvapi.Store.ContextBinds (fromCursorContext context) (fromQuery query)
      (fromSnapshotData bridge snapshot) ↔ ContextBinds context query snapshot := by
  have contextValid : (fromCursorContext context).Valid ↔ context.Valid := by
    simpa only [cursorContextSpecRoundTrip] using cursorContextValidExact (fromCursorContext
      context)
  simp only [Fvapi.Store.ContextBinds, ContextBinds, contextValid]
  simp only [fromCursorContext, fromQuery, fromSnapshotData, fromState, collectionPurposeFrom]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (generationRefFromEq context.root snapshot.root) Iff.rfl)))

end FvapiProof.Store.Snapshot
