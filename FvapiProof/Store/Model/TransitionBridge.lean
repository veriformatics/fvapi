import FvapiProof.Store.Model.GuardBridge

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

@[simp] theorem latestRowFrom (state : State) (caller id : String) :
    Fvapi.Store.latestRow (fromState state) caller id =
      (latestRow state caller id).map fromRow := by
  have mapped := congrArg (Option.map fromRow) (latestRowExact (fromState state) caller id)
  simpa [Option.map_map, Function.comp_def] using mapped

@[simp] theorem requestReplayFrom (state : State) (context : Context) (key : Option String) :
    Fvapi.Store.requestReplay (fromState state) (fromContext context) key =
      (requestReplay state context key).map fromOrigin := by
  have mapped := congrArg (Option.map fromOrigin)
    (requestReplayExact (fromState state) (fromContext context) key)
  simpa [Option.map_map, Function.comp_def] using mapped

@[simp] theorem coalescingRowFrom (state : State) (caller : String) (keys : Keys) :
    Fvapi.Store.coalescingRow (fromState state) caller (fromKeys keys) =
      (coalescingRow state caller keys).map fromRow := by
  have mapped := congrArg (Option.map fromRow)
    (coalescingRowExact (fromState state) caller (fromKeys keys))
  simpa [Option.map_map, Function.comp_def] using mapped

@[simp] theorem fromIntentKeys (intent : Intent) :
    fromKeys (intentKeys intent) = Fvapi.Store.intentKeys (fromIntent intent) := rfl

@[simp] theorem fromNewOrigin (state : State) (context : Context) (id : String)
    (kind : OriginKind) (keys : Keys) (intent : Option Intent) (key : Option String) :
    fromOrigin (newOrigin state context id kind keys intent key) =
      Fvapi.Store.newOrigin (fromState state) (fromContext context) id (fromOriginKind kind)
        (fromKeys keys) (intent.map fromIntent) key := rfl

@[simp] theorem fromFirstRow (state : State) (origin : Origin) (now : Nat) :
    fromRow (firstRow state origin now) =
      Fvapi.Store.firstRow (fromState state) (fromOrigin origin) now := rfl

@[simp] theorem fromIncrementMiss (state : State) (row : Row) (now : Nat) :
    fromRow (incrementMiss state row now) =
      Fvapi.Store.incrementMiss (fromState state) (fromRow row) now := rfl

@[simp] theorem fromAuditFor (state : State) (context : Context) (route : String) (status : Nat)
    (outcome : String) : fromAudit (auditFor state context route status outcome) =
      Fvapi.Store.auditFor (fromState state) (fromContext context) route status outcome := rfl

@[simp] theorem fromUpdateRow (state : State) (row : Row) (request : Update) (now : Nat) :
    fromRow (updateRow state row request now) =
      Fvapi.Store.updateRow (fromState state) (fromRow row) (fromUpdate request) now := by
  simp [updateRow, Fvapi.Store.updateRow, fromState, fromCounters, fromRow, fromUpdate]
  cases request.attempt <;> rfl

@[simp] theorem fromExtend (state : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    fromState (extend state tag caller audits origins rows entries answers admissions deliveries
      descriptors) = Fvapi.Store.extend (fromState state) tag caller (audits.map fromAudit)
        (origins.map fromOrigin) (rows.map fromRow) (entries.map fromEntry) (answers.map fromAnswer)
        (admissions.map fun item => (fromEntryId item.1, item.2)) deliveries
        (descriptors.map fromAnyRecordRef) := by
  simp [extend, Fvapi.Store.extend, fromState, fromCounters, fromEvent, fromLogicalRef,
    fromAudit, fromOrigin, fromRow, fromEntry, fromAnswer, List.map_map, Function.comp_def]

@[simp] theorem fromRecordMember (record : AnyRecordRef) (records : List AnyRecordRef) :
    fromAnyRecordRef record ∈ records.map fromAnyRecordRef ↔ record ∈ records := by
  constructor
  · intro member
    rcases List.mem_map.mp member with ⟨source, found, equal⟩
    have same : source = record := by
      simpa only [anyRecordRefSpecRoundTrip] using congrArg toAnyRecordRef equal
    exact same ▸ found
  · intro member
    exact List.mem_map.mpr ⟨record, member, rfl⟩

end FvapiProof.Store.Model
