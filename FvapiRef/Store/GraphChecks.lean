import Fvapi.Store.GraphChecks
import FvapiRef.Store.Commands

namespace Fvapi.Store

open Fvapi.Json

def meaning (state : State) (address : AddressMap) (world : World) (logical : LogicalRef)
    (ref : AnyRecordRef) (payload : Value) : Bool :=
  if ¬ (ref = address logical ∧ world.records ref = some payload) then false
  else match logical with
  | .entry identity => decide (ref.kind = .entryRevision) && state.entries.any (fun entry =>
      decide (entry.identity = identity ∧ payload = entry.payload ∧
        field payload "admission" = refValue (address (.admission identity))))
  | .origin caller id => decide (ref.kind = .rowOrigin) && state.origins.any (fun origin =>
      decide (origin.caller = caller ∧ origin.id = id ∧ payload = originValue address origin))
  | .row caller id revision => decide (ref.kind = .rowRevision) && state.revisions.any (fun row =>
      decide (row.caller = caller ∧ row.id = id ∧ row.revision = revision ∧
        payload = rowValue address (field payload "attempts") row) &&
      (match historyItems? state world (field payload "attempts") (.attempts caller id) with
       | none => false
       | some items =>
          let expected := row.attempts.map (attemptValue caller id)
          relatedLists (fun item event => recordCheck world item fun stored =>
            decide (stored = event)) items expected))
  | .audit ordinal => decide (ref.kind = .requestRecord) && state.audits.any (fun audit =>
      decide (audit.ordinal = ordinal) &&
      (match objectRefOf (field payload "content") with
       | some (.record content) => decide (content.kind = .requestContent ∧
          world.records content = some audit.context.content ∧ payload = auditValue content audit)
       | _ => false))
  | .answer caller id => decide (ref.kind = .answer) && state.answers.any (fun answer =>
      decide (answer.caller = caller ∧ answer.id = id ∧ payload = answerValue address answer))
  | .admission identity => decide (ref.kind = .admissionReceipt) &&
      state.admissions.any (fun item => decide (item.1 = identity ∧ item.2 = payload))
  | .delivery operation => decide (ref.kind = .deliveryReceipt) &&
      state.deliveries.any (fun item => decide (item.1 = operation ∧ item.2 = payload))
  | .descriptor original => decide (ref = original ∧ ref ∈ state.descriptors) &&
      textAt payload "caller_id" == state.founder

def deliveryAnswer (state : State) (address : AddressMap) (delivery : Value)
    (answer : Answer) : Bool :=
  (member delivery "answer").all (fun declared =>
    decide (declared = refValue (address (.answer answer.caller answer.id)))) &&
  (match answer.result with
   | .lookup _ none => false
   | .lookup _ (some identity) => decide (field delivery "entry" = entryValue identity) &&
       (entryAt state identity).any (fun entry =>
          decide (field delivery "offered" = .arr [field entry.payload "archive"]))
   | .check identity _ _ _ _ _ verification =>
       decide (field delivery "entry" = entryValue identity) &&
       (entryAt state identity).any (fun entry => match verification with
          | .certificate ref =>
              decide (field delivery "offered" =
                .arr [field entry.payload "archive", blobValue ref])
          | _ => decide (field delivery "offered" = .arr [field entry.payload "archive"])))

def deliveryEventsExact (state : State) (address : AddressMap) : Bool :=
  state.authority.all fun event => state.deliveries.all fun delivery =>
    if (.delivery delivery.1) ∈ event.roots then
      answerRooted event.roots delivery.2 &&
      state.audits.all (fun audit => if (.audit audit.ordinal) ∈ event.roots then
        decide (field delivery.2 "request" = refValue (address (.audit audit.ordinal)))
        else true) &&
      state.answers.all (fun answer => if (.answer answer.caller answer.id) ∈ event.roots then
        deliveryAnswer state address delivery.2 answer else true)
    else true

def deliveryEventsExactFast (state : State) (address : AddressMap) : Bool :=
  state.authority.all fun event => state.deliveries.all fun delivery =>
    if rootsHaveDelivery event.roots delivery.1 then
      answerRooted event.roots delivery.2 &&
      state.audits.all (fun audit => if rootsHaveAudit event.roots audit.ordinal then
        decide (field delivery.2 "request" = refValue (address (.audit audit.ordinal)))
        else true) &&
      state.answers.all (fun answer => if rootsHaveAnswer event.roots answer.caller answer.id then
        deliveryAnswer state address delivery.2 answer else true)
    else true

@[csimp] theorem deliveryEventsExact_eq_fast : @deliveryEventsExact = @deliveryEventsExactFast := by
  funext state address
  simp only [deliveryEventsExact, deliveryEventsExactFast, ← rootsHaveDelivery_iff,
    ← rootsHaveAudit_iff, ← rootsHaveAnswer_iff]

end Fvapi.Store
