import Fvapi.Store.Objects
import Fvapi.Store.Snapshot
import Fvapi.Store.History

/-! Complete logical-to-payload constructors; wire encodings remain independent. -/
namespace Fvapi.Store

open Fvapi.Json

def entryValue (r : EntryId) : Value := jsonObject [("id", .str r.id), ("revision", .int
  r.revision)]

def keysValue (k : Keys) : Value := jsonObject (
  optionalValue "spec_id" Value.str k.spec ++ optionalValue "artifact_sha256" Value.str
    k.artifact ++
  optionalValue "statement_digest" Value.str k.statement)

def rowStateName : RowState → String
  | .queued => "queued" | .beingProved => "being_proved" | .added => "added" | .declined =>
    "declined"

def attemptStateName : AttemptState → String
  | .active => "active" | .released => "released" | .expired => "expired" | .closed => "closed"

def attemptValue (caller row : String) (a : Attempt) : Value := jsonObject (
  [("caller_id", .str caller), ("row", .str row), ("number", .int a.number),
   ("version", .int a.version), ("event", .int a.event), ("state", .str (attemptStateName a.state)),
   ("claimed_ms", .int a.claimed), ("expires_ms", .int a.expires)] ++
  optionalValue "ended_ms" (fun n => .int n) a.ended)

def indexName : IndexKind → String
  | .entries => "entries" | .entryHeads => "entry-heads" | .spec => "spec"
  | .digest => "digest" | .subject => "subject" | .rows => "rows"
  | .openMiss => "open-miss" | .idempotency => "idempotency"

def streamValue : Stream → Value
  | .authority => jsonObject [("name", .str "authority")]
  | .requests => jsonObject [("name", .str "requests")]
  | .answers => jsonObject [("name", .str "answers")]
  | .changes => jsonObject [("name", .str "changes")]
  | .attempts caller row => jsonObject [("name", .str "attempts"),
      ("caller_id", .str caller), ("row", .str row)]
  | .evidence entry => jsonObject [("name", .str "evidence"), ("entry", entryValue entry)]
  | .checkpoint index => jsonObject [("name", .str "checkpoint"), ("index", .str (indexName index))]

def edgeValue (range : Range) (blocks : Nat) (ref : AnyRecordRef) : Value :=
  jsonObject [("first", .int range.first), ("last", .int range.last),
    ("count", .int range.count), ("blocks", .int blocks), ("object", refValue ref)]

def Directory.childrenValue : Directory → List Value
  | .leaf _ _ _ blocks => blocks.map fun b => edgeValue b.range 1 b.ref
  | .branch _ _ _ _ _ children => children.map fun child =>
      edgeValue child.range child.blocks child.ref.erase

abbrev AddressMap := LogicalRef → AnyRecordRef

def originValue (address : AddressMap) (o : Origin) : Value := jsonObject (
  [("caller_id", .str o.caller), ("id", .str o.id),
   ("origin", .str (if o.kind = .request then "request" else "miss")),
   ("keys", keysValue o.keys), ("created_ms", .int o.created),
   ("request", refValue (address (.audit o.request)))] ++
  optionalValue "statement" (fun i : Intent => .str i.statement) o.intent ++
  optionalValue "note" Value.str (o.intent.bind Intent.note) ++
  optionalValue "idempotency_key" Value.str o.idempotency)

def rowValue (address : AddressMap) (attemptHead : Value) (r : Row) : Value := jsonObject (
  [("caller_id", .str r.caller), ("id", .str r.id), ("revision", .int r.revision),
   ("origin", refValue (address (.origin r.caller r.id))),
   ("state", .str (rowStateName r.state)), ("count", .int r.count),
   ("attempts", attemptHead), ("attempt_count", .int (attemptCount r.attempts)),
   ("attempt_events", .int r.attempts.length), ("seq", .int r.seq), ("updated_ms", .int
     r.updated)] ++
  optionalValue "resolved" (fun x => jsonObject [("statement", .str x.statement),
    ("request", refValue (address (.audit x.request)))]) r.resolved ++
  optionalValue "entry" entryValue r.entry ++ optionalValue "reason" Value.str r.reason)

/-- Store walks SW-A7: `rowValue` with its `attempt_count` passed in (the shipped build's count =
the prestate facts' maximum over the appended attempts; `rowValue` = this at `attemptCount`, by
unfolding). -/
def rowValueWith (address : AddressMap) (attemptHead : Value) (r : Row) (count : Nat) : Value :=
  jsonObject (
  [("caller_id", .str r.caller), ("id", .str r.id), ("revision", .int r.revision),
   ("origin", refValue (address (.origin r.caller r.id))),
   ("state", .str (rowStateName r.state)), ("count", .int r.count),
   ("attempts", attemptHead), ("attempt_count", .int count),
   ("attempt_events", .int r.attempts.length), ("seq", .int r.seq), ("updated_ms", .int
     r.updated)] ++
  optionalValue "resolved" (fun x => jsonObject [("statement", .str x.statement),
    ("request", refValue (address (.audit x.request)))]) r.resolved ++
  optionalValue "entry" entryValue r.entry ++ optionalValue "reason" Value.str r.reason)

def auditValue (contentRef : AnyRecordRef) (a : Audit) : Value := jsonObject [
  ("caller_id", .str a.context.actor.caller), ("principal", .str a.context.actor.principal),
  ("credential_id", .str a.context.actor.credential), ("scope", blobValue a.context.actor.scope),
  ("policy", blobValue a.context.actor.policy), ("route", .str a.route),
  ("received_ms", .int a.context.received), ("status", .int a.status),
  ("outcome", .str a.outcome), ("retention", .str "retained"), ("content", refValue contentRef)]

def basisValue (b : Basis) : Value := jsonObject [
  ("store_id", .str b.store), ("generation", .int b.generation),
  ("operation", .int b.operation), ("decision_operation", .int b.decisionOperation),
  ("catalog_revision", .int b.catalog)]

def verificationValue : CheckVerification → Value
  | .certificate ref => jsonObject [("status", .str "kernel_certificate"),
      ("certificate", blobValue ref)]
  | .compiled => jsonObject [("status", .str "compiled_evaluation")]
  | .failed => jsonObject [("status", .str "failed")]

def answerResultValue : AnswerResult → Value
  | .lookup keys entry => jsonObject (
      [("operation", .str "lookup"), ("keys", keysValue keys),
       ("outcome", .str (if entry.isSome then "hit" else "miss"))] ++
      optionalValue "entry" entryValue entry)
  | .check entry spec input output accept full verification => jsonObject [
      ("operation", .str "check"), ("entry", entryValue entry), ("spec_id", .str spec),
      ("input", blobValue input), ("output", jsonObject [("format", .str "fvapi.check-output.v1"),
        ("version", .int 1), ("blob", blobValue output)]),
      ("verdict", .str (if accept then "accept" else "reject")),
      ("coverage", .str (if full then "full" else "partial")),
      ("verification", verificationValue verification)]

def answerValue (address : AddressMap) (a : Answer) : Value := jsonObject [
  ("caller_id", .str a.caller), ("id", .str a.id), ("at_ms", .int a.atMs),
  ("request", refValue (address (.audit a.request))), ("basis", basisValue a.basis),
  ("result", answerResultValue a.result)]

def rootMember : LogicalRef → String
  | .entry _ => "entry" | .origin _ _ => "origin" | .row _ _ _ => "row"
  | .audit _ => "request" | .answer _ _ => "answer"
  | .admission _ | .delivery _ => "receipt" | .descriptor _ => "descriptor"

def eventValue (address : AddressMap) (e : Event) : Value := jsonObject (
  [("operation", .int e.operation), ("generation", .int e.generation),
   ("command", .str e.command), ("caller_id", .str e.caller)] ++
  e.roots.map (fun ref => (rootMember ref, refValue (address ref))))

def indexKinds : List IndexKind := [.entries, .entryHeads, .spec, .digest, .subject,
  .rows, .openMiss, .idempotency]

def indexItemValue (address : AddressMap) : IndexItem → Value
  | .entry e | .entryHead e => jsonObject [("entry", entryValue e),
      ("record", refValue (address (.entry e)))]
  | .spec key e => jsonObject [("spec_id", .str key), ("entry", entryValue e)]
  | .digest key e => jsonObject [("statement_digest", .str key), ("entry", entryValue e)]
  | .subject key e => jsonObject [("artifact_sha256", .str key), ("entry", entryValue e)]
  | .row caller id rev => jsonObject [("caller_id", .str caller), ("id", .str id),
      ("record", refValue (address (.row caller id rev)))]
  | .openMiss caller keys id rev => jsonObject [("caller_id", .str caller),
      ("keys", keysValue keys), ("id", .str id),
      ("record", refValue (address (.row caller id rev)))]
  | .idempotency caller key row => jsonObject [("caller_id", .str caller), ("key", .str key),
      ("origin", refValue (address (.origin caller row))), ("row", .str row)]

end Fvapi.Store
