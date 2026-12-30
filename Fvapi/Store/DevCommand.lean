import Fvapi.Store.Apply
import Fvapi.Store.Texts

namespace Fvapi.Store.DevCommand

open Fvapi.Json

inductive DecodeError where
  | usage
  | decision (error : DecisionError)
  deriving Repr, DecidableEq

private def scalarShape (kind : Scalar) (value : Value) : Bool :=
  match kind with
  | .number | .positive | .integer _ _ => value.asInt?.isSome
  | .boolean => value.asBool?.isSome
  | .literal wanted => value.asStr?.any (fun actual => actual == wanted)
  | _ => value.asStr?.isSome

mutual
/-- Transport constructors/tags/members decide usage; scalar domains remain command-local. -/
def transportShape (schema : Schema) (value : Value) : Bool :=
  match schema, value with
  | .scalar kind, value => scalarShape kind value
  | .array low high item, .arr values => low ≤ values.length && values.length ≤ high &&
      values.all (transportShape item)
  | .record fields, .obj members =>
      members.all (fun member => fields.any (fun field => member.1 == field.1)) &&
        transportFields fields value
  | .union branches, value => transportBranches branches value
  | .object, .obj _ => true
  | _, _ => false

def transportFields : List Field → Value → Bool
  | [], _ => true
  | (name, required, schema) :: rest, value =>
    (match member value name with
     | none => !required
     | some value => transportShape schema value) && transportFields rest value

def transportBranches : List Schema → Value → Bool
  | [], _ => false
  | schema :: rest, value => transportShape schema value || transportBranches rest value
end

private def actorSchema : Schema := .record [required "caller_id" (atom .token),
  required "principal" (atom .token), required "credential_id" (atom .token),
  required "scope" blobSchema, required "policy" blobSchema]

private def contextSchema : Schema := .record [required "actor" actorSchema,
  required "received_ms" (atom .number), required "content" (refSchema .requestContent)]

private def command (tag : String) (fields : List Field) : Schema :=
  .record (required "type" (literal tag) :: fields)

private def contextField : Field := required "context" contextSchema

/-- An answer's basis as a caller sends it: the writer alone knows its position (E-A80). -/
private def sourceSchema : Schema := .record [required "store_id" (atom .id128),
  required "generation" (atom .number), required "operation" (atom .number),
  optional "decision_operation" (atom .number), required "catalog_revision" (atom .number)]

private def lookupFields : List Field := [contextField, required "keys" keysSchema,
  required "basis" sourceSchema, required "expected_catalog_revision" (atom .number)]

def schema : String → Option Schema
  | "request" => some (command "request" [contextField, required "statement" (atom .source),
      optional "artifact_sha256" (atom .sha256), optional "note" (atom (.text 0 65536)),
      optional "idempotency_key" (atom .token)])
  | "lookup-hit" => some (command "lookup-hit" (lookupFields ++ [required "entry" entrySchema,
      required "issuance" (refSchema .deliveryReceipt)]))
  | "lookup-miss" => some (command "lookup-miss" lookupFields)
  | "check-answer" => some (command "check-answer" [contextField,
      required "entry" entrySchema, required "spec_id" (atom .ident), required "input" blobSchema,
      required "output" typedBlobSchema, required "verdict" (enumeration ["accept", "reject"]),
      required "coverage" (enumeration ["full", "partial"]),
      required "verification" verificationSchema, required "basis" sourceSchema,
      required "expected_catalog_revision" (atom .number),
      required "issuance" (refSchema .deliveryReceipt)])
  | "row-update" => some (command "row-update" [contextField, required "row" (atom .id128),
      required "expected_revision" (atom .positive), required "action"
        (enumeration ["claim", "release", "decline", "resolve"]), required "state" stateSchema,
      optional "resolved" (.record [required "statement" (atom .source),
        required "request" (refSchema .requestRecord)]), optional "entry" entrySchema,
      optional "reason" (atom (.text 1 4096)), optional "attempt" (refSchema .rowAttempt)])
  | "admit" => some (command "admit" [contextField, required "entry" (refSchema .entryRevision),
      required "receipt" (refSchema .admissionReceipt), required "expected_revision" (atom .number),
      optional "row" (.record [required "id" (atom .id128),
        required "expected_revision" (atom .positive)]),
      optional "attempt" (refSchema .rowAttempt)])
  | "issue-reference" => some (command "issue-reference" [required "caller_id" (atom .token),
      required "receipt" (refSchema .deliveryReceipt)])
  | "semantic-failure" => some (command "semantic-failure" [contextField,
      required "route" (enumeration routeNames), required "status" (atom .number),
      required "outcome" (enumeration outcomeNames), optional "basis" basisSchema])
  | "provision" => some (command "provision" [required "caller_id" (atom .token),
      required "record" (refsSchema [.challenge, .verificationProfile])])
  | "noop" => some (command "noop" [required "caller_id" (atom .token)])
  | _ => none

private def invalid {α : Type} : Except DecodeError α := .error (.decision (.semantic .invalid))
private def binding {α : Type} : Except DecodeError α :=
  .error (.decision (.semantic .callerReference))

def blob (value : Value) : BlobRef := ⟨⟨textAt value "sha256"⟩, numberAt value "bytes"⟩
private def record (kind : Kind) (value : Value) : AnyRecordRef :=
  ⟨kind, ⟨textAt value "sha256"⟩, numberAt value "bytes"⟩
def entry (value : Value) : EntryId := ⟨textAt value "id", numberAt value "revision"⟩

def optionalString (value : Value) (name : String) : Option String :=
  (member value name).bind Value.asStr?
def optionalNumber (value : Value) (name : String) : Option Nat :=
  ((member value name).bind Value.asInt?).map Int.toNat

def keys (value : Value) : Keys := ⟨optionalString value "spec_id",
  optionalString value "artifact_sha256", optionalString value "statement_digest"⟩

def basis (value : Value) : Basis := ⟨textAt value "store_id",
  numberAt value "generation", numberAt value "operation", numberAt value "decision_operation",
  numberAt value "catalog_revision"⟩

/-- E-A80: a command's basis at its serial prestate `state`, what it leaves out = what E-A7 + C08
demand there. -/
private def placed (state : State) (command : Value) : Basis :=
  let operation := state.counters.operation
  match member command "basis" with
  | none => ⟨state.store, prefixGeneration state operation, operation, operation,
      state.counters.catalog⟩
  | some supplied =>
    let source := basis supplied
    if present supplied "decision_operation" then source
    else { source with decisionOperation := operation }

def actor (value : Value) : Actor := ⟨textAt value "caller_id", textAt value "principal",
  textAt value "credential_id", blob (field value "scope"), blob (field value "policy")⟩

/-- Its texts = the copies that `data`, the program or `own` holds (cost close C5): what a command
loads stays in the state. -/
private def load (data : CandidateData) (kind : Kind) (value : Value) (hash : Hash)
    (own : Option String := none) : Except DecodeError Value :=
  let reference := ObjectRef.record (record kind value)
  match readObject hash reference (data.observe (objectKey reference)) with
  | .error error => .error (.decision (.object error))
  | .ok (.record _ payload) => .ok (mapTexts (data.texts own).share payload)
  | .ok (.blob _) => .error (.decision (.object (.corrupt .graph)))

private def context (state : State) (data : CandidateData) (value : Value) (hash : Hash) :
    Except DecodeError Context := do
  let actor := state.heldActor (data.texts.shareActor (actor (field value "actor")))
  let payload ← load data .requestContent (field value "content") hash actor.caller
  return ⟨actor, numberAt value "received_ms", payload⟩

def rowState : String → Option RowState
  | "queued" => some .queued | "being_proved" => some .beingProved
  | "added" => some .added | "declined" => some .declined | _ => none

def attemptState : String → Option AttemptState
  | "active" => some .active | "released" => some .released
  | "expired" => some .expired | "closed" => some .closed | _ => none

/-- A stored row-attempt payload's typed attempt (decode + startup witness share it). -/
def attemptOf (payload : Value) : Option Attempt := do
  let state ← attemptState (textAt payload "state")
  return ⟨numberAt payload "number", numberAt payload "version", numberAt payload "event", state,
    numberAt payload "claimed_ms", numberAt payload "expires_ms",
    optionalNumber payload "ended_ms"⟩

private def attempt (data : CandidateData) (caller : String) (row : Option String)
    (reference : Value) (hash : Hash) : Except DecodeError Attempt := do
  let payload ← load data .rowAttempt reference hash
  if textAt payload "caller_id" ≠ caller ∨ row.any (fun id => textAt payload "row" != id) then
    binding
  else do
    let some value := attemptOf payload | invalid
    return value

private def optionalAttempt (data : CandidateData) (caller : String) (row : Option String)
    (value : Value) (hash : Hash) : Except DecodeError (Option Attempt) :=
  match member value "attempt" with
  | none => .ok none
  | some reference => (attempt data caller row reference hash).map some

def verificationOf (value : Value) : Option CheckVerification :=
  match textAt value "status" with
  | "kernel_certificate" => some (.certificate (blob (field value "certificate")))
  | "compiled_evaluation" => some .compiled
  | "failed" => some .failed
  | _ => none

private def verification (value : Value) : Except DecodeError CheckVerification :=
  match verificationOf value with
  | some verified => .ok verified
  | none => .error .usage

private def expectedAudit (state : State) (ctx : Context) (content : Value)
    (route : String) (hash : Hash) : AnyRecordRef :=
  let payload := auditValue (record .requestContent content)
    (auditFor state ctx route 200 "row_updated")
  let bytes := encodeRecord .requestRecord payload
  ⟨.requestRecord, hash bytes, bytes.size⟩

private def resolved (state : State) (data : CandidateData) (ctx : Context) (value : Value)
    (hash : Hash) (latest : String → String → Option Row) : Except DecodeError (Option Resolved) :=
  match member value "resolved" with
  | none => .ok ((latest ctx.actor.caller (textAt value "row")).bind Row.resolved)
  | some supplied =>
    match (latest ctx.actor.caller (textAt value "row")).bind Row.resolved with
    | some retained =>
      if textAt supplied "statement" = retained.statement ∧
          record .requestRecord (field supplied "request") = data.address (.audit retained.request)
        then .ok (some retained) else invalid
    | none =>
      if record .requestRecord (field supplied "request") =
          expectedAudit state ctx (field (field value "context") "content")
            (textAt value "action") hash then
        .ok (some ⟨textAt supplied "statement", state.counters.request + 1⟩)
      else invalid

/-- E-A54 (1): the request-record audit a row-update names as its own `resolved.request`
(V04a) + its exact record bytes = `expectedAudit`'s encoding at ordinal 0 with a `.null` context
payload: `auditValue` reads neither (the ordinal is its only state input) ⇒ the command alone
fixes the audit, wherever it waits. -/
def ownAudit (hash : Hash) (value : Value) : Option (ObjectKey × Bytes) :=
  if textAt value "type" ≠ "row-update" then none else
  match member value "resolved" with
  | none => none
  | some supplied =>
    let ctx := field value "context"
    let payload := auditValue (record .requestContent (field ctx "content"))
      ⟨0, ⟨actor (field ctx "actor"), numberAt ctx "received_ms", .null⟩, textAt value "action",
        200, "row_updated"⟩
    let bytes := encodeRecord .requestRecord payload
    if record .requestRecord (field supplied "request") =
        ⟨.requestRecord, hash bytes, bytes.size⟩ then
      some (⟨.record, hash bytes⟩, bytes)
    else none

/-- The key `ownAudit` answers under when it answers: the one the command claims, read without
encoding anything. -/
def claimedAudit (value : Value) : Option ObjectKey :=
  if textAt value "type" ≠ "row-update" then none else
    (member value "resolved").map fun supplied =>
      ⟨.record, ⟨textAt (field supplied "request") "sha256"⟩⟩

/-- The audit record that a hit or a check is about to write (C02, C04): its number is not among its
bytes ⇒ the command alone fixes them, the receipt that comes with it can name it (P17). -/
def answerAudit (value : Value) : Option Bytes := do
  let (route, outcome) ← match textAt value "type" with
    | "lookup-hit" => some ("lookup", "hit")
    | "check-answer" => some ("check",
        if textAt (field value "verification") "status" == "failed" then "verification_failed"
        else textAt value "verdict")
    | _ => none
  let ctx := field value "context"
  return encodeRecord .requestRecord (auditValue (record .requestContent (field ctx "content"))
    ⟨0, ⟨actor (field ctx "actor"), numberAt ctx "received_ms", .null⟩, route, 200, outcome⟩)

/-- Every projection below follows exact transport shape and scalar validation. `latest` = the
row lookup `resolved` reads (SW-A3: the driver passes the serial overlay's, = `latestRow state`
on the exact prefix). -/
def decode (state : State) (data : CandidateData) (value : Value)
    (hash : Hash) (latest : String → String → Option Row := latestRow state) :
    Except DecodeError Command := do
  let tag := textAt value "type"
  let some shape := schema tag | throw .usage
  if ¬ transportShape shape value then throw .usage
  if ¬ Denotes shape value then throw (.decision (.semantic .invalid))
  match tag with
  | "request" =>
    let ctx ← context state data (field value "context") hash
    return .request ctx ⟨textAt value "statement", optionalString value "artifact_sha256",
      optionalString value "note"⟩ (optionalString value "idempotency_key")
  | "lookup-hit" | "lookup-miss" =>
    let ctx ← context state data (field value "context") hash
    let selected := if tag = "lookup-hit" then some (entry (field value "entry")) else none
    let issuance ← if tag = "lookup-hit" then do
        let receipt ← load data .deliveryReceipt (field value "issuance") hash
        pure (some receipt)
      else pure none
    return .lookup ⟨ctx, keys (field value "keys"), placed state value,
      numberAt value "expected_catalog_revision", selected, issuance⟩
  | "check-answer" =>
    if ¬ TypedFormat (field value "output") "fvapi.check-output.v1" then
      throw (.decision (.semantic .invalid))
    let ctx ← context state data (field value "context") hash
    let issued ← load data .deliveryReceipt (field value "issuance") hash
    let verified ← verification (field value "verification")
    return .check ⟨ctx, placed state value, numberAt value "expected_catalog_revision",
      entry (field value "entry"), textAt value "spec_id", blob (field value "input"),
      blob (field (field value "output") "blob"), textAt value "verdict" == "accept",
      textAt value "coverage" == "full", verified, issued⟩
  | "row-update" =>
    let ctx ← context state data (field value "context") hash
    let some status := rowState (textAt value "state") | throw .usage
    let resolved ← resolved state data ctx value hash latest
    let attempted ← optionalAttempt data ctx.actor.caller (some (textAt value "row")) value hash
    return .update ⟨ctx, textAt value "row", numberAt value "expected_revision",
      textAt value "action", status, resolved,
      (member value "entry").map entry, optionalString value "reason", attempted⟩
  | "admit" =>
    let ctx ← context state data (field value "context") hash
    let payload ← load data .entryRevision (field value "entry") hash
    let receipt ← load data .admissionReceipt (field value "receipt") hash
    let row := (member value "row").map fun row =>
      (textAt row "id", numberAt row "expected_revision")
    let attempted ← optionalAttempt data ctx.actor.caller (row.map Prod.fst) value hash
    return .admit ⟨ctx, ⟨⟨textAt payload "id", numberAt payload "revision"⟩, payload⟩,
      numberAt value "expected_revision", receipt, row, attempted⟩
  | "issue-reference" =>
    return .issue (textAt value "caller_id")
      (← load data .deliveryReceipt (field value "receipt") hash)
  | "semantic-failure" =>
    let ctx ← context state data (field value "context") hash
    return .semanticFailure ⟨ctx, textAt value "route", numberAt value "status",
      textAt value "outcome", placed state value⟩
  | "provision" =>
    let reference := field value "record"
    let some kind := kindOfName (textAt reference "kind") | throw .usage
    return .provision (textAt value "caller_id") (record kind reference)
  | "noop" => return .noop (textAt value "caller_id")
  | _ => throw .usage

end Fvapi.Store.DevCommand
