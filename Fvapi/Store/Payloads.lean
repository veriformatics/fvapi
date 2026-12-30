import Fvapi.Store.Schema
import Fvapi.Store.IndexKey

/-! Exact persistent registry + local constraints; independent of the wire schemas. -/
namespace Fvapi.Store

open Fvapi.Json

private def req (n : String) (s : Scalar) : Field := required n (atom s)
private def opt (n : String) (s : Scalar) : Field := optional n (atom s)
def payload (fs : List Field) : Schema := .record (req "caller_id" .token :: fs)

def keysSchema : Schema := .record [opt "spec_id" .ident, opt "artifact_sha256" .sha256,
  opt "statement_digest" .digest]

def entrySchema : Schema := .record [req "id" .ident, req "revision" .positive]
def subjectSchema : Schema := .record [req "name" (.text 1 256),
  opt "artifact_sha256" .sha256]
def targetSchema : Schema := .record [req "spec_id" .ident, req "statement_digest" .digest,
  req "module" .leanName, req "declaration" .leanName]
def targetsSchema : Schema := .array 1 256 targetSchema

def checkerSchema : Schema := .record [req "spec_id" .ident, req "declaration" .leanName,
  required "coverage" (enumeration ["full", "partial"])]

/-- E-A86: the module's numbers + the functions that an entry is about, by their code. -/
def codeSchema : Schema := .record [req "imports" .number, opt "segments" (.text 1 1024),
  req "data_bytes" .number, opt "start" .number, opt "call_ctors" .number,
  opt "apply_data_relocs" .number, opt "initialize" .number,
  required "functions" (.array 1 32 (.record [opt "name" (.text 1 256),
    req "fingerprint" .digest, req "things" (.text 2 3072)]))]

def typedBlobSchema : Schema := .record [req "format" .label, req "version" .positive,
  required "blob" blobSchema]

def indexNames : List String := ["entries", "entry-heads", "spec", "digest", "subject",
  "rows", "open-miss", "idempotency"]

def streamSchema : Schema := .union [
  .record [required "name" (enumeration ["authority", "requests", "answers", "changes"])],
  .record [required "name" (literal "attempts"), req "caller_id" .token, req "row" .id128],
  .record [required "name" (literal "evidence"), required "entry" entrySchema],
  .record [required "name" (literal "checkpoint"), required "index" (enumeration indexNames)]]

def headSchema : Schema := .record [req "count" .number, req "blocks" .number,
  optional "root" (refSchema .historyNode), opt "level" .number]

def prefixSchema : Schema := .record [req "operation" .number,
  required "authority" headSchema]

def basisSchema : Schema := .record [req "store_id" .id128, req "generation" .number,
  req "operation" .number, req "decision_operation" .number, req "catalog_revision" .number]

def routeNames : List String := ["health", "me", "catalog", "entry", "lookup", "matches",
  "bundle", "check", "request", "rows", "changes", "row", "claim", "release", "decline",
  "resolve", "answers", "admit"]

def outcomeNames : List String := ["queued", "replay", "hit", "miss", "accept", "reject",
  "verification_failed", "row_updated", "admitted", "reference_issued", "unknown_entry",
  "no_checker", "unknown_row", "bad_transition", "idempotency_mismatch"]

def stateSchema : Schema := enumeration ["queued", "being_proved", "added", "declined"]

def verificationSchema : Schema := .union [
  .record [required "status" (literal "kernel_certificate"),
    required "certificate" blobSchema],
  .record [required "status" (enumeration ["compiled_evaluation", "failed"])]]

def lookupResultSchema : Schema := .record [required "operation" (literal "lookup"),
  required "keys" keysSchema, required "outcome" (enumeration ["hit", "miss"]),
  optional "entry" entrySchema]

def checkResultSchema : Schema := .record [required "operation" (literal "check"),
  required "entry" entrySchema, req "spec_id" .ident, required "input" blobSchema,
  required "output" typedBlobSchema, required "verdict" (enumeration ["accept", "reject"]),
  required "coverage" (enumeration ["full", "partial"]),
  required "verification" verificationSchema]

def kernelNames : List String := ["leanchecker", "leanchecker-paranoid", "lean4lean",
  "nanoda", "con-leche", "con-ron"]

def kernelResultSchema : Schema := .record [required "name" (enumeration kernelNames),
  required "status" (enumeration ["accept", "reject", "decline", "crash", "timeout"]),
  optional "feature" blobSchema, req "wall_ms" .number,
  req "rc" (.integer (-2147483648) 2147483647)]

def entryPayload : Schema := payload [req "id" .ident, req "revision" .positive,
  req "title" (.text 1 256), req "entry_kind" .ident, req "claim" (.text 1 1024),
  required "subject" subjectSchema, required "targets" targetsSchema,
  optional "checker" checkerSchema, req "toolchain" .label, req "licence_spdx" .spdx,
  req "terms" (.text 1 1024), required "archive" blobSchema, req "unpacked_bytes" .positive,
  required "admission" (refSchema .admissionReceipt), req "admitted_ms" .number,
  optional "code" codeSchema]

def originPayload : Schema := payload [req "id" .id128,
  required "origin" (enumeration ["request", "miss"]), required "keys" keysSchema,
  opt "statement" .source, opt "note" (.text 0 65536), opt "idempotency_key" .token,
  req "created_ms" .number, required "request" (refSchema .requestRecord)]

def rowPayload : Schema := payload [req "id" .id128, req "revision" .positive,
  required "origin" (refSchema .rowOrigin), required "state" stateSchema, req "count" .positive,
  optional "resolved" (.record [req "statement" .source,
    required "request" (refSchema .requestRecord)]),
  required "attempts" headSchema, req "attempt_count" .number, req "attempt_events" .number,
  optional "entry" entrySchema, opt "reason" (.text 1 4096), req "seq" .positive,
  req "updated_ms" .number]

def attemptPayload : Schema := payload [req "row" .id128, req "number" .positive,
  req "version" .positive, req "event" .positive,
  required "state" (enumeration ["active", "released", "expired", "closed"]),
  req "claimed_ms" .number, req "expires_ms" .number, opt "ended_ms" .number]

def contentPayload : Schema := payload [required "route" (enumeration routeNames),
  required "body_mode" (enumeration ["none", "json", "bytes"]),
  required "captures" blobSchema, required "query" blobSchema, required "body" blobSchema]

def auditPayload : Schema := payload [req "principal" .token, req "credential_id" .token,
  required "scope" blobSchema, required "policy" blobSchema,
  required "route" (enumeration routeNames), req "received_ms" .number,
  req "status" .number, required "outcome" (enumeration outcomeNames),
  required "retention" (enumeration ["retained", "content_free"]),
  optional "content" (refSchema .requestContent)]

def answerPayload : Schema := payload [req "id" .id128, req "at_ms" .number,
  required "request" (refSchema .requestRecord), required "basis" basisSchema,
  required "result" (.union [lookupResultSchema, checkResultSchema])]

def targetsBlobSchema : Schema := .record [
  required "format" (literal "fvapi.comparator-targets.v1"),
  required "version" (atom (.integer 1 1)),
  required "targets" (.array 1 maxNumber (atom (.text 1 65536)))]

def executionBlobSchema : Schema := .record [
  required "format" (literal "fvapi.execution-identity.v1"),
  required "version" (atom (.integer 1 1)), req "profile_id" .profileId,
  required "build" (.record [req "label" .label, required "binary" blobSchema]),
  required "runtime" blobSchema,
  required "comparator" (.record [req "label" .label, required "executable" blobSchema,
    required "source" blobSchema, required "targets" (.array 1 maxNumber (atom (.text 1 65536)))])]

def profilePayload : Schema := payload [req "profile_id" .profileId,
  required "profile" typedBlobSchema, required "execution" typedBlobSchema,
  required "build" (.record [req "label" .label, required "binary" blobSchema,
    required "runtime" blobSchema]),
  required "comparator" (.record [req "label" .label, required "executable" blobSchema,
    required "source" blobSchema, required "targets" typedBlobSchema]),
  req "recorded_ms" .number]

def challengePayload : Schema := payload [req "format" .label, req "version" .positive,
  required "challenge" blobSchema, required "expected_source" blobSchema,
  req "snapshot_sha256" .sha256, required "provenance" (literal "founder_provisioned"),
  req "provisioned_ms" .number]

def evidencePayload : Schema := payload [required "entry" entrySchema,
  required "target" targetSchema, required "profile" (refSchema .verificationProfile),
  required "challenge" (refSchema .challenge), required "challenge_export" blobSchema,
  required "solution_export" blobSchema, required "config" typedBlobSchema,
  required "allowlist" typedBlobSchema, required "report" typedBlobSchema,
  required "kernels" (.array 1 16 kernelResultSchema), req "at_ms" .number]

def admissionPayload : Schema := payload [required "entry" entrySchema,
  required "binding" (.record [required "subject" subjectSchema,
    required "targets" targetsSchema, required "archive" blobSchema,
    req "unpacked_bytes" .positive]),
  required "challenge" (refSchema .challenge), required "profile" (refSchema .verificationProfile),
  required "evidence" headSchema, req "at_ms" .number]

def deliveryPayload : Schema := payload [required "event" (literal "reference_issued"),
  required "request" (refSchema .requestRecord), optional "answer" (refSchema .answer),
  required "entry" entrySchema, required "offered" (.array 1 2 blobSchema),
  req "terms" (.text 1 1024),
  required "profile" (refSchema .verificationProfile), req "principal" .token,
  req "credential_id" .token, required "scope" blobSchema, required "policy" blobSchema,
  req "at_ms" .number]

def effectSchema : Schema :=
  let common := [req "operation" .positive, req "generation" .positive, req "caller_id" .token]
  let branch := fun (tag : String) (fs : List Field) =>
    Schema.record (required "command" (literal tag) :: common ++ fs)
  let audit := required "request" (refSchema .requestRecord)
  let origin := required "origin" (refSchema .rowOrigin)
  let row := required "row" (refSchema .rowRevision)
  let answer := required "answer" (refSchema .answer)
  let delivery := required "receipt" (refSchema .deliveryReceipt)
  .union [branch "request-created" [audit, origin, row], branch "request-replay" [audit],
    branch "lookup-hit" [audit, answer, delivery],
    branch "lookup-miss-new" [audit, answer, origin, row],
    branch "lookup-miss-coalesce" [audit, answer, row],
    branch "check-answer" [audit, answer, delivery], branch "row-update" [audit, row],
    branch "admit" [audit, required "entry" (refSchema .entryRevision),
      required "receipt" (refSchema .admissionReceipt), optional "row" (refSchema .rowRevision)],
    branch "issue-reference" [delivery], branch "semantic-failure" [audit],
    branch "provision" [required "descriptor" (refsSchema [.challenge, .verificationProfile])]]

def segmentPayload : Schema :=
  let common := [required "stream" streamSchema, req "generation" .positive,
    req "first" .positive, req "last" .positive, req "count" .positive]
  payload (common ++ [required "items" (.array 1 1024
    (.union [effectSchema, refsSchema [.requestRecord, .answer, .rowRevision, .rowAttempt,
      .evidence]]))])

def edgeSchema : Schema := .record [req "first" .positive, req "last" .positive,
  req "count" .positive, req "blocks" .positive,
  required "object" (refsSchema [.segment, .historyNode, .indexChunk])]

def historyPayload : Schema := payload [required "stream" streamSchema,
  req "level" .number, req "first" .positive, req "last" .positive,
  req "count" .positive, req "blocks" .positive,
  required "children" (.array 1 128 edgeSchema)]

def indexItemSchema (index : String) : Schema :=
  if index = "entries" ∨ index = "entry-heads" then
    .record [required "entry" entrySchema, required "record" (refSchema .entryRevision)]
  else if index = "spec" then .record [req "spec_id" .ident, required "entry" entrySchema]
  else if index = "digest" then
    .record [req "statement_digest" .digest, required "entry" entrySchema]
  else if index = "subject" then
    .record [req "artifact_sha256" .sha256, required "entry" entrySchema]
  else if index = "rows" then .record [req "caller_id" .token, req "id" .id128,
    required "record" (refSchema .rowRevision)]
  else if index = "open-miss" then .record [req "caller_id" .token,
    required "keys" keysSchema, req "id" .id128, required "record" (refSchema .rowRevision)]
  else .record [req "caller_id" .token, req "key" .token,
    required "origin" (refSchema .rowOrigin), req "row" .id128]

/-- E-A56 P21 v2: `{caller_id, index, items}`; ordinals live on P19 edges, the source on P23. -/
def chunkPayload : Schema := .union (indexNames.map fun name => payload [
  required "index" (literal name), required "items" (.array 1 1024 (indexItemSchema name))])

def checkpointPayload : Schema := payload [required "index" (enumeration indexNames),
  required "source" prefixSchema, required "chunks" headSchema]

def viewSchema : Schema := .record [optional "checkpoint" (refSchema .indexCheckpoint),
  req "covered_operation" .number, req "tail_count" .number, req "tail_bytes" .number]

def compatibilitySchema : Schema := .record [
  required "format" (literal "fvapi.store.write.v1"), required "version" (atom (.integer 1 1)),
  required "requires" (.array 0 0 (atom .ident)),
  required "namespace" (literal "sha256-v1"), required "authority" (literal "effects-v1"),
  required "history" (literal "append128-v1"), required "lock" (literal "flock-v1"),
  required "commit" (literal "root-last-v1")]

def generationPayload : Schema := payload [req "store_id" .id128, req "number" .number,
  optional "previous" (refSchema .generation), required "compatibility" compatibilitySchema,
  req "last_operation" .number, req "last_request" .number, req "last_answer" .number,
  req "last_change_seq" .number, req "catalog_revision" .number,
  required "authority" headSchema, required "requests" headSchema,
  required "answers" headSchema, required "changes" headSchema,
  required "views" (.record (indexNames.map fun n => required n viewSchema)),
  req "created_ms" .number]

def payloadSchema : Kind → Schema
  | .entryRevision => entryPayload | .rowOrigin => originPayload | .rowRevision => rowPayload
  | .rowAttempt => attemptPayload | .requestContent => contentPayload
  | .requestRecord => auditPayload | .answer => answerPayload
  | .verificationProfile => profilePayload | .challenge => challengePayload
  | .evidence => evidencePayload | .admissionReceipt => admissionPayload
  | .deliveryReceipt => deliveryPayload | .segment => segmentPayload
  | .historyNode => historyPayload | .indexChunk => chunkPayload
  | .indexCheckpoint => checkpointPayload | .generation => generationPayload

def envelopeSchema (p : Schema) : Schema := .record [
  req "format" .label, req "kind" .ident, req "version" .positive,
  required "requires" (.array 0 32 (atom .ident)), required "payload" p]

def currentSchema : Schema := .record [required "format" (literal "fvapi.store.current.v1"),
  required "generation" (refSchema .generation), req "number" .number]

def recordBound (k : Kind) : Nat := schemaBound (envelopeSchema (payloadSchema k))

def currentBound : Nat := schemaBound currentSchema

/-- Missing fields are rejected by schema; these projections only express refinements. -/
def field (v : Value) (n : String) : Value := (member v n).getD .null

def stringList (xs : List Value) : List String := xs.filterMap fun v =>
  match v with | .str s => some s | _ => none

def KeysNonempty (v : Value) : Prop :=
  present v "spec_id" ∨ present v "artifact_sha256" ∨ present v "statement_digest"

def HeadLocal (v : Value) : Prop :=
  (numberAt v "count" = 0 ∧ numberAt v "blocks" = 0 ∧
    ¬ present v "root" ∧ ¬ present v "level") ∨
  (0 < numberAt v "count" ∧ 0 < numberAt v "blocks" ∧
    present v "root" ∧ present v "level" ∧ numberAt v "level" ≤ 7 ∧
    numberAt v "blocks" ≤ numberAt v "count" ∧
    numberAt v "blocks" ≤ 128 ^ (numberAt v "level" + 1) ∧
    (0 < numberAt v "level" → 128 ^ numberAt v "level" < numberAt v "blocks"))

def ChildrenAdjacent : List Value → Prop
  | [] | [_] => True
  | before :: after :: rest => numberAt before "last" + 1 = numberAt after "first" ∧
      ChildrenAdjacent (after :: rest)

def ChildrenLocal (v : Value) : Prop :=
  (∀ child ∈ arrayAt v "children",
    numberAt child "last" + 1 = numberAt child "first" + numberAt child "count") ∧
  ((arrayAt v "children").head?.map (fun child => numberAt child "first")) =
    some (numberAt v "first") ∧
  ((arrayAt v "children").getLast?.map (fun child => numberAt child "last")) =
    some (numberAt v "last") ∧ ChildrenAdjacent (arrayAt v "children")

/-- E-A84: the kind P19 gives a node's children, told by the node's own level + stream. -/
def childKind (v : Value) : String :=
  if numberAt v "level" = 0 then
    if textAt (field v "stream") "name" = "checkpoint" then "index-chunk" else "segment"
  else "history-node"

/-- Children of one kind; those of `whole` hold `full` blocks each (arguments: worked out once a
node, not once a child). -/
def EdgesPacked (kind : String) (full : Nat) (edges whole : List Value) : Prop :=
  (∀ edge ∈ edges, textAt (field edge "object") "kind" = kind) ∧
    ∀ edge ∈ whole, numberAt edge "blocks" = full

/-- E-A84: P19's packing as far as a node's own bytes show it. A leaf's children are one block each,
its last too; above a leaf the last child may still fill. -/
def PackingLocal (v : Value) : Prop :=
  numberAt v "blocks" ≤ 128 ^ (numberAt v "level" + 1) ∧
  EdgesPacked (childKind v) (128 ^ numberAt v "level") (arrayAt v "children")
    (if numberAt v "level" = 0 then arrayAt v "children" else (arrayAt v "children").dropLast)

def AuthorityOrdinals (v : Value) : Prop :=
  ∀ indexed ∈ (arrayAt v "items").zipIdx,
    numberAt indexed.1 "operation" = numberAt v "first" + indexed.2

def LexStrings : List String → List String → Prop
  | [], _ :: _ => True
  | a :: as, b :: bs => a < b ∨ (a = b ∧ LexStrings as bs)
  | _, _ => False

def TargetsLocal (v : Value) : Prop :=
  (arrayAt v "targets").Pairwise fun a b =>
    LexStrings [textAt a "spec_id", textAt a "statement_digest", textAt a "module",
      textAt a "declaration"]
      [textAt b "spec_id", textAt b "statement_digest", textAt b "module",
      textAt b "declaration"]

def TypedFormat (v : Value) (format : String) : Prop :=
  textAt v "format" = format ∧ numberAt v "version" = 1

def bodyMode (route : String) : String :=
  if route = "check" then "bytes"
  else if route ∈ ["lookup", "request", "claim", "release", "decline", "resolve", "admit"]
    then "json" else "none"

/-- Exact retained-route table; no blanket audit guarantee. -/
def AuditAllowed (route : String) (status : Nat) (outcome : String) : Prop :=
  (route = "request" ∧ status = 202 ∧ outcome ∈ ["queued", "replay"]) ∨
  (route = "lookup" ∧ ((status = 200 ∧ outcome = "hit") ∨
    (status = 404 ∧ outcome = "miss"))) ∨
  (route = "check" ∧ ((status = 200 ∧ outcome ∈ ["accept", "reject", "verification_failed"]) ∨
    (status = 404 ∧ outcome = "unknown_entry") ∨
    (status = 409 ∧ outcome ∈ ["no_checker", "unknown_entry"]))) ∨
  (route ∈ ["claim", "release", "decline", "resolve"] ∧
    ((status = 200 ∧ outcome = "row_updated") ∨
     (status = 404 ∧ outcome = "unknown_row") ∨
     (status = 409 ∧ outcome = "bad_transition"))) ∨
  (route = "admit" ∧ status = 200 ∧ outcome = "admitted")

def SegmentKind (stream : String) : Option Kind :=
  if stream = "requests" then some .requestRecord
  else if stream = "answers" then some .answer
  else if stream = "changes" then some .rowRevision
  else if stream = "attempts" then some .rowAttempt
  else if stream = "evidence" then some .evidence else none

def PayloadLocal (kind : Kind) (v : Value) : Prop :=
  match kind with
  | .entryRevision => TargetsLocal v ∧ numberAt (field v "archive") "bytes" > 0 ∧
      textAt v "terms" = "provisional: internal evaluation only"
  | .rowOrigin =>
      if textAt v "origin" = "request" then
        present v "statement" ∧ ¬ present (field v "keys") "spec_id" ∧
          ¬ present (field v "keys") "statement_digest"
      else KeysNonempty (field v "keys") ∧ ¬ present v "statement" ∧
        ¬ present v "note" ∧ ¬ present v "idempotency_key"
  | .rowRevision => HeadLocal (field v "attempts") ∧
      numberAt (field v "attempts") "count" = numberAt v "attempt_events" ∧
      (present v "entry" ↔ textAt v "state" = "added") ∧
      (present v "reason" ↔ textAt v "state" = "declined") ∧
      numberAt v "attempt_count" ≤ numberAt v "attempt_events" ∧
      (numberAt v "attempt_count" = 0 ↔ numberAt v "attempt_events" = 0)
  | .rowAttempt => (present v "ended_ms" ↔ textAt v "state" ≠ "active") ∧
      numberAt v "claimed_ms" ≤ numberAt v "expires_ms" ∧
      (present v "ended_ms" → numberAt v "claimed_ms" ≤ numberAt v "ended_ms")
  | .requestContent => textAt v "body_mode" = bodyMode (textAt v "route") ∧
      (textAt v "body_mode" = "none" → numberAt (field v "body") "bytes" = 0) ∧
      (textAt v "body_mode" = "bytes" → numberAt (field v "body") "bytes" ≤ 65536)
  | .requestRecord => (present v "content" ↔ textAt v "retention" = "retained") ∧
      AuditAllowed (textAt v "route") (numberAt v "status") (textAt v "outcome")
  | .answer =>
      let r := field v "result"
      if textAt r "operation" = "lookup" then KeysNonempty (field r "keys") ∧
        (present r "entry" ↔ textAt r "outcome" = "hit")
      else TypedFormat (field r "output") "fvapi.check-output.v1"
  | .verificationProfile => TypedFormat (field v "profile") "fvapi.verification-profile" ∧
      TypedFormat (field v "execution") "fvapi.execution-identity.v1" ∧
      TypedFormat (field (field v "comparator") "targets") "fvapi.comparator-targets.v1"
  | .challenge => textAt v "snapshot_sha256" = textAt (field v "expected_source") "sha256"
  | .evidence => TypedFormat (field v "config") "fvapi.comparator-config.v1" ∧
      TypedFormat (field v "allowlist") "fvapi.axiom-allowlist.v1" ∧
      TypedFormat (field v "report") "fvapi.replay-report.v1" ∧
      ((arrayAt v "kernels").map fun r => textAt r "name").Nodup ∧
      ∀ r ∈ arrayAt v "kernels", present r "feature" ↔ textAt r "status" = "decline"
  | .admissionReceipt => TargetsLocal (field v "binding") ∧
      HeadLocal (field v "evidence") ∧
      numberAt (field v "evidence") "count" = (arrayAt (field v "binding") "targets").length ∧
      0 < numberAt (field (field v "binding") "archive") "bytes"
  | .deliveryReceipt => True
  | .segment => numberAt v "count" = (arrayAt v "items").length ∧
      numberAt v "last" + 1 = numberAt v "first" + numberAt v "count" ∧
      let name := textAt (field v "stream") "name"
      if name = "authority" then
        (∀ item ∈ arrayAt v "items", Denotes effectSchema item ∧
          numberAt item "generation" = numberAt v "generation") ∧ AuthorityOrdinals v
      else ∃ k, SegmentKind name = some k ∧
        ∀ item ∈ arrayAt v "items", Denotes (refSchema k) item
  | .historyNode => numberAt v "level" ≤ 7 ∧
      numberAt v "count" = ((arrayAt v "children").map (fun e => numberAt e "count")).sum ∧
      numberAt v "blocks" = ((arrayAt v "children").map (fun e => numberAt e "blocks")).sum ∧
      numberAt v "last" + 1 = numberAt v "first" + numberAt v "count" ∧ ChildrenLocal v ∧
      PackingLocal v
  | .indexChunk => KeysAscending ((arrayAt v "items").map (itemKeyOf (textAt v "index")))
  | .indexCheckpoint => HeadLocal (field v "chunks") ∧
      HeadLocal (field (field v "source") "authority") ∧
      numberAt (field v "source") "operation" =
        numberAt (field (field v "source") "authority") "count"
  | .generation =>
      (present v "previous" ↔ numberAt v "number" ≠ 0) ∧
      (∀ pair ∈ [("authority", "last_operation"), ("requests", "last_request"),
        ("answers", "last_answer"), ("changes", "last_change_seq")],
        HeadLocal (field v pair.1) ∧ numberAt (field v pair.1) "count" = numberAt v pair.2) ∧
      (∀ name ∈ indexNames,
        let h := field (field v "views") name
        numberAt h "covered_operation" + numberAt h "tail_count" = numberAt v "last_operation" ∧
        (¬ present h "checkpoint" → numberAt h "covered_operation" = 0) ∧
        (numberAt h "tail_count" = 0 → numberAt h "tail_bytes" = 0)) ∧
      (numberAt v "number" = 0 →
        numberAt v "last_operation" = 0 ∧ numberAt v "last_request" = 0 ∧
        numberAt v "last_answer" = 0 ∧ numberAt v "last_change_seq" = 0 ∧
        numberAt v "catalog_revision" = 0 ∧
        ∀ name ∈ indexNames,
          let h := field (field v "views") name
          ¬ present h "checkpoint" ∧ numberAt h "covered_operation" = 0 ∧
            numberAt h "tail_count" = 0 ∧ numberAt h "tail_bytes" = 0)

def PayloadAdmissible (k : Kind) (v : Value) : Prop :=
  Denotes (payloadSchema k) v ∧ PayloadLocal k v

instance (v : Value) : Decidable (KeysNonempty v) := by
  unfold KeysNonempty
  infer_instance

instance (v : Value) : Decidable (HeadLocal v) := by
  unfold HeadLocal
  infer_instance

instance lexStringsDecidable (xs ys : List String) : Decidable (LexStrings xs ys) := by
  cases xs with
  | nil => cases ys <;> simp only [LexStrings] <;> infer_instance
  | cons a rest =>
    cases ys with
    | nil => exact inferInstanceAs (Decidable False)
    | cons b tail =>
      letI := lexStringsDecidable rest tail
      exact inferInstanceAs (Decidable (a < b ∨ (a = b ∧ LexStrings rest tail)))

instance (v : Value) : Decidable (TargetsLocal v) := by
  unfold TargetsLocal
  infer_instance

/-- Each item stands before the next one. -/
@[specialize] def ascending {α : Type} (before : α → α → Prop) [DecidableRel before] : List α → Bool
  | a :: b :: rest => decide (before a b) && ascending before (b :: rest)
  | _ => true

theorem ascending_iff {α : Type} {before : α → α → Prop} [DecidableRel before]
    (trans : ∀ a b c, before a b → before b c → before a c) :
    ∀ items : List α, ascending before items = true ↔ items.Pairwise before
  | [] => by simp [ascending]
  | [_] => by simp [ascending]
  | a :: b :: rest => by
    rw [show ascending before (a :: b :: rest) =
      (decide (before a b) && ascending before (b :: rest)) from rfl, Bool.and_eq_true,
      decide_eq_true_eq, ascending_iff (before := before) trans (b :: rest)]
    refine ⟨fun ⟨first, after⟩ => List.pairwise_cons.2 ⟨fun c found => ?_, after⟩, fun all =>
      ⟨List.rel_of_pairwise_cons all List.mem_cons_self, (List.pairwise_cons.1 all).2⟩⟩
    rcases List.mem_cons.1 found with rfl | found
    · exact first
    · exact trans a b c first (List.rel_of_pairwise_cons after found)

theorem LexStrings.trans : ∀ {xs ys zs : List String},
    LexStrings xs ys → LexStrings ys zs → LexStrings xs zs
  | [], _ :: _, _ :: _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, .inl one, .inl two => .inl (String.lt_trans one two)
  | _ :: _, _ :: _, _ :: _, .inl one, .inr ⟨same, _⟩ => .inl (same ▸ one)
  | _ :: _, _ :: _, _ :: _, .inr ⟨same, _⟩, .inl two => .inl (same ▸ two)
  | _ :: _, _ :: _, _ :: _, .inr ⟨same, one⟩, .inr ⟨other, two⟩ =>
    .inr ⟨same.trans other, one.trans two⟩

/-- Neighbours decide it: an entry of 256 targets has 32,640 pairs, 32 ms at each reading of its
record. -/
def targetsLocalDecidable (v : Value) : Decidable (TargetsLocal v) :=
  let names (target : Value) := [textAt target "spec_id", textAt target "statement_digest",
    textAt target "module", textAt target "declaration"]
  decidable_of_iff _ (ascending_iff (before := fun a b => LexStrings (names a) (names b))
    (fun _ _ _ => LexStrings.trans) (arrayAt v "targets"))

@[csimp] theorem instDecidableTargetsLocal_eq_neighbours :
    @instDecidableTargetsLocal = @targetsLocalDecidable := by
  funext v
  exact Subsingleton.elim _ _

instance (v : Value) (format : String) : Decidable (TypedFormat v format) := by
  unfold TypedFormat
  infer_instance

instance (route : String) (status : Nat) (outcome : String) :
    Decidable (AuditAllowed route status outcome) := by
  unfold AuditAllowed
  infer_instance

instance childrenAdjacentDecidable (values : List Value) : Decidable (ChildrenAdjacent values) :=
  match values with
  | [] | [_] => inferInstanceAs (Decidable True)
  | before :: after :: rest => by
    letI := childrenAdjacentDecidable (after :: rest)
    exact inferInstanceAs (Decidable (numberAt before "last" + 1 = numberAt after "first" ∧
      ChildrenAdjacent (after :: rest)))

instance childrenLocalDecidable (v : Value) : Decidable (ChildrenLocal v) := by
  unfold ChildrenLocal
  infer_instance

instance edgesPackedDecidable (kind : String) (full : Nat) (edges whole : List Value) :
    Decidable (EdgesPacked kind full edges whole) := by
  unfold EdgesPacked
  infer_instance

instance packingLocalDecidable (v : Value) : Decidable (PackingLocal v) := by
  unfold PackingLocal
  infer_instance

instance authorityOrdinalsDecidable (v : Value) : Decidable (AuthorityOrdinals v) := by
  unfold AuthorityOrdinals
  infer_instance

instance payloadLocalDecidable (kind : Kind) (v : Value) : Decidable (PayloadLocal kind v) := by
  cases kind <;> simp only [PayloadLocal]
  all_goals repeat' first | infer_instance | split

instance (kind : Kind) (v : Value) : Decidable (PayloadAdmissible kind v) := by
  unfold PayloadAdmissible
  infer_instance

end Fvapi.Store
