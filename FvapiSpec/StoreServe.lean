import FvapiSpec.Hash
import FvapiSpec.Store.Surface
import FvapiSpec.StoreHistory
import FvapiSpec.StoreNative

/-! What a store answers (contract `docs/contracts/U4B-native.md` § 4, O7 + O9): the command that a
value stands for, what one run makes of the commands that wait, what their answers say. Rows
V04a–V04c, C21, D06, S16, E-A26, E-A54 + E-A80 of `docs/contracts/U4-tables.md`. What a command does
= `Commands.lean` + `Checked.lean`. -/
namespace FvapiSpec.StoreServe

open Fvapi.Json FvapiSpec.Store
open FvapiSpec.StoreNative (Call Reply)

/-! ## A command as it is sent (V04a) -/

private def one (name : String) (kind : Scalar) : Field := required name (atom kind)
private def maybe (name : String) (kind : Scalar) : Field := optional name (atom kind)

def contextSchema : Schema := .record [
  required "actor" (.record [one "caller_id" .token, one "principal" .token,
    one "credential_id" .token, required "scope" blobSchema, required "policy" blobSchema]),
  one "received_ms" .number, required "content" (refSchema .requestContent)]

/-- The writer alone knows the position that a command is decided at (E-A80). -/
def sentBasisSchema : Schema := .record [one "store_id" .id128, one "generation" .number,
  one "operation" .number, maybe "decision_operation" .number, one "catalog_revision" .number]

def commandFields : String → Option (List Field)
  | "request" => some [required "context" contextSchema, one "statement" .source,
      maybe "artifact_sha256" .sha256, maybe "note" (.text 0 65536),
      maybe "idempotency_key" .token]
  | "lookup-hit" => some [required "context" contextSchema, required "keys" keysSchema,
      required "basis" sentBasisSchema, one "expected_catalog_revision" .number,
      required "entry" entrySchema, required "issuance" (refSchema .deliveryReceipt)]
  | "lookup-miss" => some [required "context" contextSchema, required "keys" keysSchema,
      required "basis" sentBasisSchema, one "expected_catalog_revision" .number]
  | "check-answer" => some [required "context" contextSchema, required "entry" entrySchema,
      one "spec_id" .ident, required "input" blobSchema, required "output" typedBlobSchema,
      required "verdict" (enumeration ["accept", "reject"]),
      required "coverage" (enumeration ["full", "partial"]),
      required "verification" verificationSchema, required "basis" sentBasisSchema,
      one "expected_catalog_revision" .number, required "issuance" (refSchema .deliveryReceipt)]
  | "row-update" => some [required "context" contextSchema, one "row" .id128,
      one "expected_revision" .positive,
      required "action" (enumeration ["claim", "release", "decline", "resolve"]),
      required "state" stateSchema,
      optional "resolved" (.record [one "statement" .source,
        required "request" (refSchema .requestRecord)]),
      optional "entry" entrySchema, maybe "reason" (.text 1 4096),
      optional "attempt" (refSchema .rowAttempt)]
  | "admit" => some [required "context" contextSchema, required "entry" (refSchema .entryRevision),
      required "receipt" (refSchema .admissionReceipt), one "expected_revision" .number,
      optional "row" (.record [one "id" .id128, one "expected_revision" .positive]),
      optional "attempt" (refSchema .rowAttempt)]
  | "issue-reference" => some [one "caller_id" .token,
      required "receipt" (refSchema .deliveryReceipt)]
  | "semantic-failure" => some [required "context" contextSchema,
      required "route" (enumeration routeNames), one "status" .number,
      required "outcome" (enumeration outcomeNames), optional "basis" basisSchema]
  | "provision" => some [one "caller_id" .token,
      required "record" (refsSchema [.challenge, .verificationProfile])]
  | "noop" => some [one "caller_id" .token]
  | _ => none

/-- The form that a command's `type` asks for. -/
def commandSchema (value : Value) : Option Schema :=
  (commandFields (textAt value "type")).map fun fields =>
    .record (required "type" (literal (textAt value "type")) :: fields)

/-! ### Its form: all that is looked at before it is taken on -/

/-- The JSON type of a scalar; a literal's very text. -/
def ScalarShaped : Scalar → Value → Prop
  | .number, .int _ | .positive, .int _ | .integer _ _, .int _ | .boolean, .bool _ => True
  | .number, _ | .positive, _ | .integer _ _, _ | .boolean, _ => False
  | .literal wanted, .str text => text = wanted
  | _, .str _ => True
  | _, _ => False

mutual
/-- The members, lengths + JSON types that a schema asks for. Whether the scalars are what they
should be + no name comes twice (`Denotes`) is looked at at the command's turn. -/
def Shaped : Schema → Value → Prop
  | .scalar kind, value => ScalarShaped kind value
  | .array low high item, .arr values => low ≤ values.length ∧ values.length ≤ high ∧
      ∀ value ∈ values, Shaped item value
  | .record fields, .obj members => (∀ given ∈ members, given.1 ∈ fields.map Prod.fst) ∧
      FieldsShaped fields (.obj members)
  | .union branches, value => BranchShaped branches value
  | .object, .obj _ => True
  | _, _ => False

def FieldsShaped : List Field → Value → Prop
  | [], _ => True
  | (name, needed, schema) :: fields, value =>
      (match member value name with
       | none => needed = false
       | some child => Shaped schema child) ∧ FieldsShaped fields value

def BranchShaped : List Schema → Value → Prop
  | [], _ => False
  | schema :: branches, value => Shaped schema value ∨ BranchShaped branches value
end

/-! ## The command that it stands for -/

def blobAt (value : Value) : BlobRef := ⟨⟨textAt value "sha256"⟩, numberAt value "bytes"⟩

def recordAt (kind : Kind) (value : Value) : AnyRecordRef :=
  ⟨kind, ⟨textAt value "sha256"⟩, numberAt value "bytes"⟩

def wordAt (value : Value) (name : String) : Option String := (member value name).bind Value.asStr?

def actorAt (value : Value) : Actor := {
  caller := textAt value "caller_id"
  principal := textAt value "principal"
  credential := textAt value "credential_id"
  scope := blobAt (field value "scope")
  policy := blobAt (field value "policy") }

def rowStateAt : String → RowState
  | "being_proved" => .beingProved | "added" => .added | "declined" => .declined | _ => .queued

def verificationAt (value : Value) : CheckVerification :=
  match textAt value "status" with
  | "kernel_certificate" => .certificate (blobAt (field value "certificate"))
  | "compiled_evaluation" => .compiled
  | _ => .failed

def attemptFrom (payload : Value) : Option Attempt :=
  ([.active, .released, .expired, .closed].find? fun state =>
      attemptStateName state == textAt payload "state").map fun state => {
    number := numberAt payload "number"
    version := numberAt payload "version"
    event := numberAt payload "event"
    state
    claimed := numberAt payload "claimed_ms"
    expires := numberAt payload "expires_ms"
    ended := ((member payload "ended_ms").bind Value.asInt?).map Int.toNat }

/-- What a command leaves out of its basis is filled in at its turn (E-A80): the position, for a
recorded failure all of it. -/
def basisAt (state : State) (command : Value) : Basis :=
  let operation := state.counters.operation
  match member command "basis" with
  | none => ⟨state.store, prefixGeneration state operation, operation, operation,
      state.counters.catalog⟩
  | some basis => {
      store := textAt basis "store_id"
      generation := numberAt basis "generation"
      operation := numberAt basis "operation"
      decisionOperation := if (member basis "decision_operation").isSome then
        numberAt basis "decision_operation" else operation
      catalog := numberAt basis "catalog_revision" }

/-- The audit that a hit or a check is about to write (C02, C04): the command alone fixes its bytes,
so the receipt that comes with it can name it (E-A54). -/
def owedAudit (command : Value) : Option Bytes :=
  let context := field command "context"
  let bytes (route outcome : String) := FvapiSpec.Json.canonical (makeEnvelope .requestRecord
    (auditValue (recordAt .requestContent (field context "content"))
      ⟨0, ⟨actorAt (field context "actor"), numberAt context "received_ms", .null⟩, route, 200,
        outcome⟩))
  match textAt command "type" with
  | "lookup-hit" => some (bytes "lookup" "hit")
  | "check-answer" => some (bytes "check"
      (if textAt (field command "verification") "status" = "failed" then "verification_failed"
        else textAt command "verdict"))
  | _ => none

section Reading

variable (hash : Hash) (load : Kind → Value → Except DecisionError Value) (address : AddressMap)
  (state : State)

/-- Its content = the payload that its reference leads to. -/
def contextAt (command : Value) : Except DecisionError Context := do
  let context := field command "context"
  let content ← load .requestContent (field context "content")
  return ⟨actorAt (field context "actor"), numberAt context "received_ms", content⟩

/-- The audit that an update is about to write (C00a), named by its record's bytes; its own number
is not among them. -/
def updateAudit (context : Context) (command : Value) : AnyRecordRef :=
  let content := recordAt .requestContent (field (field command "context") "content")
  let audit := auditFor state context (textAt command "action") 200 "row_updated"
  let bytes := FvapiSpec.Json.canonical (makeEnvelope .requestRecord (auditValue content audit))
  ⟨.requestRecord, hash bytes, bytes.length⟩

/-- The resolved statement of an update's row (C05): the one that it has, which an update may
repeat, or a first one, which names that audit. -/
def resolvedAt (context : Context) (command : Value) : Except DecisionError (Option Resolved) :=
  match member command "resolved",
      (latestRow state context.actor.caller (textAt command "row")).bind Row.resolved with
  | none, held => .ok held
  | some given, some held =>
    if textAt given "statement" = held.statement ∧
        recordAt .requestRecord (field given "request") = address (.audit held.request) then
      .ok (some held)
    else .error (.semantic .invalid)
  | some given, none =>
    if recordAt .requestRecord (field given "request") = updateAudit hash state context command then
      .ok (some ⟨textAt given "statement", state.counters.request + 1⟩)
    else .error (.semantic .invalid)

/-- The attempt that a command brings is its caller's + its row's. -/
def attemptAt (caller : String) (row : Option String) (command : Value) :
    Except DecisionError (Option Attempt) :=
  match member command "attempt" with
  | none => .ok none
  | some reference => do
    let payload ← load .rowAttempt reference
    if textAt payload "caller_id" ≠ caller ∨ row.any (fun id => textAt payload "row" != id) then
      throw (.semantic .callerReference)
    match attemptFrom payload with
    | none => throw (.semantic .invalid)
    | some attempt => return some attempt

/-- The command of a value that has its form, or the first thing that is wrong with it. -/
def commandAt (command : Value) : Except DecisionError Command :=
  match textAt command "type" with
  | "request" => do
    let context ← contextAt load command
    return .request context
      { statement := textAt command "statement"
        artifact := wordAt command "artifact_sha256"
        note := wordAt command "note" } (wordAt command "idempotency_key")
  | "lookup-hit" => do
    let context ← contextAt load command
    let issuance ← load .deliveryReceipt (field command "issuance")
    return .lookup {
      context
      keys := keysFromValue (field command "keys")
      basis := basisAt state command
      expectedCatalog := numberAt command "expected_catalog_revision"
      selected := some (entryFromValue (field command "entry"))
      issuance := some issuance }
  | "lookup-miss" => do
    let context ← contextAt load command
    return .lookup {
      context
      keys := keysFromValue (field command "keys")
      basis := basisAt state command
      expectedCatalog := numberAt command "expected_catalog_revision"
      selected := none
      issuance := none }
  | "check-answer" => do
    let output := field command "output"
    if textAt output "format" ≠ "fvapi.check-output.v1" ∨ numberAt output "version" ≠ 1 then
      throw (.semantic .invalid)
    let context ← contextAt load command
    let issuance ← load .deliveryReceipt (field command "issuance")
    return .check {
      context
      basis := basisAt state command
      expectedCatalog := numberAt command "expected_catalog_revision"
      entry := entryFromValue (field command "entry")
      spec := textAt command "spec_id"
      input := blobAt (field command "input")
      output := blobAt (field output "blob")
      accept := textAt command "verdict" == "accept"
      full := textAt command "coverage" == "full"
      verification := verificationAt (field command "verification")
      issuance }
  | "row-update" => do
    let context ← contextAt load command
    let resolved ← resolvedAt hash address state context command
    let attempt ← attemptAt load context.actor.caller (some (textAt command "row")) command
    return .update {
      context
      id := textAt command "row"
      expected := numberAt command "expected_revision"
      action := textAt command "action"
      state := rowStateAt (textAt command "state")
      resolved
      entry := (member command "entry").map entryFromValue
      reason := wordAt command "reason"
      attempt }
  | "admit" => do
    let context ← contextAt load command
    let payload ← load .entryRevision (field command "entry")
    let receipt ← load .admissionReceipt (field command "receipt")
    let row := (member command "row").map fun row =>
      (textAt row "id", numberAt row "expected_revision")
    let attempt ← attemptAt load context.actor.caller (row.map Prod.fst) command
    return .admit {
      context
      entry := ⟨⟨textAt payload "id", numberAt payload "revision"⟩, payload⟩
      expected := numberAt command "expected_revision"
      receipt
      row
      attempt }
  | "issue-reference" => do
    let receipt ← load .deliveryReceipt (field command "receipt")
    return .issue (textAt command "caller_id") receipt
  | "semantic-failure" => do
    let context ← contextAt load command
    return .semanticFailure {
      context
      route := textAt command "route"
      status := numberAt command "status"
      outcome := textAt command "outcome"
      basis := basisAt state command }
  | "provision" =>
    let record := field command "record"
    .ok (.provision (textAt command "caller_id")
      (recordAt ((kindOfName (textAt record "kind")).getD .challenge) record))
  | _ => .ok (.noop (textAt command "caller_id"))

end Reading

/-- What a reference leads to among these objects: a record's payload, or what is wrong with it. -/
def Loads (hash : Hash) (objects : ObjectObservations) (kind : Kind) (reference : Value)
    (result : Except DecisionError Value) : Prop :=
  let reference := ObjectRef.record (recordAt kind reference)
  ∃ read, ObjectRead hash reference (objects (objectKey reference)) read ∧
    match read with
    | .ok (.record _ payload) => result = .ok payload
    | .ok (.blob _) => False
    | .error error => result = .error (.object error)

/-- What a command that was taken on comes to stand for at its turn. -/
inductive Reads (hash : Hash) (objects : ObjectObservations) (address : AddressMap) (state : State)
    (command : Value) : Except DecisionError Command → Prop
  | unlike {schema : Schema} : commandSchema command = some schema → ¬ Denotes schema command →
      Reads hash objects address state command (.error (.semantic .invalid))
  | read {schema : Schema} {load : Kind → Value → Except DecisionError Value} :
      commandSchema command = some schema → Denotes schema command →
      (∀ kind reference, Loads hash objects kind reference (load kind reference)) →
      Reads hash objects address state command (commandAt hash load address state command)

/-! ## The candidates for its ids (D06, E-A26) -/

/-- What the ids of a command leave of the candidates. -/
inductive Takes (state : State) (command : Command) (tape : List Entropy) : List Entropy → Prop
  | none : needsRow state command = false → needsAnswer command = false →
      Takes state command tape tape
  | one {id : Except AllocationError String} {rest : List Entropy} :
      needsRow state command ≠ needsAnswer command →
      Allocate (allocatedIds state) 8 tape id rest → Takes state command tape rest
  | first {error : AllocationError} {rest : List Entropy} : needsRow state command = true →
      needsAnswer command = true → Allocate (allocatedIds state) 8 tape (.error error) rest →
      Takes state command tape rest
  | both {row : String} {answer : Except AllocationError String} {middle rest : List Entropy} :
      needsRow state command = true → needsAnswer command = true →
      Allocate (allocatedIds state) 8 tape (.ok row) middle →
      Allocate (row :: allocatedIds state) 8 middle answer rest → Takes state command tape rest

/-- None is drawn for a command that is refused before it needs one (C00d's order). -/
inductive Uses (now : Nat) (state : State) (command : Command) (tape : List Entropy) :
    List Entropy → Prop
  | none {error : Error} : Fails structuralPolicy state command ⟨now, tape⟩ error →
      errorRank error < errorRank .entropyUnavailable → Uses now state command tape tape
  | drawn {rest : List Entropy} : (∀ error, Fails structuralPolicy state command ⟨now, tape⟩ error →
      errorRank .entropyUnavailable ≤ errorRank error) → Takes state command tape rest →
      Uses now state command tape rest

/-- The calls for random bytes that a run begins with: every id of its commands comes from these. -/
def draws (calls : List (Call × Reply)) : List (Call × Reply) :=
  calls.takeWhile fun call => match call.1 with | .random _ => true | _ => false

/-- What they bring (S16): sixteen bytes each, in as many calls as a kernel gives them (`got` so
far), written as 32 digits. A call that a signal has ended is made again, up to 64 times in a row
(`tries`); no byte, another error or one signal more ends the draw without a candidate. The next one
starts afresh. -/
inductive Drew : Nat → Bytes → List (Call × Reply) → List Entropy → Prop
  | nothing : Drew 0 [] [] []
  | part {tries : Nat} {got bytes : Bytes} {calls : List (Call × Reply)} {tape : List Entropy} :
      bytes ≠ [] → got.length + bytes.length < 16 → Drew 0 (got ++ bytes) calls tape →
      Drew tries got ((.random (16 - got.length), .bytes bytes) :: calls) tape
  | whole {tries : Nat} {got bytes : Bytes} {calls : List (Call × Reply)} {tape : List Entropy} :
      got.length + bytes.length = 16 → Drew 0 [] calls tape →
      Drew tries got ((.random (16 - got.length), .bytes bytes) :: calls)
        (.candidate (String.ofList (FvapiSpec.Hash.hexChars (got ++ bytes))) :: tape)
  | again {tries : Nat} {got : Bytes} {calls : List (Call × Reply)} {tape : List Entropy} :
      tries < 64 → Drew (tries + 1) got calls tape →
      Drew tries got ((.random (16 - got.length), .errno 4) :: calls) tape
  | lost {tries : Nat} {got : Bytes} {reply : Reply} {calls : List (Call × Reply)}
      {tape : List Entropy} : (reply = .bytes [] ∨ (∃ code, code ≠ 4 ∧ reply = .errno code) ∨
        tries = 64 ∧ reply = .errno 4) → Drew 0 [] calls tape →
      Drew tries got ((.random (16 - got.length), reply) :: calls) (.unavailable :: tape)

/-! ## One run (C21) -/

/-- What a turn that takes `before` to `after` may put on record: every fact of `after` at its
place, the content that an audit of its own names; where it revises a row, attempts of that row, and
segments + history nodes, these held to their kind alone: the row's list of attempts is kept in such
records, `Representation` says which of them a root has. -/
inductive Brings (hash : Hash) (address : AddressMap) (before after : State) : ObjectKey → Prop
  | fact {logical : LogicalRef} : logical ∈ logicalRefs after →
      Brings hash address before after (objectKey (.record (address logical)))
  | content {audit : Audit} {bytes : Bytes} : audit ∈ after.audits.drop before.audits.length →
      RecordEncoding .requestContent audit.context.content bytes →
      Brings hash address before after ⟨.record, hash bytes⟩
  | attempt {row : Row} {attempt : Attempt} {bytes : Bytes} :
      row ∈ after.revisions.drop before.revisions.length → attempt ∈ row.attempts →
      RecordEncoding .rowAttempt (attemptValue row.caller row.id attempt) bytes →
      Brings hash address before after ⟨.record, hash bytes⟩
  | listed {row : Row} {kind : Kind} {payload : Value} {bytes : Bytes} :
      row ∈ after.revisions.drop before.revisions.length → kind = .segment ∨ kind = .historyNode →
      RecordEncoding kind payload bytes → Brings hash address before after ⟨.record, hash bytes⟩

/-- These objects + such records: where something was, it is still the same; what is new has the
name of its bytes. So a turn that adds no fact adds no object: all facts before it are at hand. -/
def Adds (hash : Hash) (address : AddressMap) (before after : State)
    (objects more : ObjectObservations) : Prop :=
  ∀ key, more key = objects key ∨ objects key = .missing ∧ Brings hash address before after key ∧
    ∃ bytes, more key = .bytes bytes ∧ hash bytes = key.digest

/-- One command's turn: `before`, `objects`, `tape` = the state, the objects + the candidates that
the commands before it left; the indices = the candidates + the objects that it leaves, its outcome.
`address` = where each fact of the state that the run comes to is on record. -/
inductive Turn (hash : Hash) (now : Nat) (address : AddressMap) (before : State)
    (objects : ObjectObservations) (value : Value) (tape : List Entropy) :
    List Entropy → ObjectObservations → Except DecisionError Effect → Prop
  /-- It stands for no command. -/
  | unread {error : DecisionError} : Reads hash objects address before value (.error error) →
      Turn hash now address before objects value tape tape objects (.error error)
  /-- The reviewed decision refuses it: the transition, or the records that it names + those made
  for it (`trial` at `places`), which go with it. That these are never at fault where the command is
  not = a proof of its own (U19P), tested until then. -/
  | refused {command : Command} {error : DecisionError} {places : AddressMap} {next : State}
      {trial : ObjectObservations} {reads : List ObjectKey} {rest : List Entropy} :
      Reads hash objects address before value (.ok command) →
      (next = before ∨
        ∃ result, Apply structuralPolicy before command ⟨now, tape⟩ next (.ok result)) →
      Adds hash places before next objects trial →
      (∀ logical ∈ logicalRefs before, places logical = address logical) →
      PublicDecision structuralPolicy hash ⟨before, command, ⟨now, tape⟩, places, trial⟩
        (.error error) reads → Uses now before command tape rest →
      Turn hash now address before objects value tape rest objects (.error error)
  /-- It adds something that no record can be made of: too long for a reference, no payload of its
  kind, or its key names other bytes already. The same is open here. -/
  | unmade {command : Command} {next : State} {result : Result} {stage : CorruptStage}
      {rest : List Entropy} : Reads hash objects address before value (.ok command) →
      Apply structuralPolicy before command ⟨now, tape⟩ next (.ok result) → next ≠ before →
      stage ∈ [.reference, .genericEnvelope, .payload, .graph] →
      Uses now before command tape rest →
      Turn hash now address before objects value tape rest objects
        (.error (.object (.corrupt stage)))
  /-- It passes: the effect + the records of all that it adds (`ConstructionValid`). -/
  | done {command : Command} {effect : Effect} {more : ObjectObservations} {reads : List ObjectKey}
      {rest : List Entropy} : Reads hash objects address before value (.ok command) →
      Adds hash address before effect.state objects more →
      PublicDecision structuralPolicy hash ⟨before, command, ⟨now, tape⟩, address, more⟩
        (.ok effect) reads → Uses now before command tape rest →
      Turn hash now address before objects value tape rest more (.ok effect)

/-- What an effect leaves for its answer to tell: its result, the counters behind it. -/
structure Outcome where
  result : Result
  counters : Counters

/-- One command after the other, each over what the one before it left; one that is refused changes
nothing. `more` = the candidates left over. -/
inductive Serves (hash : Hash) (now : Nat) (address : AddressMap) (more : List Entropy) :
    State → ObjectObservations → List Value → List Entropy → State →
      List (Except DecisionError Outcome) → Prop
  | nil {state : State} {objects : ObjectObservations} :
      Serves hash now address more state objects [] more state []
  | refused {state final : State} {objects : ObjectObservations} {command : Value}
      {commands : List Value} {tape rest : List Entropy} {error : DecisionError}
      {outcomes : List (Except DecisionError Outcome)} :
      Turn hash now address state objects command tape rest objects (.error error) →
      Serves hash now address more state objects commands rest final outcomes →
      Serves hash now address more state objects (command :: commands) tape final
        (.error error :: outcomes)
  | done {state final : State} {objects next : ObjectObservations} {command : Value}
      {commands : List Value} {tape rest : List Entropy} {effect : Effect}
      {outcomes : List (Except DecisionError Outcome)} :
      Turn hash now address state objects command tape rest next (.ok effect) →
      Serves hash now address more effect.state next commands rest final outcomes →
      Serves hash now address more state objects (command :: commands) tape final
        (.ok ⟨effect.result, effect.state.counters⟩ :: outcomes)

/-- What the commands of one run have changed makes one generation. There is a number for it: a
store has no more generations than operations, an operation past the last number is refused. -/
inductive Settles (hash : Hash) (now : Nat) (address : AddressMap) (more : List Entropy)
    (before : State) (objects : ObjectObservations) (commands : List Value) (tape : List Entropy) :
    State → List (Except DecisionError Outcome) → Prop
  | same {next : State} {outcomes : List (Except DecisionError Outcome)} :
      Serves hash now address more before objects commands tape next outcomes →
      next.counters.operation = before.counters.operation →
      Settles hash now address more before objects commands tape before outcomes
  | commits {next : State} {outcomes : List (Except DecisionError Outcome)} :
      Serves hash now address more before objects commands tape next outcomes →
      before.counters.operation < next.counters.operation →
      Settles hash now address more before objects commands tape
        { next with generation := before.generation + 1 } outcomes

/-! ## The answers (V04b, V04c) -/

def corruptName : CorruptStage → String
  | .reference => "reference" | .node => "node" | .length => "length" | .digest => "digest"
  | .genericEnvelope => "generic_envelope" | .expectedKind => "expected_kind"
  | .payload => "payload" | .graph => "graph" | .current => "current"

def semanticValue : Error → Value
  | .overflow field => jsonObject [("tag", .str "overflow"), ("field", .str field)]
  | .invalid => jsonObject [("tag", .str "invalid")]
  | .callerReference => jsonObject [("tag", .str "caller_reference")]
  | .staleBasis => jsonObject [("tag", .str "stale_basis")]
  | .missingEntry => jsonObject [("tag", .str "missing_entry")]
  | .missingRow => jsonObject [("tag", .str "missing_row")]
  | .revisionConflict => jsonObject [("tag", .str "revision_conflict")]
  | .duplicate => jsonObject [("tag", .str "duplicate")]
  | .idempotencyMismatch => jsonObject [("tag", .str "idempotency_mismatch")]
  | .ownerRejected => jsonObject [("tag", .str "owner_rejected")]
  | .entropyUnavailable => jsonObject [("tag", .str "entropy_unavailable")]
  | .collisionExhausted => jsonObject [("tag", .str "collision_exhausted")]

def readValue : ReadError → Value
  | .corrupt stage => jsonObject [("tag", .str "corrupt"), ("stage", .str (corruptName stage))]
  | .unsupported declaration => jsonObject [("tag", .str "unsupported"), ("declaration",
      match declaration with
      | .format value => jsonObject [("class", .str "format"), ("value", .str value)]
      | .kind value => jsonObject [("class", .str "kind"), ("value", .str value)]
      | .version value => jsonObject [("class", .str "version"), ("value", .int value)]
      | .feature value => jsonObject [("class", .str "feature"), ("value", .str value)])]
  | .io operation errno secondary => jsonObject ([("tag", .str "io"),
      ("operation", .str operation), ("cause", .str "errno"), ("errno", .int errno)] ++
      optionalValue "secondary" (fun error => jsonObject [("operation", .str error.1),
        ("errno", .int error.2)]) secondary)

def errorValue : DecisionError → Value
  | .semantic error => semanticValue error
  | .object error => readValue error

section Answers

variable (address : AddressMap) (world : World)

/-- A row + an answer are shown by their records, reference + payload. -/
def RowShown (row : Row) (value : Value) : Prop :=
  recordSnapshot address world (.row row.caller row.id row.revision) value

inductive ResultShown (counters : Counters) : Result → Value → Prop
  | created {row : Row} {shown : Value} : RowShown address world row shown →
      ResultShown counters (.created row) (jsonObject [("tag", .str "created"), ("row", shown)])
  | replay {row : Row} {shown : Value} : RowShown address world row shown →
      ResultShown counters (.replay row) (jsonObject [("tag", .str "replay"), ("row", shown)])
  | answer {answer : Answer} {shown : Value} :
      recordSnapshot address world (.answer answer.caller answer.id) shown →
      ResultShown counters (.answer answer none)
        (jsonObject [("tag", .str "answer"), ("answer", shown)])
  | miss {answer : Answer} {row : Row} {shown shownRow : Value} :
      recordSnapshot address world (.answer answer.caller answer.id) shown →
      RowShown address world row shownRow → ResultShown counters (.answer answer (some row))
        (jsonObject [("tag", .str "answer"), ("answer", shown), ("row", shownRow)])
  | updated {row : Row} {shown : Value} : RowShown address world row shown →
      ResultShown counters (.updated row) (jsonObject [("tag", .str "updated"), ("row", shown)])
  | admitted {entry : EntryId} : ResultShown counters (.admitted entry none)
      (jsonObject [("tag", .str "admitted"), ("entry", entryValue entry),
        ("admission", refValue (address (.admission entry)))])
  | resolved {entry : EntryId} {row : Row} {shown : Value} : RowShown address world row shown →
      ResultShown counters (.admitted entry (some row))
        (jsonObject [("tag", .str "admitted"), ("entry", entryValue entry),
          ("admission", refValue (address (.admission entry))), ("row", shown)])
  | issued : ResultShown counters .issued (jsonObject [("tag", .str "issued"),
      ("receipt", refValue (address (.delivery counters.operation)))])
  | failure {status : Nat} {outcome : String} :
      ResultShown counters (.recordedFailure status outcome)
        (jsonObject [("tag", .str "recorded_failure"), ("status", .int status),
          ("outcome", .str outcome), ("audit", refValue (address (.audit counters.request)))])
  | provisioned {reference : AnyRecordRef} : ResultShown counters (.provisioned reference)
      (jsonObject [("tag", .str "provisioned"), ("record", refValue reference)])
  | noop : ResultShown counters .noop (jsonObject [("tag", .str "noop")])

/-- What a command's submitter is told, by the records of the root that now stands. -/
inductive Tells : Except DecisionError Outcome → Value → Prop
  | error {error : DecisionError} : Tells (.error error) (jsonObject [("error", errorValue error)])
  | result {outcome : Outcome} {value : Value} :
      ResultShown address world outcome.counters outcome.result value →
      Tells (.ok outcome) (jsonObject [("result", value)])

end Answers

/-- What it is told where the run has failed: its own error, or that the store has stopped. -/
def halted (status : String) : Except DecisionError Outcome → Value
  | .error error => jsonObject [("error", errorValue error)]
  | .ok _ => jsonObject [("error", jsonObject [("tag", .str "stopped"), ("status", .str status)])]

/-! ## A session + its runs -/

section Sessions

open FvapiSpec.Store.Formats
open FvapiSpec.StoreModel (toState toAddress toBytes)
open Fvapi.Store (Held)
open Fvapi.Store.Session (SessionOf)

/-- The commands that wait, by their tickets, the first one first. -/
def waits (session : SessionOf Held) : List (String × Value) :=
  session.state.queue.waiting.map fun ticket => (ticket.id, ticket.command)

/-- The objects at hand: the store's + those that came with these commands. -/
def atHand (session : SessionOf Held) : ObjectObservations :=
  fun key => Convert.source (session.state.staged.observe (Convert.keyBack key))

/-- The time that a run goes by. -/
def timeOf (session : SessionOf Held) : Nat := (session.state.config.map (·.clock)).getD 0

/-- A source as the store keeps it. -/
def kept (hash : Fvapi.Store.Hash) : Fvapi.Store.Session.Source →
    Fvapi.Store.ObjectKey × Fvapi.Store.Bytes
  | .blob bytes => (⟨.blob, hash bytes⟩, bytes)
  | .record _ bytes => (⟨.record, hash bytes⟩, bytes)

/-- What a command + the records that came with it refer to. -/
def Names (command : Value) (objects : List (Fvapi.Store.ObjectKey × Fvapi.Store.Bytes))
    (reference : ObjectRef) : Prop :=
  reference ∈ references command ∨ ∃ object ∈ objects, object.1.space = .record ∧
    ∃ kind payload, RecordEncoding kind payload (toBytes object.2) ∧
      reference ∈ payloadEdges kind payload

/-- That this command finds such an object rests on no other command that waits: it came with it;
the store has it, as a record of none of the four kinds that a later root writes anew; or it is the
audit that a row's update is about to put on record itself (C05), whose bytes the command alone
fixes. -/
def Secured (hash : Fvapi.Store.Hash) (session : SessionOf Held) (command : Value)
    (objects : List (Fvapi.Store.ObjectKey × Fvapi.Store.Bytes)) (reference : ObjectRef) : Prop :=
  (∃ object ∈ objects, object.1 = Convert.keyBack (objectKey reference)) ∨
  (∃ sealed, session.state.root = some sealed ∧ Reachable (Convert.world sealed.data.world)
      [Convert.object (.record sealed.reference)] reference ∧
    ∀ record, reference = .record record →
      record.kind ∉ [.historyNode, .indexChunk, .indexCheckpoint, .generation]) ∨
  textAt command "type" = "row-update" ∧ ∀ state content, reference =
    .record (updateAudit (Convert.hash hash) state
      ⟨actorAt (field (field command "context") "actor"),
        numberAt (field command "context") "received_ms", content⟩ command)

/-- What a run has made of these commands by the calls that it has heard: the reviewed run
(`Settles`) over the state that readers see, on the candidates that its first calls drew. All of
these are used up, none was missed: the outcome is the same whatever `more` there is. `address` =
where each fact of the state that it comes to is on record. -/
def Made (hash : Fvapi.Store.Hash) (session : SessionOf Held) (heard : List (Call × Reply))
    (commands : List Value) (address : AddressMap) (state : State)
    (outcomes : List (Except DecisionError Outcome)) : Prop :=
  ∃ (sealed : Fvapi.Store.SealedRoot) (tape : List Entropy),
    session.state.root = some sealed ∧ Drew 0 [] (draws heard.reverse) tape ∧
    (∀ logical ∈ logicalRefs (toState sealed.state),
      address logical = toAddress sealed.data.address logical) ∧
    ∀ more, EntropyValid more →
      Settles (Convert.hash hash) (timeOf session) address more (toState sealed.state)
        (atHand session) commands (tape ++ more) state outcomes

/-- The tickets that the store lets into its next run (E-A40, E-A60). That these are as many of the
longest-waiting as its limits hold = U19P. -/
def admitted (session : SessionOf Held) : List Fvapi.Store.PendingTicket :=
  match session.state.config, session.state.root with
  | some config, some root => Fvapi.Store.drainSelection config.limits root
      session.state.staged.objectCount session.state.queue
  | _, _ => []

end Sessions

end FvapiSpec.StoreServe
