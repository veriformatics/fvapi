import Fvapi.Store.Model
import Fvapi.Store.Allocation
import Fvapi.Store.Page
import Fvapi.Store.Snapshot
import FvapiRef.Store.Collections
import Fvapi.Store.History
import FvapiSpec.Store.Model
import FvapiSpec.Store.Surface
import FvapiRef.Store.History

/-! Exact constructor maps for the production/spec store boundary. -/
namespace FvapiSpec.StoreModel

/-- A history's chronological view, computable for this bridge alone: shipped modules never import
it (`tools/check-imports.sh`), so no runtime path reverses a history. -/
def chron {α : Type} (h : Fvapi.Store.Hist α) : List α := h.newest.reverse

@[simp] theorem chron_eq {α : Type} (h : Fvapi.Store.Hist α) : chron h = h.toList := rfl

def toKind : Fvapi.Store.Kind → FvapiSpec.Store.Kind
  | .entryRevision => .entryRevision
  | .rowOrigin => .rowOrigin
  | .rowRevision => .rowRevision
  | .rowAttempt => .rowAttempt
  | .requestContent => .requestContent
  | .requestRecord => .requestRecord
  | .answer => .answer
  | .verificationProfile => .verificationProfile
  | .challenge => .challenge
  | .evidence => .evidence
  | .admissionReceipt => .admissionReceipt
  | .deliveryReceipt => .deliveryReceipt
  | .segment => .segment
  | .historyNode => .historyNode
  | .indexChunk => .indexChunk
  | .indexCheckpoint => .indexCheckpoint
  | .generation => .generation

def fromKind : FvapiSpec.Store.Kind → Fvapi.Store.Kind
  | .entryRevision => .entryRevision
  | .rowOrigin => .rowOrigin
  | .rowRevision => .rowRevision
  | .rowAttempt => .rowAttempt
  | .requestContent => .requestContent
  | .requestRecord => .requestRecord
  | .answer => .answer
  | .verificationProfile => .verificationProfile
  | .challenge => .challenge
  | .evidence => .evidence
  | .admissionReceipt => .admissionReceipt
  | .deliveryReceipt => .deliveryReceipt
  | .segment => .segment
  | .historyNode => .historyNode
  | .indexChunk => .indexChunk
  | .indexCheckpoint => .indexCheckpoint
  | .generation => .generation

@[simp] theorem kindRoundTrip (value : Fvapi.Store.Kind) :
    fromKind (toKind value) = value := by
  cases value <;> simp [fromKind, toKind] <;> simp [Function.comp_def]

@[simp] theorem kindSpecRoundTrip (value : FvapiSpec.Store.Kind) :
    toKind (fromKind value) = value := by
  cases value <;> simp [toKind, fromKind] <;> simp [Function.comp_def]

def toRowState : Fvapi.Store.RowState → FvapiSpec.Store.RowState
  | .queued => .queued
  | .beingProved => .beingProved
  | .added => .added
  | .declined => .declined

def fromRowState : FvapiSpec.Store.RowState → Fvapi.Store.RowState
  | .queued => .queued
  | .beingProved => .beingProved
  | .added => .added
  | .declined => .declined

@[simp] theorem rowStateRoundTrip (value : Fvapi.Store.RowState) :
    fromRowState (toRowState value) = value := by
  cases value <;> simp [fromRowState, toRowState] <;> simp [Function.comp_def]

@[simp] theorem rowStateSpecRoundTrip (value : FvapiSpec.Store.RowState) :
    toRowState (fromRowState value) = value := by
  cases value <;> simp [toRowState, fromRowState] <;> simp [Function.comp_def]

def toOriginKind : Fvapi.Store.OriginKind → FvapiSpec.Store.OriginKind
  | .request => .request
  | .miss => .miss

def fromOriginKind : FvapiSpec.Store.OriginKind → Fvapi.Store.OriginKind
  | .request => .request
  | .miss => .miss

@[simp] theorem originKindRoundTrip (value : Fvapi.Store.OriginKind) :
    fromOriginKind (toOriginKind value) = value := by
  cases value <;> simp [fromOriginKind, toOriginKind] <;> simp [Function.comp_def]

@[simp] theorem originKindSpecRoundTrip (value : FvapiSpec.Store.OriginKind) :
    toOriginKind (fromOriginKind value) = value := by
  cases value <;> simp [toOriginKind, fromOriginKind] <;> simp [Function.comp_def]

def toAttemptState : Fvapi.Store.AttemptState → FvapiSpec.Store.AttemptState
  | .active => .active
  | .released => .released
  | .expired => .expired
  | .closed => .closed

def fromAttemptState : FvapiSpec.Store.AttemptState → Fvapi.Store.AttemptState
  | .active => .active
  | .released => .released
  | .expired => .expired
  | .closed => .closed

@[simp] theorem attemptStateRoundTrip (value : Fvapi.Store.AttemptState) :
    fromAttemptState (toAttemptState value) = value := by
  cases value <;> simp [fromAttemptState, toAttemptState] <;> simp [Function.comp_def]

@[simp] theorem attemptStateSpecRoundTrip (value : FvapiSpec.Store.AttemptState) :
    toAttemptState (fromAttemptState value) = value := by
  cases value <;> simp [toAttemptState, fromAttemptState] <;> simp [Function.comp_def]

def toAllocationError : Fvapi.Store.AllocationError → FvapiSpec.Store.AllocationError
  | .entropyUnavailable => .entropyUnavailable
  | .collisionExhausted => .collisionExhausted

def fromAllocationError : FvapiSpec.Store.AllocationError → Fvapi.Store.AllocationError
  | .entropyUnavailable => .entropyUnavailable
  | .collisionExhausted => .collisionExhausted

@[simp] theorem allocationErrorRoundTrip (value : Fvapi.Store.AllocationError) :
    fromAllocationError (toAllocationError value) = value := by
  cases value <;> simp [fromAllocationError, toAllocationError] <;> simp [Function.comp_def]

@[simp] theorem allocationErrorSpecRoundTrip (value : FvapiSpec.Store.AllocationError) :
    toAllocationError (fromAllocationError value) = value := by
  cases value <;> simp [toAllocationError, fromAllocationError] <;> simp [Function.comp_def]

def toDigest (value : Fvapi.Store.Digest) : FvapiSpec.Store.Digest := {
  hex := value.hex
}

def fromDigest (value : FvapiSpec.Store.Digest) : Fvapi.Store.Digest := {
  hex := value.hex
}

@[simp] theorem digestRoundTrip (value : Fvapi.Store.Digest) :
    fromDigest (toDigest value) = value := by
  cases value <;> simp [fromDigest, toDigest] <;> simp [Function.comp_def]

@[simp] theorem digestSpecRoundTrip (value : FvapiSpec.Store.Digest) :
    toDigest (fromDigest value) = value := by
  cases value <;> simp [toDigest, fromDigest] <;> simp [Function.comp_def]

def toBlobRef (value : Fvapi.Store.BlobRef) : FvapiSpec.Store.BlobRef := {
  digest := toDigest value.digest
  bytes := value.bytes
}

def fromBlobRef (value : FvapiSpec.Store.BlobRef) : Fvapi.Store.BlobRef := {
  digest := fromDigest value.digest
  bytes := value.bytes
}

@[simp] theorem blobRefRoundTrip (value : Fvapi.Store.BlobRef) :
    fromBlobRef (toBlobRef value) = value := by
  cases value <;> simp [fromBlobRef, toBlobRef] <;> simp [Function.comp_def]

@[simp] theorem blobRefSpecRoundTrip (value : FvapiSpec.Store.BlobRef) :
    toBlobRef (fromBlobRef value) = value := by
  cases value <;> simp [toBlobRef, fromBlobRef] <;> simp [Function.comp_def]

def toAnyRecordRef (value : Fvapi.Store.AnyRecordRef) : FvapiSpec.Store.AnyRecordRef := {
  kind := toKind value.kind
  digest := toDigest value.digest
  bytes := value.bytes
}

def fromAnyRecordRef (value : FvapiSpec.Store.AnyRecordRef) : Fvapi.Store.AnyRecordRef := {
  kind := fromKind value.kind
  digest := fromDigest value.digest
  bytes := value.bytes
}

@[simp] theorem anyRecordRefRoundTrip (value : Fvapi.Store.AnyRecordRef) :
    fromAnyRecordRef (toAnyRecordRef value) = value := by
  cases value <;> simp [fromAnyRecordRef, toAnyRecordRef] <;> simp [Function.comp_def]

@[simp] theorem anyRecordRefSpecRoundTrip (value : FvapiSpec.Store.AnyRecordRef) :
    toAnyRecordRef (fromAnyRecordRef value) = value := by
  cases value <;> simp [toAnyRecordRef, fromAnyRecordRef] <;> simp [Function.comp_def]

def toEntryId (value : Fvapi.Store.EntryId) : FvapiSpec.Store.EntryId := {
  id := value.id
  revision := value.revision
}

def fromEntryId (value : FvapiSpec.Store.EntryId) : Fvapi.Store.EntryId := {
  id := value.id
  revision := value.revision
}

@[simp] theorem entryIdRoundTrip (value : Fvapi.Store.EntryId) :
    fromEntryId (toEntryId value) = value := by
  cases value <;> simp [fromEntryId, toEntryId] <;> simp [Function.comp_def]

@[simp] theorem entryIdSpecRoundTrip (value : FvapiSpec.Store.EntryId) :
    toEntryId (fromEntryId value) = value := by
  cases value <;> simp [toEntryId, fromEntryId] <;> simp [Function.comp_def]

def toKeys (value : Fvapi.Store.Keys) : FvapiSpec.Store.Keys := {
  spec := value.spec
  artifact := value.artifact
  statement := value.statement
}

def fromKeys (value : FvapiSpec.Store.Keys) : Fvapi.Store.Keys := {
  spec := value.spec
  artifact := value.artifact
  statement := value.statement
}

@[simp] theorem keysRoundTrip (value : Fvapi.Store.Keys) :
    fromKeys (toKeys value) = value := by
  cases value <;> simp [fromKeys, toKeys] <;> simp [Function.comp_def]

@[simp] theorem keysSpecRoundTrip (value : FvapiSpec.Store.Keys) :
    toKeys (fromKeys value) = value := by
  cases value <;> simp [toKeys, fromKeys] <;> simp [Function.comp_def]

def toIntent (value : Fvapi.Store.Intent) : FvapiSpec.Store.Intent := {
  statement := value.statement
  artifact := value.artifact
  note := value.note
}

def fromIntent (value : FvapiSpec.Store.Intent) : Fvapi.Store.Intent := {
  statement := value.statement
  artifact := value.artifact
  note := value.note
}

@[simp] theorem intentRoundTrip (value : Fvapi.Store.Intent) :
    fromIntent (toIntent value) = value := by
  cases value <;> simp [fromIntent, toIntent] <;> simp [Function.comp_def]

@[simp] theorem intentSpecRoundTrip (value : FvapiSpec.Store.Intent) :
    toIntent (fromIntent value) = value := by
  cases value <;> simp [toIntent, fromIntent] <;> simp [Function.comp_def]

def toActor (value : Fvapi.Store.Actor) : FvapiSpec.Store.Actor := {
  caller := value.caller
  principal := value.principal
  credential := value.credential
  scope := toBlobRef value.scope
  policy := toBlobRef value.policy
}

def fromActor (value : FvapiSpec.Store.Actor) : Fvapi.Store.Actor := {
  caller := value.caller
  principal := value.principal
  credential := value.credential
  scope := fromBlobRef value.scope
  policy := fromBlobRef value.policy
}

@[simp] theorem actorRoundTrip (value : Fvapi.Store.Actor) :
    fromActor (toActor value) = value := by
  cases value <;> simp [fromActor, toActor] <;> simp [Function.comp_def]

@[simp] theorem actorSpecRoundTrip (value : FvapiSpec.Store.Actor) :
    toActor (fromActor value) = value := by
  cases value <;> simp [toActor, fromActor] <;> simp [Function.comp_def]

def toContext (value : Fvapi.Store.Context) : FvapiSpec.Store.Context := {
  actor := toActor value.actor
  received := value.received
  content := value.content
}

def fromContext (value : FvapiSpec.Store.Context) : Fvapi.Store.Context := {
  actor := fromActor value.actor
  received := value.received
  content := value.content
}

@[simp] theorem contextRoundTrip (value : Fvapi.Store.Context) :
    fromContext (toContext value) = value := by
  cases value <;> simp [fromContext, toContext] <;> simp [Function.comp_def]

@[simp] theorem contextSpecRoundTrip (value : FvapiSpec.Store.Context) :
    toContext (fromContext value) = value := by
  cases value <;> simp [toContext, fromContext] <;> simp [Function.comp_def]

def toOrigin (value : Fvapi.Store.Origin) : FvapiSpec.Store.Origin := {
  caller := value.caller
  id := value.id
  kind := toOriginKind value.kind
  keys := toKeys value.keys
  intent := value.intent.map toIntent
  idempotency := value.idempotency
  created := value.created
  request := value.request
}

def fromOrigin (value : FvapiSpec.Store.Origin) : Fvapi.Store.Origin := {
  caller := value.caller
  id := value.id
  kind := fromOriginKind value.kind
  keys := fromKeys value.keys
  intent := value.intent.map fromIntent
  idempotency := value.idempotency
  created := value.created
  request := value.request
}

@[simp] theorem originRoundTrip (value : Fvapi.Store.Origin) :
    fromOrigin (toOrigin value) = value := by
  cases value <;> simp [fromOrigin, toOrigin] <;> simp [Function.comp_def]

@[simp] theorem originSpecRoundTrip (value : FvapiSpec.Store.Origin) :
    toOrigin (fromOrigin value) = value := by
  cases value <;> simp [toOrigin, fromOrigin] <;> simp [Function.comp_def]

def toAttempt (value : Fvapi.Store.Attempt) : FvapiSpec.Store.Attempt := {
  number := value.number
  version := value.version
  event := value.event
  state := toAttemptState value.state
  claimed := value.claimed
  expires := value.expires
  ended := value.ended
}

def fromAttempt (value : FvapiSpec.Store.Attempt) : Fvapi.Store.Attempt := {
  number := value.number
  version := value.version
  event := value.event
  state := fromAttemptState value.state
  claimed := value.claimed
  expires := value.expires
  ended := value.ended
}

@[simp] theorem attemptRoundTrip (value : Fvapi.Store.Attempt) :
    fromAttempt (toAttempt value) = value := by
  cases value <;> simp [fromAttempt, toAttempt] <;> simp [Function.comp_def]

@[simp] theorem attemptSpecRoundTrip (value : FvapiSpec.Store.Attempt) :
    toAttempt (fromAttempt value) = value := by
  cases value <;> simp [toAttempt, fromAttempt] <;> simp [Function.comp_def]

def toResolved (value : Fvapi.Store.Resolved) : FvapiSpec.Store.Resolved := {
  statement := value.statement
  request := value.request
}

def fromResolved (value : FvapiSpec.Store.Resolved) : Fvapi.Store.Resolved := {
  statement := value.statement
  request := value.request
}

@[simp] theorem resolvedRoundTrip (value : Fvapi.Store.Resolved) :
    fromResolved (toResolved value) = value := by
  cases value <;> simp [fromResolved, toResolved] <;> simp [Function.comp_def]

@[simp] theorem resolvedSpecRoundTrip (value : FvapiSpec.Store.Resolved) :
    toResolved (fromResolved value) = value := by
  cases value <;> simp [toResolved, fromResolved] <;> simp [Function.comp_def]

def toRow (value : Fvapi.Store.Row) : FvapiSpec.Store.Row := {
  caller := value.caller
  id := value.id
  revision := value.revision
  origin := toOrigin value.origin
  state := toRowState value.state
  count := value.count
  resolved := value.resolved.map toResolved
  attempts := (chron value.attempts).map toAttempt
  entry := value.entry.map toEntryId
  reason := value.reason
  seq := value.seq
  updated := value.updated
}

def fromRow (value : FvapiSpec.Store.Row) : Fvapi.Store.Row := {
  caller := value.caller
  id := value.id
  revision := value.revision
  origin := fromOrigin value.origin
  state := fromRowState value.state
  count := value.count
  resolved := value.resolved.map fromResolved
  attempts := Fvapi.Store.Hist.ofList (value.attempts.map fromAttempt)
  entry := value.entry.map fromEntryId
  reason := value.reason
  seq := value.seq
  updated := value.updated
}

@[simp] theorem rowRoundTrip (value : Fvapi.Store.Row) :
    fromRow (toRow value) = value := by
  cases value <;> simp [fromRow, toRow, chron, Fvapi.Store.Hist.ofList,
    Fvapi.Store.Hist.ext_iff'] <;> simp [Function.comp_def]

@[simp] theorem rowSpecRoundTrip (value : FvapiSpec.Store.Row) :
    toRow (fromRow value) = value := by
  cases value <;> simp [toRow, fromRow, chron, Fvapi.Store.Hist.ofList] <;>
    simp [Function.comp_def]

def toEntry (value : Fvapi.Store.Entry) : FvapiSpec.Store.Entry := {
  identity := toEntryId value.identity
  payload := value.payload
}

def fromEntry (value : FvapiSpec.Store.Entry) : Fvapi.Store.Entry := {
  identity := fromEntryId value.identity
  payload := value.payload
}

@[simp] theorem entryRoundTrip (value : Fvapi.Store.Entry) :
    fromEntry (toEntry value) = value := by
  cases value <;> simp [fromEntry, toEntry] <;> simp [Function.comp_def]

@[simp] theorem entrySpecRoundTrip (value : FvapiSpec.Store.Entry) :
    toEntry (fromEntry value) = value := by
  cases value <;> simp [toEntry, fromEntry] <;> simp [Function.comp_def]

def toAudit (value : Fvapi.Store.Audit) : FvapiSpec.Store.Audit := {
  ordinal := value.ordinal
  context := toContext value.context
  route := value.route
  status := value.status
  outcome := value.outcome
}

def fromAudit (value : FvapiSpec.Store.Audit) : Fvapi.Store.Audit := {
  ordinal := value.ordinal
  context := fromContext value.context
  route := value.route
  status := value.status
  outcome := value.outcome
}

@[simp] theorem auditRoundTrip (value : Fvapi.Store.Audit) :
    fromAudit (toAudit value) = value := by
  cases value <;> simp [fromAudit, toAudit] <;> simp [Function.comp_def]

@[simp] theorem auditSpecRoundTrip (value : FvapiSpec.Store.Audit) :
    toAudit (fromAudit value) = value := by
  cases value <;> simp [toAudit, fromAudit] <;> simp [Function.comp_def]

def toBasis (value : Fvapi.Store.Basis) : FvapiSpec.Store.Basis := {
  store := value.store
  generation := value.generation
  operation := value.operation
  decisionOperation := value.decisionOperation
  catalog := value.catalog
}

def fromBasis (value : FvapiSpec.Store.Basis) : Fvapi.Store.Basis := {
  store := value.store
  generation := value.generation
  operation := value.operation
  decisionOperation := value.decisionOperation
  catalog := value.catalog
}

@[simp] theorem basisRoundTrip (value : Fvapi.Store.Basis) :
    fromBasis (toBasis value) = value := by
  cases value <;> simp [fromBasis, toBasis] <;> simp [Function.comp_def]

@[simp] theorem basisSpecRoundTrip (value : FvapiSpec.Store.Basis) :
    toBasis (fromBasis value) = value := by
  cases value <;> simp [toBasis, fromBasis] <;> simp [Function.comp_def]

def toCounters (value : Fvapi.Store.Counters) : FvapiSpec.Store.Counters := {
  operation := value.operation
  request := value.request
  answer := value.answer
  change := value.change
  catalog := value.catalog
}

def fromCounters (value : FvapiSpec.Store.Counters) : Fvapi.Store.Counters := {
  operation := value.operation
  request := value.request
  answer := value.answer
  change := value.change
  catalog := value.catalog
}

@[simp] theorem countersRoundTrip (value : Fvapi.Store.Counters) :
    fromCounters (toCounters value) = value := by
  cases value <;> simp [fromCounters, toCounters] <;> simp [Function.comp_def]

@[simp] theorem countersSpecRoundTrip (value : FvapiSpec.Store.Counters) :
    toCounters (fromCounters value) = value := by
  cases value <;> simp [toCounters, fromCounters] <;> simp [Function.comp_def]

def toRecordRef {kind : Fvapi.Store.Kind} (value : Fvapi.Store.RecordRef kind) :
    FvapiSpec.Store.RecordRef (toKind kind) := ⟨toDigest value.digest, value.bytes⟩

def fromRecordRef {kind : FvapiSpec.Store.Kind} (value : FvapiSpec.Store.RecordRef kind) :
    Fvapi.Store.RecordRef (fromKind kind) := ⟨fromDigest value.digest, value.bytes⟩

theorem recordRefRoundTrip {kind : Fvapi.Store.Kind}
    (value : Fvapi.Store.RecordRef kind) : HEq (fromRecordRef (toRecordRef value)) value := by
  cases kind <;> cases value <;> rfl

theorem recordRefSpecRoundTrip {kind : FvapiSpec.Store.Kind}
    (value : FvapiSpec.Store.RecordRef kind) : HEq (toRecordRef (fromRecordRef value)) value := by
  cases kind <;> cases value <;> rfl

def toObjectRef : Fvapi.Store.ObjectRef → FvapiSpec.Store.ObjectRef
  | .blob ref => .blob (toBlobRef ref)
  | .record ref => .record (toAnyRecordRef ref)

def fromObjectRef : FvapiSpec.Store.ObjectRef → Fvapi.Store.ObjectRef
  | .blob ref => .blob (fromBlobRef ref)
  | .record ref => .record (fromAnyRecordRef ref)

@[simp] theorem objectRefRoundTrip (value : Fvapi.Store.ObjectRef) :
    fromObjectRef (toObjectRef value) = value := by
  cases value <;> simp [fromObjectRef, toObjectRef] <;> simp [Function.comp_def]

@[simp] theorem objectRefSpecRoundTrip (value : FvapiSpec.Store.ObjectRef) :
    toObjectRef (fromObjectRef value) = value := by
  cases value <;> simp [toObjectRef, fromObjectRef] <;> simp [Function.comp_def]

def toCheckVerification : Fvapi.Store.CheckVerification → FvapiSpec.Store.CheckVerification
  | .certificate ref => .certificate (toBlobRef ref)
  | .compiled => .compiled
  | .failed => .failed

def fromCheckVerification : FvapiSpec.Store.CheckVerification → Fvapi.Store.CheckVerification
  | .certificate ref => .certificate (fromBlobRef ref)
  | .compiled => .compiled
  | .failed => .failed

@[simp] theorem checkVerificationRoundTrip (value : Fvapi.Store.CheckVerification) :
    fromCheckVerification (toCheckVerification value) = value := by
  cases value <;> simp [fromCheckVerification, toCheckVerification] <;> simp [Function.comp_def]

@[simp] theorem checkVerificationSpecRoundTrip (value : FvapiSpec.Store.CheckVerification) :
    toCheckVerification (fromCheckVerification value) = value := by
  cases value <;> simp [toCheckVerification, fromCheckVerification] <;> simp [Function.comp_def]

def toAnswerResult : Fvapi.Store.AnswerResult → FvapiSpec.Store.AnswerResult
  | .lookup keys entry => .lookup (toKeys keys) (entry.map toEntryId)
  | .check entry spec input output accept full verification => .check (toEntryId entry) spec
    (toBlobRef input) (toBlobRef output) accept full (toCheckVerification verification)

def fromAnswerResult : FvapiSpec.Store.AnswerResult → Fvapi.Store.AnswerResult
  | .lookup keys entry => .lookup (fromKeys keys) (entry.map fromEntryId)
  | .check entry spec input output accept full verification => .check (fromEntryId entry) spec
    (fromBlobRef input) (fromBlobRef output) accept full (fromCheckVerification verification)

@[simp] theorem answerResultRoundTrip (value : Fvapi.Store.AnswerResult) :
    fromAnswerResult (toAnswerResult value) = value := by
  cases value <;> simp [fromAnswerResult, toAnswerResult] <;> simp [Function.comp_def]

@[simp] theorem answerResultSpecRoundTrip (value : FvapiSpec.Store.AnswerResult) :
    toAnswerResult (fromAnswerResult value) = value := by
  cases value <;> simp [toAnswerResult, fromAnswerResult] <;> simp [Function.comp_def]

def toAnswer (value : Fvapi.Store.Answer) : FvapiSpec.Store.Answer := {
  caller := value.caller
  id := value.id
  request := value.request
  atMs := value.atMs
  basis := toBasis value.basis
  result := toAnswerResult value.result
}

def fromAnswer (value : FvapiSpec.Store.Answer) : Fvapi.Store.Answer := {
  caller := value.caller
  id := value.id
  request := value.request
  atMs := value.atMs
  basis := fromBasis value.basis
  result := fromAnswerResult value.result
}

@[simp] theorem answerRoundTrip (value : Fvapi.Store.Answer) :
    fromAnswer (toAnswer value) = value := by
  cases value <;> simp [fromAnswer, toAnswer] <;> simp [Function.comp_def]

@[simp] theorem answerSpecRoundTrip (value : FvapiSpec.Store.Answer) :
    toAnswer (fromAnswer value) = value := by
  cases value <;> simp [toAnswer, fromAnswer] <;> simp [Function.comp_def]

def toLogicalRef : Fvapi.Store.LogicalRef → FvapiSpec.Store.LogicalRef
  | .entry identity => .entry (toEntryId identity)
  | .origin caller id => .origin caller id
  | .row caller id revision => .row caller id revision
  | .audit ordinal => .audit ordinal
  | .answer caller id => .answer caller id
  | .admission identity => .admission (toEntryId identity)
  | .delivery operation => .delivery operation
  | .descriptor ref => .descriptor (toAnyRecordRef ref)

def fromLogicalRef : FvapiSpec.Store.LogicalRef → Fvapi.Store.LogicalRef
  | .entry identity => .entry (fromEntryId identity)
  | .origin caller id => .origin caller id
  | .row caller id revision => .row caller id revision
  | .audit ordinal => .audit ordinal
  | .answer caller id => .answer caller id
  | .admission identity => .admission (fromEntryId identity)
  | .delivery operation => .delivery operation
  | .descriptor ref => .descriptor (fromAnyRecordRef ref)

@[simp] theorem logicalRefRoundTrip (value : Fvapi.Store.LogicalRef) :
    fromLogicalRef (toLogicalRef value) = value := by
  cases value <;> simp [fromLogicalRef, toLogicalRef] <;> simp [Function.comp_def]

@[simp] theorem logicalRefSpecRoundTrip (value : FvapiSpec.Store.LogicalRef) :
    toLogicalRef (fromLogicalRef value) = value := by
  cases value <;> simp [toLogicalRef, fromLogicalRef] <;> simp [Function.comp_def]

def toEvent (value : Fvapi.Store.Event) : FvapiSpec.Store.Event := {
  operation := value.operation
  generation := value.generation
  command := value.command
  caller := value.caller
  roots := value.roots.map toLogicalRef
}

def fromEvent (value : FvapiSpec.Store.Event) : Fvapi.Store.Event := {
  operation := value.operation
  generation := value.generation
  command := value.command
  caller := value.caller
  roots := value.roots.map fromLogicalRef
}

@[simp] theorem eventRoundTrip (value : Fvapi.Store.Event) :
    fromEvent (toEvent value) = value := by
  cases value <;> simp [fromEvent, toEvent] <;> simp [Function.comp_def]

@[simp] theorem eventSpecRoundTrip (value : FvapiSpec.Store.Event) :
    toEvent (fromEvent value) = value := by
  cases value <;> simp [toEvent, fromEvent] <;> simp [Function.comp_def]

def toState (value : Fvapi.Store.State) : FvapiSpec.Store.State := {
  store := value.store
  founder := value.founder
  generation := value.generation
  counters := toCounters value.counters
  entries := (chron value.entries).map toEntry
  origins := (chron value.origins).map toOrigin
  revisions := (chron value.revisions).map toRow
  audits := (chron value.audits).map toAudit
  answers := (chron value.answers).map toAnswer
  admissions := (chron value.admissions).map (fun pair => (toEntryId pair.1, pair.2))
  deliveries := chron value.deliveries
  descriptors := (chron value.descriptors).map toAnyRecordRef
  authority := (chron value.authority).map toEvent
}

def fromState (value : FvapiSpec.Store.State) : Fvapi.Store.State := {
  store := value.store
  founder := value.founder
  generation := value.generation
  counters := fromCounters value.counters
  entries := Fvapi.Store.Hist.ofList (value.entries.map fromEntry)
  origins := Fvapi.Store.Hist.ofList (value.origins.map fromOrigin)
  revisions := Fvapi.Store.Hist.ofList (value.revisions.map fromRow)
  audits := Fvapi.Store.Hist.ofList (value.audits.map fromAudit)
  answers := Fvapi.Store.Hist.ofList (value.answers.map fromAnswer)
  admissions := Fvapi.Store.Hist.ofList
    (value.admissions.map (fun pair => (fromEntryId pair.1, pair.2)))
  deliveries := Fvapi.Store.Hist.ofList value.deliveries
  descriptors := Fvapi.Store.Hist.ofList (value.descriptors.map fromAnyRecordRef)
  authority := Fvapi.Store.Hist.ofList (value.authority.map fromEvent)
}

@[simp] theorem stateRoundTrip (value : Fvapi.Store.State) :
    fromState (toState value) = value := by
  cases value <;> simp [fromState, toState, chron, Fvapi.Store.Hist.ofList,
    Fvapi.Store.Hist.ext_iff'] <;> simp [Function.comp_def]

@[simp] theorem stateSpecRoundTrip (value : FvapiSpec.Store.State) :
    toState (fromState value) = value := by
  cases value <;> simp [toState, fromState, chron, Fvapi.Store.Hist.ofList] <;>
    simp [Function.comp_def]

def toLookup (value : Fvapi.Store.Lookup) : FvapiSpec.Store.Lookup := {
  context := toContext value.context
  keys := toKeys value.keys
  basis := toBasis value.basis
  expectedCatalog := value.expectedCatalog
  selected := value.selected.map toEntryId
  issuance := value.issuance
}

def fromLookup (value : FvapiSpec.Store.Lookup) : Fvapi.Store.Lookup := {
  context := fromContext value.context
  keys := fromKeys value.keys
  basis := fromBasis value.basis
  expectedCatalog := value.expectedCatalog
  selected := value.selected.map fromEntryId
  issuance := value.issuance
}

@[simp] theorem lookupRoundTrip (value : Fvapi.Store.Lookup) :
    fromLookup (toLookup value) = value := by
  cases value <;> simp [fromLookup, toLookup] <;> simp [Function.comp_def]

@[simp] theorem lookupSpecRoundTrip (value : FvapiSpec.Store.Lookup) :
    toLookup (fromLookup value) = value := by
  cases value <;> simp [toLookup, fromLookup] <;> simp [Function.comp_def]

def toCheck (value : Fvapi.Store.Check) : FvapiSpec.Store.Check := {
  context := toContext value.context
  basis := toBasis value.basis
  expectedCatalog := value.expectedCatalog
  entry := toEntryId value.entry
  spec := value.spec
  input := toBlobRef value.input
  output := toBlobRef value.output
  accept := value.accept
  full := value.full
  verification := toCheckVerification value.verification
  issuance := value.issuance
}

def fromCheck (value : FvapiSpec.Store.Check) : Fvapi.Store.Check := {
  context := fromContext value.context
  basis := fromBasis value.basis
  expectedCatalog := value.expectedCatalog
  entry := fromEntryId value.entry
  spec := value.spec
  input := fromBlobRef value.input
  output := fromBlobRef value.output
  accept := value.accept
  full := value.full
  verification := fromCheckVerification value.verification
  issuance := value.issuance
}

@[simp] theorem checkRoundTrip (value : Fvapi.Store.Check) :
    fromCheck (toCheck value) = value := by
  cases value <;> simp [fromCheck, toCheck] <;> simp [Function.comp_def]

@[simp] theorem checkSpecRoundTrip (value : FvapiSpec.Store.Check) :
    toCheck (fromCheck value) = value := by
  cases value <;> simp [toCheck, fromCheck] <;> simp [Function.comp_def]

def toUpdate (value : Fvapi.Store.Update) : FvapiSpec.Store.Update := {
  context := toContext value.context
  id := value.id
  expected := value.expected
  action := value.action
  state := toRowState value.state
  resolved := value.resolved.map toResolved
  entry := value.entry.map toEntryId
  reason := value.reason
  attempt := value.attempt.map toAttempt
}

def fromUpdate (value : FvapiSpec.Store.Update) : Fvapi.Store.Update := {
  context := fromContext value.context
  id := value.id
  expected := value.expected
  action := value.action
  state := fromRowState value.state
  resolved := value.resolved.map fromResolved
  entry := value.entry.map fromEntryId
  reason := value.reason
  attempt := value.attempt.map fromAttempt
}

@[simp] theorem updateRoundTrip (value : Fvapi.Store.Update) :
    fromUpdate (toUpdate value) = value := by
  cases value <;> simp [fromUpdate, toUpdate] <;> simp [Function.comp_def]

@[simp] theorem updateSpecRoundTrip (value : FvapiSpec.Store.Update) :
    toUpdate (fromUpdate value) = value := by
  cases value <;> simp [toUpdate, fromUpdate] <;> simp [Function.comp_def]

def toAdmission (value : Fvapi.Store.Admission) : FvapiSpec.Store.Admission := {
  context := toContext value.context
  entry := toEntry value.entry
  expected := value.expected
  receipt := value.receipt
  row := value.row
  attempt := value.attempt.map toAttempt
}

def fromAdmission (value : FvapiSpec.Store.Admission) : Fvapi.Store.Admission := {
  context := fromContext value.context
  entry := fromEntry value.entry
  expected := value.expected
  receipt := value.receipt
  row := value.row
  attempt := value.attempt.map fromAttempt
}

@[simp] theorem admissionRoundTrip (value : Fvapi.Store.Admission) :
    fromAdmission (toAdmission value) = value := by
  cases value <;> simp [fromAdmission, toAdmission] <;> simp [Function.comp_def]

@[simp] theorem admissionSpecRoundTrip (value : FvapiSpec.Store.Admission) :
    toAdmission (fromAdmission value) = value := by
  cases value <;> simp [toAdmission, fromAdmission] <;> simp [Function.comp_def]

def toSemanticFailure (value : Fvapi.Store.SemanticFailure) : FvapiSpec.Store.SemanticFailure := {
  context := toContext value.context
  route := value.route
  status := value.status
  outcome := value.outcome
  basis := toBasis value.basis
}

def fromSemanticFailure (value : FvapiSpec.Store.SemanticFailure) : Fvapi.Store.SemanticFailure := {
  context := fromContext value.context
  route := value.route
  status := value.status
  outcome := value.outcome
  basis := fromBasis value.basis
}

@[simp] theorem semanticFailureRoundTrip (value : Fvapi.Store.SemanticFailure) :
    fromSemanticFailure (toSemanticFailure value) = value := by
  cases value <;> simp [fromSemanticFailure, toSemanticFailure] <;> simp [Function.comp_def]

@[simp] theorem semanticFailureSpecRoundTrip (value : FvapiSpec.Store.SemanticFailure) :
    toSemanticFailure (fromSemanticFailure value) = value := by
  cases value <;> simp [toSemanticFailure, fromSemanticFailure] <;> simp [Function.comp_def]

def toCommand : Fvapi.Store.Command → FvapiSpec.Store.Command
  | .request context intent key => .request (toContext context) (toIntent intent) key
  | .lookup request => .lookup (toLookup request)
  | .check request => .check (toCheck request)
  | .update request => .update (toUpdate request)
  | .admit request => .admit (toAdmission request)
  | .issue caller receipt => .issue caller receipt
  | .semanticFailure request => .semanticFailure (toSemanticFailure request)
  | .provision caller ref => .provision caller (toAnyRecordRef ref)
  | .noop caller => .noop caller

def fromCommand : FvapiSpec.Store.Command → Fvapi.Store.Command
  | .request context intent key => .request (fromContext context) (fromIntent intent) key
  | .lookup request => .lookup (fromLookup request)
  | .check request => .check (fromCheck request)
  | .update request => .update (fromUpdate request)
  | .admit request => .admit (fromAdmission request)
  | .issue caller receipt => .issue caller receipt
  | .semanticFailure request => .semanticFailure (fromSemanticFailure request)
  | .provision caller ref => .provision caller (fromAnyRecordRef ref)
  | .noop caller => .noop caller

@[simp] theorem commandRoundTrip (value : Fvapi.Store.Command) :
    fromCommand (toCommand value) = value := by
  cases value <;> simp [fromCommand, toCommand] <;> simp [Function.comp_def]

@[simp] theorem commandSpecRoundTrip (value : FvapiSpec.Store.Command) :
    toCommand (fromCommand value) = value := by
  cases value <;> simp [toCommand, fromCommand] <;> simp [Function.comp_def]

def toEntropy : Fvapi.Store.Entropy → FvapiSpec.Store.Entropy
  | .candidate value => .candidate value
  | .unavailable => .unavailable

def fromEntropy : FvapiSpec.Store.Entropy → Fvapi.Store.Entropy
  | .candidate value => .candidate value
  | .unavailable => .unavailable

@[simp] theorem entropyRoundTrip (value : Fvapi.Store.Entropy) :
    fromEntropy (toEntropy value) = value := by
  cases value <;> simp [fromEntropy, toEntropy] <;> simp [Function.comp_def]

@[simp] theorem entropySpecRoundTrip (value : FvapiSpec.Store.Entropy) :
    toEntropy (fromEntropy value) = value := by
  cases value <;> simp [toEntropy, fromEntropy] <;> simp [Function.comp_def]

def toFacts (value : Fvapi.Store.Facts) : FvapiSpec.Store.Facts := {
  now := value.now
  entropy := value.entropy.map toEntropy
}

def fromFacts (value : FvapiSpec.Store.Facts) : Fvapi.Store.Facts := {
  now := value.now
  entropy := value.entropy.map fromEntropy
}

@[simp] theorem factsRoundTrip (value : Fvapi.Store.Facts) :
    fromFacts (toFacts value) = value := by
  cases value <;> simp [fromFacts, toFacts] <;> simp [Function.comp_def]

@[simp] theorem factsSpecRoundTrip (value : FvapiSpec.Store.Facts) :
    toFacts (fromFacts value) = value := by
  cases value <;> simp [toFacts, fromFacts] <;> simp [Function.comp_def]

def toSelection (value : Fvapi.Store.Selection) : FvapiSpec.Store.Selection := {
  row := value.row
  answer := value.answer
  remaining := value.remaining.map toEntropy
}

def fromSelection (value : FvapiSpec.Store.Selection) : Fvapi.Store.Selection := {
  row := value.row
  answer := value.answer
  remaining := value.remaining.map fromEntropy
}

@[simp] theorem selectionRoundTrip (value : Fvapi.Store.Selection) :
    fromSelection (toSelection value) = value := by
  cases value <;> simp [fromSelection, toSelection] <;> simp [Function.comp_def]

@[simp] theorem selectionSpecRoundTrip (value : FvapiSpec.Store.Selection) :
    toSelection (fromSelection value) = value := by
  cases value <;> simp [toSelection, fromSelection] <;> simp [Function.comp_def]

def toError : Fvapi.Store.Error → FvapiSpec.Store.Error
  | .invalid => .invalid
  | .callerReference => .callerReference
  | .staleBasis => .staleBasis
  | .missingEntry => .missingEntry
  | .missingRow => .missingRow
  | .revisionConflict => .revisionConflict
  | .duplicate => .duplicate
  | .idempotencyMismatch => .idempotencyMismatch
  | .ownerRejected => .ownerRejected
  | .entropyUnavailable => .entropyUnavailable
  | .collisionExhausted => .collisionExhausted
  | .overflow field => .overflow field

def fromError : FvapiSpec.Store.Error → Fvapi.Store.Error
  | .invalid => .invalid
  | .callerReference => .callerReference
  | .staleBasis => .staleBasis
  | .missingEntry => .missingEntry
  | .missingRow => .missingRow
  | .revisionConflict => .revisionConflict
  | .duplicate => .duplicate
  | .idempotencyMismatch => .idempotencyMismatch
  | .ownerRejected => .ownerRejected
  | .entropyUnavailable => .entropyUnavailable
  | .collisionExhausted => .collisionExhausted
  | .overflow field => .overflow field

@[simp] theorem errorRoundTrip (value : Fvapi.Store.Error) :
    fromError (toError value) = value := by
  cases value <;> simp [fromError, toError] <;> simp [Function.comp_def]

@[simp] theorem errorSpecRoundTrip (value : FvapiSpec.Store.Error) :
    toError (fromError value) = value := by
  cases value <;> simp [toError, fromError] <;> simp [Function.comp_def]

def toResult : Fvapi.Store.Result → FvapiSpec.Store.Result
  | .created row => .created (toRow row)
  | .replay row => .replay (toRow row)
  | .answer answer row => .answer (toAnswer answer) (row.map toRow)
  | .updated row => .updated (toRow row)
  | .admitted entry row => .admitted (toEntryId entry) (row.map toRow)
  | .issued => .issued
  | .recordedFailure status outcome => .recordedFailure status outcome
  | .provisioned ref => .provisioned (toAnyRecordRef ref)
  | .noop => .noop

def fromResult : FvapiSpec.Store.Result → Fvapi.Store.Result
  | .created row => .created (fromRow row)
  | .replay row => .replay (fromRow row)
  | .answer answer row => .answer (fromAnswer answer) (row.map fromRow)
  | .updated row => .updated (fromRow row)
  | .admitted entry row => .admitted (fromEntryId entry) (row.map fromRow)
  | .issued => .issued
  | .recordedFailure status outcome => .recordedFailure status outcome
  | .provisioned ref => .provisioned (fromAnyRecordRef ref)
  | .noop => .noop

@[simp] theorem resultRoundTrip (value : Fvapi.Store.Result) :
    fromResult (toResult value) = value := by
  cases value <;> simp [fromResult, toResult] <;> simp [Function.comp_def]

@[simp] theorem resultSpecRoundTrip (value : FvapiSpec.Store.Result) :
    toResult (fromResult value) = value := by
  cases value <;> simp [toResult, fromResult] <;> simp [Function.comp_def]

def OwnerBridge (impl : Fvapi.Store.OwnerPolicy) (spec : FvapiSpec.Store.OwnerPolicy) : Prop :=
  (∀ state request, impl.lookup state request = true ↔
    spec.lookup (toState state) (toLookup request)) ∧
  (∀ state request, impl.check state request = true ↔
    spec.check (toState state) (toCheck request)) ∧
  (∀ state row request, impl.workflow state row request = true ↔
    spec.workflow (toState state) (toRow row) (toUpdate request)) ∧
  (∀ state request, impl.admission state request = true ↔
    spec.admission (toState state) (toAdmission request)) ∧
  (∀ state caller receipt, impl.issuance state caller receipt = true ↔
    spec.issuance (toState state) caller receipt) ∧
  (∀ state request, impl.semanticFailure state request = true ↔
    spec.semanticFailure (toState state) (toSemanticFailure request)) ∧
  ∀ state ref, impl.provision state ref = true ↔
    spec.provision (toState state) (toAnyRecordRef ref)

def counter (old amount : Nat) : Except FvapiSpec.Store.Error Nat :=
  match Fvapi.Store.counter old amount with
  | .ok value => .ok value
  | .error error => .error (toError error)

def allocation (used : List String) (budget : Nat) (input : List Fvapi.Store.Entropy) :
    Except FvapiSpec.Store.AllocationError String × List FvapiSpec.Store.Entropy :=
  let (result, remaining) := Fvapi.Store.allocate used budget input
  ((match result with
    | .ok value => .ok value
    | .error error => .error (toAllocationError error)), remaining.map toEntropy)

def toPage (value : Fvapi.Store.Page) : FvapiSpec.Store.Page :=
  ⟨value.items, value.next, value.total⟩

def fromPage (value : FvapiSpec.Store.Page) : Fvapi.Store.Page :=
  ⟨value.items, value.next, value.total⟩

@[simp] theorem pageRoundTrip (value : Fvapi.Store.Page) : fromPage (toPage value) = value := by
  cases value
  rfl

@[simp] theorem pageSpecRoundTrip (value : FvapiSpec.Store.Page) :
    toPage (fromPage value) = value := by
  cases value
  rfl

def page (collection : List Fvapi.Json.Value) (position limit budget : Nat)
    (encodedSize : List Fvapi.Json.Value → Bool → Nat) : FvapiSpec.Store.Page :=
  toPage (Fvapi.Store.page collection position limit budget encodedSize)

def toPurpose : Fvapi.Store.Purpose → FvapiSpec.Store.Purpose
  | .catalog => .catalog
  | .rows => .rows
  | .answers => .answers
  | .otherMatches => .otherMatches
  | .keyMatches => .keyMatches
  | .attempts => .attempts

def fromPurpose : FvapiSpec.Store.Purpose → Fvapi.Store.Purpose
  | .catalog => .catalog
  | .rows => .rows
  | .answers => .answers
  | .otherMatches => .otherMatches
  | .keyMatches => .keyMatches
  | .attempts => .attempts

@[simp] theorem purposeRoundTrip (value : Fvapi.Store.Purpose) :
    fromPurpose (toPurpose value) = value := by
  cases value <;> simp [fromPurpose, toPurpose] <;> simp [Function.comp_def]

@[simp] theorem purposeSpecRoundTrip (value : FvapiSpec.Store.Purpose) :
    toPurpose (fromPurpose value) = value := by
  cases value <;> simp [toPurpose, fromPurpose] <;> simp [Function.comp_def]

def toCursorResult : Fvapi.Store.CursorResult → FvapiSpec.Store.CursorResult
  | .valid position => .valid position
  | .invalid => .invalid

def fromCursorResult : FvapiSpec.Store.CursorResult → Fvapi.Store.CursorResult
  | .valid position => .valid position
  | .invalid => .invalid

@[simp] theorem cursorResultRoundTrip (value : Fvapi.Store.CursorResult) :
    fromCursorResult (toCursorResult value) = value := by
  cases value <;> simp [fromCursorResult, toCursorResult] <;> simp [Function.comp_def]

@[simp] theorem cursorResultSpecRoundTrip (value : FvapiSpec.Store.CursorResult) :
    toCursorResult (fromCursorResult value) = value := by
  cases value <;> simp [toCursorResult, fromCursorResult] <;> simp [Function.comp_def]

def toResource : Fvapi.Store.Resource → FvapiSpec.Store.Resource
  | .commands => .commands
  | .retainedBytes => .retainedBytes
  | .replyBytes => .replyBytes
  | .cursorHandles => .cursorHandles
  | .cursorBytes => .cursorBytes
  | .pinnedBytes => .pinnedBytes

def fromResource : FvapiSpec.Store.Resource → Fvapi.Store.Resource
  | .commands => .commands
  | .retainedBytes => .retainedBytes
  | .replyBytes => .replyBytes
  | .cursorHandles => .cursorHandles
  | .cursorBytes => .cursorBytes
  | .pinnedBytes => .pinnedBytes

@[simp] theorem resourceRoundTrip (value : Fvapi.Store.Resource) :
    fromResource (toResource value) = value := by
  cases value <;> simp [fromResource, toResource] <;> simp [Function.comp_def]

@[simp] theorem resourceSpecRoundTrip (value : FvapiSpec.Store.Resource) :
    toResource (fromResource value) = value := by
  cases value <;> simp [toResource, fromResource] <;> simp [Function.comp_def]

def toPinError : Fvapi.Store.PinError → FvapiSpec.Store.PinError
  | .invalid => .invalid
  | .closed => .closed
  | .missingEntry => .missingEntry
  | .missingRow => .missingRow
  | .overflow => .overflow
  | .entropyUnavailable => .entropyUnavailable
  | .collisionExhausted => .collisionExhausted
  | .busy resource => .busy (toResource resource)

def fromPinError : FvapiSpec.Store.PinError → Fvapi.Store.PinError
  | .invalid => .invalid
  | .closed => .closed
  | .missingEntry => .missingEntry
  | .missingRow => .missingRow
  | .overflow => .overflow
  | .entropyUnavailable => .entropyUnavailable
  | .collisionExhausted => .collisionExhausted
  | .busy resource => .busy (fromResource resource)

@[simp] theorem pinErrorRoundTrip (value : Fvapi.Store.PinError) :
    fromPinError (toPinError value) = value := by
  cases value <;> simp [fromPinError, toPinError] <;> simp [Function.comp_def]

@[simp] theorem pinErrorSpecRoundTrip (value : FvapiSpec.Store.PinError) :
    toPinError (fromPinError value) = value := by
  cases value <;> simp [toPinError, fromPinError] <;> simp [Function.comp_def]

def toLimits (value : Fvapi.Store.Limits) : FvapiSpec.Store.Limits := {
  queueCommands := value.queueCommands
  queueRetainedBytes := value.queueRetainedBytes
  queueReplyBytes := value.queueReplyBytes
  batchCommands := value.batchCommands
  batchRetainedBytes := value.batchRetainedBytes
  cursorHandles := value.cursorHandles
  cursorBytes := value.cursorBytes
  pinnedBytes := value.pinnedBytes
  replyBytes := value.replyBytes
  tailOperations := value.tailOperations
  tailBytes := value.tailBytes
  cursorLifetime := value.cursorLifetime
}

def fromLimits (value : FvapiSpec.Store.Limits) : Fvapi.Store.Limits := {
  queueCommands := value.queueCommands
  queueRetainedBytes := value.queueRetainedBytes
  queueReplyBytes := value.queueReplyBytes
  batchCommands := value.batchCommands
  batchRetainedBytes := value.batchRetainedBytes
  cursorHandles := value.cursorHandles
  cursorBytes := value.cursorBytes
  pinnedBytes := value.pinnedBytes
  replyBytes := value.replyBytes
  tailOperations := value.tailOperations
  tailBytes := value.tailBytes
  cursorLifetime := value.cursorLifetime
}

@[simp] theorem limitsRoundTrip (value : Fvapi.Store.Limits) :
    fromLimits (toLimits value) = value := by
  cases value <;> simp [fromLimits, toLimits] <;> simp [Function.comp_def]

@[simp] theorem limitsSpecRoundTrip (value : FvapiSpec.Store.Limits) :
    toLimits (fromLimits value) = value := by
  cases value <;> simp [toLimits, fromLimits] <;> simp [Function.comp_def]

def toUsage (value : Fvapi.Store.Usage) : FvapiSpec.Store.Usage := {
  commands := value.commands
  retainedBytes := value.retainedBytes
  replyBytes := value.replyBytes
  cursorCount := value.cursorCount
  cursorBytes := value.cursorBytes
  pinnedBytes := value.pinnedBytes
}

def fromUsage (value : FvapiSpec.Store.Usage) : Fvapi.Store.Usage := {
  commands := value.commands
  retainedBytes := value.retainedBytes
  replyBytes := value.replyBytes
  cursorCount := value.cursorCount
  cursorBytes := value.cursorBytes
  pinnedBytes := value.pinnedBytes
}

@[simp] theorem usageRoundTrip (value : Fvapi.Store.Usage) :
    fromUsage (toUsage value) = value := by
  cases value <;> simp [fromUsage, toUsage] <;> simp [Function.comp_def]

@[simp] theorem usageSpecRoundTrip (value : FvapiSpec.Store.Usage) :
    toUsage (fromUsage value) = value := by
  cases value <;> simp [toUsage, fromUsage] <;> simp [Function.comp_def]

def toCursorContext (value : Fvapi.Store.CursorContext) : FvapiSpec.Store.CursorContext := {
  store := value.store
  instanceId := value.instanceId
  collectionId := value.collectionId
  generation := value.generation
  root := toRecordRef value.root
  caller := value.caller
  purpose := toPurpose value.purpose
  consumingRoute := value.consumingRoute
  filters := value.filters
  resource := value.resource
  orderVersion := value.orderVersion
}

def fromCursorContext (value : FvapiSpec.Store.CursorContext) : Fvapi.Store.CursorContext := {
  store := value.store
  instanceId := value.instanceId
  collectionId := value.collectionId
  generation := value.generation
  root := fromRecordRef value.root
  caller := value.caller
  purpose := fromPurpose value.purpose
  consumingRoute := value.consumingRoute
  filters := value.filters
  resource := value.resource
  orderVersion := value.orderVersion
}

@[simp] theorem cursorContextRoundTrip (value : Fvapi.Store.CursorContext) :
    fromCursorContext (toCursorContext value) = value := by
  rcases value with ⟨store, instanceId, collection, generation, ⟨⟨hex⟩, bytes⟩,
    caller, purpose, route, filters, resource, order⟩
  cases purpose <;> rfl

@[simp] theorem cursorContextSpecRoundTrip (value : FvapiSpec.Store.CursorContext) :
    toCursorContext (fromCursorContext value) = value := by
  rcases value with ⟨store, instanceId, collection, generation, ⟨⟨hex⟩, bytes⟩,
    caller, purpose, route, filters, resource, order⟩
  cases purpose <;> rfl

def toCursor (value : Fvapi.Store.Cursor) : FvapiSpec.Store.Cursor := {
  handle := value.handle
  context := toCursorContext value.context
  position := value.position
  expires := value.expires
  retainedBytes := value.retainedBytes
  pinnedBytes := value.pinnedBytes
}

def fromCursor (value : FvapiSpec.Store.Cursor) : Fvapi.Store.Cursor := {
  handle := value.handle
  context := fromCursorContext value.context
  position := value.position
  expires := value.expires
  retainedBytes := value.retainedBytes
  pinnedBytes := value.pinnedBytes
}

@[simp] theorem cursorRoundTrip (value : Fvapi.Store.Cursor) :
    fromCursor (toCursor value) = value := by
  cases value <;> simp [fromCursor, toCursor] <;> simp [Function.comp_def]

@[simp] theorem cursorSpecRoundTrip (value : FvapiSpec.Store.Cursor) :
    toCursor (fromCursor value) = value := by
  cases value <;> simp [toCursor, fromCursor] <;> simp [Function.comp_def]

def reserve (limits : Fvapi.Store.Limits) (used add : Fvapi.Store.Usage) :
    Except FvapiSpec.Store.Resource FvapiSpec.Store.Usage :=
  match Fvapi.Store.reserve limits used add with
  | .error resource => .error (toResource resource)
  | .ok usage => .ok (toUsage usage)

def cursor (table : List Fvapi.Store.Cursor) (now : Nat) (handle : String)
    (context : Fvapi.Store.CursorContext) : FvapiSpec.Store.CursorResult :=
  toCursorResult (Fvapi.Store.cursor table now handle context)

/-- Bind only the implemented model fields; the format and remaining model fields stay intact. -/
def bindModelFields (base : FvapiSpec.Store.PureSurface) : FvapiSpec.Store.PureSurface :=
  { base with
    counter := counter
    reserve := fun limits used add => reserve (fromLimits limits) (fromUsage used) (fromUsage add)
    cursor := fun table now handle context =>
      cursor (table.map fromCursor) now handle (fromCursorContext context)
    page := page }

def UnboundFieldsPreserved (before after : FvapiSpec.Store.PureSurface) : Prop :=
  after.decodeRecord = before.decodeRecord ∧ after.encodeRecord = before.encodeRecord ∧
  after.decodeCurrent = before.decodeCurrent ∧ after.encodeCurrent = before.encodeCurrent ∧
  after.readObject = before.readObject ∧ after.privateApply = before.privateApply ∧
  after.privateBatch = before.privateBatch ∧ after.decide = before.decide ∧
  after.decideBatch = before.decideBatch ∧ after.startup = before.startup ∧
  after.index = before.index ∧ after.checkpoint = before.checkpoint ∧
  after.adoptCheckpoint = before.adoptCheckpoint ∧ after.appendDirectory = before.appendDirectory ∧
  after.seek = before.seek ∧ after.readSnapshot = before.readSnapshot ∧
  after.pageSnapshot = before.pageSnapshot ∧ after.bindCollection = before.bindCollection ∧
  after.releasePin = before.releasePin ∧ after.readPinned = before.readPinned ∧
  after.pagePinned = before.pagePinned ∧ after.installCursor = before.installCursor ∧
  after.expireCursors = before.expireCursors ∧ after.emitPage = before.emitPage ∧
  after.allocateCursor = before.allocateCursor

theorem bindModelFields_preserves (base : FvapiSpec.Store.PureSurface) :
    UnboundFieldsPreserved base (bindModelFields base) := by
  simp [UnboundFieldsPreserved, bindModelFields]

def toIndexKind : Fvapi.Store.IndexKind → FvapiSpec.Store.IndexKind
  | .entries => .entries
  | .entryHeads => .entryHeads
  | .spec => .spec
  | .digest => .digest
  | .subject => .subject
  | .rows => .rows
  | .openMiss => .openMiss
  | .idempotency => .idempotency

def fromIndexKind : FvapiSpec.Store.IndexKind → Fvapi.Store.IndexKind
  | .entries => .entries
  | .entryHeads => .entryHeads
  | .spec => .spec
  | .digest => .digest
  | .subject => .subject
  | .rows => .rows
  | .openMiss => .openMiss
  | .idempotency => .idempotency

@[simp] theorem indexKindRoundTrip (value : Fvapi.Store.IndexKind) :
    fromIndexKind (toIndexKind value) = value := by
  cases value <;> simp [fromIndexKind, toIndexKind] <;> simp [Function.comp_def]

@[simp] theorem indexKindSpecRoundTrip (value : FvapiSpec.Store.IndexKind) :
    toIndexKind (fromIndexKind value) = value := by
  cases value <;> simp [toIndexKind, fromIndexKind] <;> simp [Function.comp_def]

def toIndexItem : Fvapi.Store.IndexItem → FvapiSpec.Store.IndexItem
  | .entry identity => .entry (toEntryId identity)
  | .entryHead identity => .entryHead (toEntryId identity)
  | .spec key identity => .spec key (toEntryId identity)
  | .digest key identity => .digest key (toEntryId identity)
  | .subject key identity => .subject key (toEntryId identity)
  | .row caller id revision => .row caller id revision
  | .openMiss caller keys id revision => .openMiss caller (toKeys keys) id revision
  | .idempotency caller key row => .idempotency caller key row

def fromIndexItem : FvapiSpec.Store.IndexItem → Fvapi.Store.IndexItem
  | .entry identity => .entry (fromEntryId identity)
  | .entryHead identity => .entryHead (fromEntryId identity)
  | .spec key identity => .spec key (fromEntryId identity)
  | .digest key identity => .digest key (fromEntryId identity)
  | .subject key identity => .subject key (fromEntryId identity)
  | .row caller id revision => .row caller id revision
  | .openMiss caller keys id revision => .openMiss caller (fromKeys keys) id revision
  | .idempotency caller key row => .idempotency caller key row

@[simp] theorem indexItemRoundTrip (value : Fvapi.Store.IndexItem) :
    fromIndexItem (toIndexItem value) = value := by
  cases value <;> simp [fromIndexItem, toIndexItem]

@[simp] theorem indexItemSpecRoundTrip (value : FvapiSpec.Store.IndexItem) :
    toIndexItem (fromIndexItem value) = value := by
  cases value <;> simp [toIndexItem, fromIndexItem]

def toCheckpoint (value : Fvapi.Store.Checkpoint) : FvapiSpec.Store.Checkpoint := {
  kind := toIndexKind value.kind
  covered := value.covered
  source := value.source.map toEvent
  chunks := value.chunks.map (List.map toIndexItem)
  tail := value.tail.map toEvent
}

def fromCheckpoint (value : FvapiSpec.Store.Checkpoint) : Fvapi.Store.Checkpoint := {
  kind := fromIndexKind value.kind
  covered := value.covered
  source := value.source.map fromEvent
  chunks := value.chunks.map (List.map fromIndexItem)
  tail := value.tail.map fromEvent
}

@[simp] theorem checkpointRoundTrip (value : Fvapi.Store.Checkpoint) :
    fromCheckpoint (toCheckpoint value) = value := by
  cases value <;> simp [fromCheckpoint, toCheckpoint, Function.comp_def]

@[simp] theorem checkpointSpecRoundTrip (value : FvapiSpec.Store.Checkpoint) :
    toCheckpoint (fromCheckpoint value) = value := by
  cases value <;> simp [toCheckpoint, fromCheckpoint, Function.comp_def]

def toStream : Fvapi.Store.Stream → FvapiSpec.Store.Stream
  | .authority => .authority
  | .requests => .requests
  | .answers => .answers
  | .changes => .changes
  | .attempts caller row => .attempts caller row
  | .evidence entry => .evidence (toEntryId entry)
  | .checkpoint kind => .checkpoint (toIndexKind kind)

def fromStream : FvapiSpec.Store.Stream → Fvapi.Store.Stream
  | .authority => .authority
  | .requests => .requests
  | .answers => .answers
  | .changes => .changes
  | .attempts caller row => .attempts caller row
  | .evidence entry => .evidence (fromEntryId entry)
  | .checkpoint kind => .checkpoint (fromIndexKind kind)

@[simp] theorem streamRoundTrip (value : Fvapi.Store.Stream) :
    fromStream (toStream value) = value := by
  cases value <;> simp [fromStream, toStream] <;> simp [Function.comp_def]

@[simp] theorem streamSpecRoundTrip (value : FvapiSpec.Store.Stream) :
    toStream (fromStream value) = value := by
  cases value <;> simp [toStream, fromStream] <;> simp [Function.comp_def]

def toRange (value : Fvapi.Store.Range) : FvapiSpec.Store.Range := {
  first := value.first
  last := value.last
  count := value.count
}

def fromRange (value : FvapiSpec.Store.Range) : Fvapi.Store.Range := {
  first := value.first
  last := value.last
  count := value.count
}

@[simp] theorem rangeRoundTrip (value : Fvapi.Store.Range) :
    fromRange (toRange value) = value := by
  cases value <;> simp [fromRange, toRange] <;> simp [Function.comp_def]

@[simp] theorem rangeSpecRoundTrip (value : FvapiSpec.Store.Range) :
    toRange (fromRange value) = value := by
  cases value <;> simp [toRange, fromRange] <;> simp [Function.comp_def]

def toBlock (value : Fvapi.Store.Block) : FvapiSpec.Store.Block := {
  stream := toStream value.stream
  range := toRange value.range
  ref := toAnyRecordRef value.ref
}

def fromBlock (value : FvapiSpec.Store.Block) : Fvapi.Store.Block := {
  stream := fromStream value.stream
  range := fromRange value.range
  ref := fromAnyRecordRef value.ref
}

@[simp] theorem blockRoundTrip (value : Fvapi.Store.Block) :
    fromBlock (toBlock value) = value := by
  cases value <;> simp [fromBlock, toBlock] <;> simp [Function.comp_def]

@[simp] theorem blockSpecRoundTrip (value : FvapiSpec.Store.Block) :
    toBlock (fromBlock value) = value := by
  cases value <;> simp [toBlock, fromBlock] <;> simp [Function.comp_def]

def toSegment (value : Fvapi.Store.Segment) : FvapiSpec.Store.Segment := {
  stream := toStream value.stream
  range := toRange value.range
  items := value.items.map toAnyRecordRef
  ref := toAnyRecordRef value.ref
}

def fromSegment (value : FvapiSpec.Store.Segment) : Fvapi.Store.Segment := {
  stream := fromStream value.stream
  range := fromRange value.range
  items := value.items.map fromAnyRecordRef
  ref := fromAnyRecordRef value.ref
}

@[simp] theorem segmentRoundTrip (value : Fvapi.Store.Segment) :
    fromSegment (toSegment value) = value := by
  cases value <;> simp [fromSegment, toSegment] <;> simp [Function.comp_def]

@[simp] theorem segmentSpecRoundTrip (value : FvapiSpec.Store.Segment) :
    toSegment (fromSegment value) = value := by
  cases value <;> simp [toSegment, fromSegment] <;> simp [Function.comp_def]

def toHistoryRef (value : Fvapi.Store.RecordRef .historyNode) :
    FvapiSpec.Store.RecordRef .historyNode := ⟨toDigest value.digest, value.bytes⟩

def fromHistoryRef (value : FvapiSpec.Store.RecordRef .historyNode) :
    Fvapi.Store.RecordRef .historyNode := ⟨fromDigest value.digest, value.bytes⟩

@[simp] theorem historyRefRoundTrip (value : Fvapi.Store.RecordRef .historyNode) :
    fromHistoryRef (toHistoryRef value) = value := by
  rcases value with ⟨⟨hex⟩, bytes⟩
  rfl

@[simp] theorem historyRefSpecRoundTrip (value : FvapiSpec.Store.RecordRef .historyNode) :
    toHistoryRef (fromHistoryRef value) = value := by
  rcases value with ⟨⟨hex⟩, bytes⟩
  rfl

def toDirectory : Fvapi.Store.Directory → FvapiSpec.Store.Directory
  | .leaf ref stream range blocks =>
    .leaf (toHistoryRef ref) (toStream stream) (toRange range) (blocks.map toBlock)
  | .branch ref stream range level blocks children =>
    .branch (toHistoryRef ref) (toStream stream) (toRange range) level blocks
      (children.map toDirectory)

def fromDirectory : FvapiSpec.Store.Directory → Fvapi.Store.Directory
  | .leaf ref stream range blocks =>
    .leaf (fromHistoryRef ref) (fromStream stream) (fromRange range) (blocks.map fromBlock)
  | .branch ref stream range level blocks children =>
    .branch (fromHistoryRef ref) (fromStream stream) (fromRange range) level blocks
      (children.map fromDirectory)

mutual
@[simp] theorem directoryRoundTrip (value : Fvapi.Store.Directory) :
    fromDirectory (toDirectory value) = value := by
  cases value with
  | leaf ref stream range blocks =>
    simp [fromDirectory, toDirectory] <;> simp [Function.comp_def]
  | branch ref stream range level blocks children =>
    simp only [fromDirectory, toDirectory, historyRefRoundTrip, streamRoundTrip, rangeRoundTrip]
    rw [directoriesRoundTrip children]

@[simp] theorem directoriesRoundTrip (values : List Fvapi.Store.Directory) :
    (values.map toDirectory).map fromDirectory = values := by
  cases values with
  | nil => rfl
  | cons head tail => simp only [List.map_cons, directoryRoundTrip, directoriesRoundTrip tail]
end

mutual
@[simp] theorem directorySpecRoundTrip (value : FvapiSpec.Store.Directory) :
    toDirectory (fromDirectory value) = value := by
  cases value with
  | leaf ref stream range blocks =>
    simp [toDirectory, fromDirectory] <;> simp [Function.comp_def]
  | branch ref stream range level blocks children =>
    simp only [toDirectory, fromDirectory, historyRefSpecRoundTrip, streamSpecRoundTrip,
      rangeSpecRoundTrip]
    rw [directoriesSpecRoundTrip children]

@[simp] theorem directoriesSpecRoundTrip (values : List FvapiSpec.Store.Directory) :
    (values.map fromDirectory).map toDirectory = values := by
  cases values with
  | nil => rfl
  | cons head tail =>
    simp only [List.map_cons, directorySpecRoundTrip, directoriesSpecRoundTrip tail]
end

def toHead (value : Fvapi.Store.Head) : FvapiSpec.Store.Head := {
  stream := toStream value.stream
  count := value.count
  blocks := value.blocks
  root := value.root.map toDirectory
}

def fromHead (value : FvapiSpec.Store.Head) : Fvapi.Store.Head := {
  stream := fromStream value.stream
  count := value.count
  blocks := value.blocks
  root := value.root.map fromDirectory
}

@[simp] theorem headRoundTrip (value : Fvapi.Store.Head) :
    fromHead (toHead value) = value := by
  cases value <;> simp [fromHead, toHead] <;> simp [Function.comp_def]

@[simp] theorem headSpecRoundTrip (value : FvapiSpec.Store.Head) :
    toHead (fromHead value) = value := by
  cases value <;> simp [toHead, fromHead] <;> simp [Function.comp_def]

def toCollection : Fvapi.Store.Collection → FvapiSpec.Store.Collection
  | .entries => .entries | .entryHeads => .entryHeads | .spec => .spec | .digest => .digest
  | .subject => .subject | .rowsIndex => .rowsIndex | .rows => .rows | .openMiss => .openMiss
  | .idempotency => .idempotency | .requests => .requests | .answers => .answers
  | .changes => .changes | .attempts => .attempts | .catalog => .catalog
  | .otherMatches => .otherMatches | .keyMatches => .keyMatches

def fromCollection : FvapiSpec.Store.Collection → Fvapi.Store.Collection
  | .entries => .entries | .entryHeads => .entryHeads | .spec => .spec | .digest => .digest
  | .subject => .subject | .rowsIndex => .rowsIndex | .rows => .rows | .openMiss => .openMiss
  | .idempotency => .idempotency | .requests => .requests | .answers => .answers
  | .changes => .changes | .attempts => .attempts | .catalog => .catalog
  | .otherMatches => .otherMatches | .keyMatches => .keyMatches

@[simp] theorem collectionRoundTrip (value : Fvapi.Store.Collection) :
    fromCollection (toCollection value) = value := by cases value <;> rfl

@[simp] theorem collectionSpecRoundTrip (value : FvapiSpec.Store.Collection) :
    toCollection (fromCollection value) = value := by cases value <;> rfl

def toQuery (value : Fvapi.Store.Query) : FvapiSpec.Store.Query :=
  ⟨toCollection value.collection, value.caller, value.filters⟩

def fromQuery (value : FvapiSpec.Store.Query) : Fvapi.Store.Query :=
  ⟨fromCollection value.collection, value.caller, value.filters⟩

@[simp] theorem queryRoundTrip (value : Fvapi.Store.Query) : fromQuery (toQuery value) = value := by
  cases value <;> simp [toQuery, fromQuery]

@[simp] theorem querySpecRoundTrip (value : FvapiSpec.Store.Query) :
    toQuery (fromQuery value) = value := by cases value <;> simp [toQuery, fromQuery]

def toCollectionSelector (value : Fvapi.Store.CollectionSelector) :
    FvapiSpec.Store.CollectionSelector := {
  rows := fun state caller filters => (value.rows (fromState state) caller filters).map toRow
  catalog := fun state caller => (value.catalog (fromState state) caller).map toEntryId
  otherMatches := fun state caller keys hit =>
    (value.otherMatches (fromState state) caller (fromKeys keys) (fromEntryId hit)).map toEntryId
  keyMatches := fun state caller keys name =>
    (value.keyMatches (fromState state) caller (fromKeys keys) name).map toEntryId }

def fromCollectionSelector (value : FvapiSpec.Store.CollectionSelector) :
    Fvapi.Store.CollectionSelector := {
  rows := fun state caller filters => (value.rows (toState state) caller filters).map fromRow
  catalog := fun state caller => (value.catalog (toState state) caller).map fromEntryId
  otherMatches := fun state caller keys hit =>
    (value.otherMatches (toState state) caller (toKeys keys) (toEntryId hit)).map fromEntryId
  keyMatches := fun state caller keys name =>
    (value.keyMatches (toState state) caller (toKeys keys) name).map fromEntryId }

@[simp] theorem collectionSelectorRoundTrip (value : Fvapi.Store.CollectionSelector) :
    fromCollectionSelector (toCollectionSelector value) = value := by
  cases value <;> simp [toCollectionSelector, fromCollectionSelector, List.map_map,
    Function.comp_def]

@[simp] theorem collectionSelectorSpecRoundTrip (value : FvapiSpec.Store.CollectionSelector) :
    toCollectionSelector (fromCollectionSelector value) = value := by
  cases value <;> simp [toCollectionSelector, fromCollectionSelector, List.map_map,
    Function.comp_def]

def CollectionBridge (impl : Fvapi.Store.CollectionSelector)
    (spec : FvapiSpec.Store.CollectionPolicy) : Prop :=
  FvapiSpec.Store.CollectionBridge (toCollectionSelector impl) spec

/-- A stored object's packed buffer read in order. -/
def toBytes (value : Fvapi.Store.Bytes) : FvapiSpec.Store.Bytes := value.data.toList

def fromBytes (value : FvapiSpec.Store.Bytes) : Fvapi.Store.Bytes := ⟨⟨value⟩⟩

@[simp] theorem bytesRoundTrip (value : Fvapi.Store.Bytes) :
    fromBytes (toBytes value) = value := rfl

@[simp] theorem bytesSpecRoundTrip (value : FvapiSpec.Store.Bytes) :
    toBytes (fromBytes value) = value := rfl

def toWorld (value : Fvapi.Store.World) : FvapiSpec.Store.World := {
  bytes := fun reference => (value.bytes (fromObjectRef reference)).map toBytes
  records := fun reference => value.records (fromAnyRecordRef reference) }

def fromWorld (value : FvapiSpec.Store.World) : Fvapi.Store.World := {
  bytes := fun reference => (value.bytes (toObjectRef reference)).map fromBytes
  records := fun reference => value.records (toAnyRecordRef reference) }

@[simp] theorem worldRoundTrip (value : Fvapi.Store.World) : fromWorld (toWorld value) = value := by
  cases value <;> simp [toWorld, fromWorld, Function.comp_def]

@[simp] theorem worldSpecRoundTrip (value : FvapiSpec.Store.World) :
    toWorld (fromWorld value) = value := by
  cases value <;> simp [toWorld, fromWorld, Function.comp_def]

def toAddress (value : Fvapi.Store.AddressMap) : FvapiSpec.Store.AddressMap := fun logical =>
  toAnyRecordRef (value (fromLogicalRef logical))

def fromAddress (value : FvapiSpec.Store.AddressMap) : Fvapi.Store.AddressMap := fun logical =>
  fromAnyRecordRef (value (toLogicalRef logical))

@[simp] theorem addressRoundTrip (value : Fvapi.Store.AddressMap) :
    fromAddress (toAddress value) = value := by funext logical; simp [toAddress, fromAddress]

@[simp] theorem addressSpecRoundTrip (value : FvapiSpec.Store.AddressMap) :
    toAddress (fromAddress value) = value := by funext logical; simp [toAddress, fromAddress]

/-- Erased codec/world transfers stay in the proof layer, outside the constructor-map cycle. -/
structure SnapshotBridge : Prop where
  toBound : ∀ world, Fvapi.Store.WorldBound world → FvapiSpec.Store.WorldBound (toWorld world)
  fromBound : ∀ world, FvapiSpec.Store.WorldBound world → Fvapi.Store.WorldBound (fromWorld world)

def toSnapshotData (bridge : SnapshotBridge) (value : Fvapi.Store.SnapshotData) :
    FvapiSpec.Store.SnapshotData := {
  instanceId := value.instanceId
  root := toRecordRef value.root
  state := toState value.state
  address := toAddress value.address
  world := toWorld value.world
  worldBinding := bridge.toBound value.world value.worldBinding }

def fromSnapshotData (bridge : SnapshotBridge) (value : FvapiSpec.Store.SnapshotData) :
    Fvapi.Store.SnapshotData := {
  instanceId := value.instanceId
  root := fromRecordRef value.root
  state := fromState value.state
  address := fromAddress value.address
  world := fromWorld value.world
  worldBinding := bridge.fromBound value.world value.worldBinding }

private theorem snapshotFieldsEqual {first second : Fvapi.Store.SnapshotData}
    (hi : first.instanceId = second.instanceId) (hr : first.root = second.root)
    (hs : first.state = second.state) (ha : first.address = second.address)
    (hw : first.world = second.world) : first = second := by
  cases first
  cases second
  cases hi
  cases hr
  cases hs
  cases ha
  cases hw
  rfl

private theorem snapshotSpecFieldsEqual {first second : FvapiSpec.Store.SnapshotData}
    (hi : first.instanceId = second.instanceId) (hr : first.root = second.root)
    (hs : first.state = second.state) (ha : first.address = second.address)
    (hw : first.world = second.world) : first = second := by
  cases first
  cases second
  cases hi
  cases hr
  cases hs
  cases ha
  cases hw
  rfl

@[simp] theorem snapshotDataRoundTrip (bridge : SnapshotBridge) (value : Fvapi.Store.SnapshotData) :
    fromSnapshotData bridge (toSnapshotData bridge value) = value := by
  apply snapshotFieldsEqual
  · rfl
  · exact eq_of_heq (recordRefRoundTrip value.root)
  · exact stateRoundTrip value.state
  · exact addressRoundTrip value.address
  · exact worldRoundTrip value.world

@[simp] theorem snapshotDataSpecRoundTrip (bridge : SnapshotBridge)
    (value : FvapiSpec.Store.SnapshotData) :
    toSnapshotData bridge (fromSnapshotData bridge value) = value := by
  apply snapshotSpecFieldsEqual
  · rfl
  · exact eq_of_heq (recordRefSpecRoundTrip value.root)
  · exact stateSpecRoundTrip value.state
  · exact addressSpecRoundTrip value.address
  · exact worldSpecRoundTrip value.world

def toPinnedCollection (bridge : SnapshotBridge) (value : Fvapi.Store.PinnedCollection) :
    FvapiSpec.Store.PinnedCollection := ⟨toCursorContext value.context, toQuery value.query,
  value.data.map (toSnapshotData bridge), value.items, value.retainedBytes, value.pinnedBytes⟩

def fromPinnedCollection (bridge : SnapshotBridge) (value : FvapiSpec.Store.PinnedCollection) :
    Fvapi.Store.PinnedCollection := ⟨fromCursorContext value.context, fromQuery value.query,
  value.data.map (fromSnapshotData bridge), value.items, value.retainedBytes, value.pinnedBytes⟩

@[simp] theorem pinnedCollectionRoundTrip (bridge : SnapshotBridge)
    (value : Fvapi.Store.PinnedCollection) :
    fromPinnedCollection bridge (toPinnedCollection bridge value) = value := by
  cases value <;> simp [toPinnedCollection, fromPinnedCollection, Option.map_map, Function.comp_def]

@[simp] theorem pinnedCollectionSpecRoundTrip (bridge : SnapshotBridge)
    (value : FvapiSpec.Store.PinnedCollection) :
    toPinnedCollection bridge (fromPinnedCollection bridge value) = value := by
  cases value <;> simp [toPinnedCollection, fromPinnedCollection, Option.map_map, Function.comp_def]

def toEmittedPage (value : Fvapi.Store.EmittedPage) : FvapiSpec.Store.EmittedPage :=
  ⟨toPage value.page, value.next, value.table.map toCursor, value.remaining.map toEntropy⟩

def fromEmittedPage (value : FvapiSpec.Store.EmittedPage) : Fvapi.Store.EmittedPage :=
  ⟨fromPage value.page, value.next, value.table.map fromCursor, value.remaining.map fromEntropy⟩

@[simp] theorem emittedPageRoundTrip (value : Fvapi.Store.EmittedPage) :
    fromEmittedPage (toEmittedPage value) = value := by
  cases value <;> simp [toEmittedPage, fromEmittedPage, List.map_map, Function.comp_def]

@[simp] theorem emittedPageSpecRoundTrip (value : FvapiSpec.Store.EmittedPage) :
    toEmittedPage (fromEmittedPage value) = value := by
  cases value <;> simp [toEmittedPage, fromEmittedPage, List.map_map, Function.comp_def]

def readSnapshot (bridge : SnapshotBridge) (hash : FvapiSpec.Store.Hash)
    (limits : FvapiSpec.Store.Limits) (select : FvapiSpec.Store.CollectionSelector)
    (snapshot : FvapiSpec.Store.SnapshotData) (query : FvapiSpec.Store.Query) :
    Except FvapiSpec.Store.PinError (List Fvapi.Json.Value) :=
  (Fvapi.Store.readSnapshot (fun bytes => fromDigest (hash (toBytes bytes))) (fromLimits limits)
    (fromCollectionSelector select) (fromSnapshotData bridge snapshot) (fromQuery query)).mapError
    toPinError

def pageSnapshot (bridge : SnapshotBridge) (hash : FvapiSpec.Store.Hash)
    (limits : FvapiSpec.Store.Limits) (select : FvapiSpec.Store.CollectionSelector)
    (snapshot : FvapiSpec.Store.SnapshotData) (query : FvapiSpec.Store.Query)
    (position limit budget : Nat) (size : List Fvapi.Json.Value → Bool → Nat) :
    Except FvapiSpec.Store.PinError FvapiSpec.Store.Page :=
  ((Fvapi.Store.pageSnapshot (fun bytes => fromDigest (hash (toBytes bytes))) (fromLimits limits)
    (fromCollectionSelector select) (fromSnapshotData bridge snapshot) (fromQuery query)
    position limit budget size).mapError toPinError).map toPage

def bindCollection (bridge : SnapshotBridge) (hash : FvapiSpec.Store.Hash)
    (limits : FvapiSpec.Store.Limits) (select : FvapiSpec.Store.CollectionSelector)
    (used : FvapiSpec.Store.Usage) (snapshot : FvapiSpec.Store.SnapshotData)
    (context : FvapiSpec.Store.CursorContext) (query : FvapiSpec.Store.Query)
    (retained pinned : Nat) : Except FvapiSpec.Store.PinError FvapiSpec.Store.PinnedCollection :=
  ((Fvapi.Store.bindCollection (fun bytes => fromDigest (hash (toBytes bytes))) (fromLimits limits)
    (fromCollectionSelector select) (fromUsage used) (fromSnapshotData bridge snapshot)
    (fromCursorContext context) (fromQuery query) retained pinned).mapError toPinError).map
    (toPinnedCollection bridge)

def releaseCollectionPin (bridge : SnapshotBridge) (pin : FvapiSpec.Store.PinnedCollection) :
    FvapiSpec.Store.PinnedCollection :=
  toPinnedCollection bridge (fromPinnedCollection bridge pin).release

def readPinned (bridge : SnapshotBridge) (pin : FvapiSpec.Store.PinnedCollection) :
    Except FvapiSpec.Store.PinError (List Fvapi.Json.Value) :=
  (Fvapi.Store.readPinned (fromPinnedCollection bridge pin)).mapError toPinError

def pagePinned (bridge : SnapshotBridge) (pin : FvapiSpec.Store.PinnedCollection)
    (table : List FvapiSpec.Store.Cursor) (now : Nat) (handle : Option String)
    (limit budget : Nat) (size : List Fvapi.Json.Value → Bool → Nat) :
    Except FvapiSpec.Store.PinError FvapiSpec.Store.Page :=
  ((Fvapi.Store.pagePinned (fromPinnedCollection bridge pin) (table.map fromCursor) now handle
    limit budget size).mapError toPinError).map toPage

def emitPage (bridge : SnapshotBridge) (limits : FvapiSpec.Store.Limits)
    (pin : FvapiSpec.Store.PinnedCollection) (table : List FvapiSpec.Store.Cursor) (now : Nat)
    (handle : Option String) (limit budget : Nat) (size : List Fvapi.Json.Value → Bool → Nat)
    (used : FvapiSpec.Store.Usage) (retained pinned : Nat)
    (entropy : List FvapiSpec.Store.Entropy) : Except FvapiSpec.Store.PinError
      FvapiSpec.Store.EmittedPage :=
  ((Fvapi.Store.emitPage (fromLimits limits) (fromPinnedCollection bridge pin)
    (table.map fromCursor) now handle limit budget size (fromUsage used) retained pinned
    (entropy.map fromEntropy)).mapError toPinError).map toEmittedPage

def bindSnapshotFields (bridge : SnapshotBridge) (base : FvapiSpec.Store.PureSurface) :
    FvapiSpec.Store.PureSurface := { base with
  readSnapshot := readSnapshot bridge
  pageSnapshot := pageSnapshot bridge
  bindCollection := bindCollection bridge
  releasePin := releaseCollectionPin bridge
  readPinned := readPinned bridge
  pagePinned := pagePinned bridge
  emitPage := emitPage bridge
  installCursor := fun table cursor =>
    ((Fvapi.Store.installCursor (table.map fromCursor) (fromCursor cursor)).mapError toPinError).map
      (List.map toCursor)
  expireCursors := fun now table => (Fvapi.Store.expireCursors now (table.map fromCursor)).map
    toCursor }

end FvapiSpec.StoreModel
