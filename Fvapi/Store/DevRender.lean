import Fvapi.Store.RuntimeError
import Fvapi.Store.Candidates

namespace Fvapi.Store.DevRender

open Fvapi.Json

private def corruptName : CorruptStage → String
  | .reference => "reference" | .node => "node" | .length => "length" | .digest => "digest"
  | .genericEnvelope => "generic_envelope" | .expectedKind => "expected_kind"
  | .payload => "payload" | .graph => "graph" | .current => "current"

def readError (error : ReadError) : Value :=
  match error with
  | .corrupt stage => .object [("tag", .str "corrupt"), ("stage", .str (corruptName stage))]
  | .unsupported declaration =>
    let (name, value) := match declaration with
      | .format value => ("format", .str value)
      | .kind value => ("kind", .str value)
      | .version value => ("version", .int value)
      | .feature value => ("feature", .str value)
    .object [("tag", .str "unsupported"),
      ("declaration", .object [("class", .str name), ("value", value)])]
  | .io operation errno secondary => .object (
      [("tag", .str "io"), ("operation", .str operation), ("cause", .str "errno"),
        ("errno", .int errno)] ++ secondary.toList.map (fun (operation, errno) =>
          ("secondary", .object [("operation", .str operation), ("errno", .int errno)])))

def semanticError (error : Error) : Value :=
  .object (match error with
    | .overflow field => [("tag", .str "overflow"), ("field", .str field)]
    | error => [("tag", .str (match error with
      | .invalid => "invalid" | .callerReference => "caller_reference"
      | .staleBasis => "stale_basis" | .missingEntry => "missing_entry"
      | .missingRow => "missing_row"
      | .revisionConflict => "revision_conflict" | .duplicate => "duplicate"
      | .idempotencyMismatch => "idempotency_mismatch" | .ownerRejected => "owner_rejected"
      | .entropyUnavailable => "entropy_unavailable" | .collisionExhausted => "collision_exhausted"
      | .overflow _ => "overflow"))])

def runtimeError : RuntimeError → Value
  | .semantic error => semanticError error
  | .object error => readError error
  | .busy resource => .object [("tag", .str "busy"), ("resource", .str resource)]
  | .storeLocked => .object [("tag", .str "store_locked")]
  | .exists => .object [("tag", .str "exists")]
  | .closed => .object [("tag", .str "closed")]
  | .unavailable => .object [("tag", .str "unavailable")]
  | .unsupportedFilesystem profile => .object [("tag", .str "unsupported_filesystem"),
      ("profile", .str (match profile with
        | .renameNoReplace => "rename-noreplace" | .linkUnlink => "link-unlink"))]
  | .stopped status => .object [("tag", .str "stopped"), ("status", .str (match status with
      | .knownNotCommitted => "known_not_committed" | .indeterminate => "indeterminate"))]
  | .io operation cause secondary => .object (
      [("tag", .str "io"), ("operation", .str operation), ("cause", .str (match cause with
        | .errno _ => "errno" | .retryExhausted => "retryExhausted"
        | .noProgress => "noProgress" | .alreadyClosed => "alreadyClosed"))] ++
      (match cause with | .errno value => [("errno", .int value)] | _ => []) ++
      secondary.toList.map (fun (operation, errno) => ("secondary", .object [
        ("operation", .str operation), ("errno", .int errno)])))

def ok (operation : String) (result : Value) : Value :=
  .object [("op", .str operation), ("decision", .str "ok"), ("result", result)]

def error (operation : String) (value : RuntimeError) : Value :=
  .object [("op", .str operation), ("decision", .str "error"), ("error", runtimeError value)]

def summary (state : State) : Value := .object [("store_id", .str state.store),
  ("generation", .int state.generation), ("last_operation", .int state.counters.operation),
  ("last_request", .int state.counters.request), ("last_answer", .int state.counters.answer),
  ("last_change_seq", .int state.counters.change),
  ("catalog_revision", .int state.counters.catalog)]

private def snapshot (hash : Hash) (data : CandidateData) (logical : LogicalRef) :
    Except RuntimeError Value :=
  let reference := data.address logical
  match readObject hash (.record reference) (data.observe (objectKey (.record reference))) with
  | .error error => .error (.object error)
  | .ok (.record _ payload) => .ok (.object [("record", refValue reference), ("payload", payload)])
  | .ok (.blob _) => .error (.object (.corrupt .graph))

private def rowSnapshot (hash : Hash) (data : CandidateData) (row : Row) :
    Except RuntimeError Value :=
  snapshot hash data (.row row.caller row.id row.revision)

private def optionalRow (hash : Hash) (data : CandidateData) (row : Option Row) :
    Except RuntimeError (List (String × Value)) := do
  match row with
  | none => return []
  | some row => return [("row", ← rowSnapshot hash data row)]

def commandResult (hash : Hash) (data : CandidateData) (settled : Settled) :
    Except RuntimeError Value := do
  match settled.result with
  | .created row => return .object [("tag", .str "created"),
      ("row", ← rowSnapshot hash data row)]
  | .replay row => return .object [("tag", .str "replay"),
      ("row", ← rowSnapshot hash data row)]
  | .answer answer row =>
    let answer ← snapshot hash data (.answer answer.caller answer.id)
    let rows ← optionalRow hash data row
    return .object ([("tag", .str "answer"), ("answer", answer)] ++ rows)
  | .updated row => return .object [("tag", .str "updated"),
      ("row", ← rowSnapshot hash data row)]
  | .admitted entry row =>
    let rows ← optionalRow hash data row
    return .object ([("tag", .str "admitted"), ("entry", entryValue entry),
      ("admission", refValue (data.address (.admission entry)))] ++ rows)
  | .issued => return .object [("tag", .str "issued"),
      ("receipt", refValue (data.address (.delivery settled.counters.operation)))]
  | .recordedFailure status outcome => return .object [("tag", .str "recorded_failure"),
      ("status", .int status), ("outcome", .str outcome),
      ("audit", refValue (data.address (.audit settled.counters.request)))]
  | .provisioned reference => return .object [("tag", .str "provisioned"),
      ("record", refValue reference)]
  | .noop => return .object [("tag", .str "noop")]

def outcome (hash : Hash) (data : CandidateData) :
    Except DecisionError Settled → Except RuntimeError Value
  | .error value => .ok (.object [("error", runtimeError (RuntimeError.ofDecision value))])
  | .ok settled => (commandResult hash data settled).map fun result => .object [("result", result)]

end Fvapi.Store.DevRender
