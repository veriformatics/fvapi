import Fvapi.Store.DevCommand
import Fvapi.Store.RuntimeError

namespace Fvapi.Store.DevConfig

open Fvapi.Json

structure Config where
  clock : Nat
  monotonic : Nat
  ids : List Entropy
  cursors : List Entropy
  temporaries : List Entropy
  instances : List Entropy
  allow : Bool
  limits : Limits
  filesystem : NamespaceMode
  observationEvents : Nat
  observationBytes : Nat
  observationWindows : Nat
  /-- E-A25b `capture_mode` as supplied (`some true` = epoch-paged); the run keeps the first
  configure's choice (DevRuntime.configure merges + refuses a change). -/
  captureMode : Option Bool := none
  /-- E-A25b `capture_ack`: (transfer_id, epoch, sequence). -/
  captureAck : Option (String × Nat × Nat) := none

private def entropySchema : Schema := .array 0 1024 (.union [
  .record [required "bytes" (atom .id128)],
  .record [required "error" (literal "entropy_unavailable")]])

private def limitsSchema : Schema := .record (([
  "queue_commands", "queue_retained_bytes", "queue_reply_bytes", "batch_commands",
  "batch_retained_bytes", "cursor_handles", "cursor_bytes", "pinned_bytes", "reply_bytes",
  "tail_operations", "tail_bytes", "cursor_lifetime_ms"] : List String).map fun name =>
    required name (atom .positive))

def schema : Schema := .record [required "op" (literal "configure"),
  required "clock_ms" (atom .number), required "monotonic_ms" (atom .number),
  required "entropy" (.record (["ids", "cursors", "temporaries", "instances"].map fun name =>
    required name entropySchema)),
  required "owner_policy" (.record [required "kind" (literal "structural-test-v1"),
    required "allow" (atom .boolean)]), required "limits" limitsSchema,
  required "filesystem" (enumeration ["rename-noreplace", "link-unlink"]),
  required "observation_limits" (.record [required "events" (atom .positive),
    required "bytes" (atom .positive), required "windows" (atom .positive)]),
  optional "capture_mode" (enumeration ["inline", "epoch-paged"]),
  optional "capture_ack" (.record [required "transfer_id" (atom .id128),
    required "epoch" (atom .positive), required "sequence" (atom .number)]),
  required "blobs" (.array 0 0 .object)]

private def tape (values : List Value) : Except DevCommand.DecodeError (List Entropy) :=
  values.mapM fun value => match member value "bytes", member value "error" with
    | some (.str bytes), none => .ok (.candidate bytes)
    | none, some (.str "entropy_unavailable") => .ok .unavailable
    | _, _ => .error .usage

private def limits (value : Value) : Limits := ⟨numberAt value "queue_commands",
  numberAt value "queue_retained_bytes", numberAt value "queue_reply_bytes",
  numberAt value "batch_commands", numberAt value "batch_retained_bytes",
  numberAt value "cursor_handles", numberAt value "cursor_bytes", numberAt value "pinned_bytes",
  numberAt value "reply_bytes", numberAt value "tail_operations", numberAt value "tail_bytes",
  numberAt value "cursor_lifetime_ms"⟩

def decode (value : Value) : Except DevCommand.DecodeError Config := do
  if ¬ DevCommand.transportShape schema value then throw .usage
  -- E-A25b grammar: an unknown capture tag or a malformed ack id is transport misuse (rc2).
  if (member value "capture_mode").any (fun mode =>
      Decidable.decide (mode ≠ .str "inline" ∧ mode ≠ .str "epoch-paged")) then throw .usage
  if (member value "capture_ack").any (fun ack =>
      !(member ack "transfer_id").any fun id => Decidable.decide (ScalarDenotes .id128 id)) then
    throw .usage
  for name in ["ids", "cursors", "temporaries", "instances"] do
    if ¬ Denotes entropySchema (field (field value "entropy") name) then throw .usage
  if ¬ Denotes schema value then throw (.decision (.semantic .invalid))
  let activeLimits := limits (field value "limits")
  let observation := field value "observation_limits"
  if ¬ activeLimits.Valid ∨ 65536 < numberAt observation "events" ∨
      65536 < numberAt observation "windows" ∨ 16777216 < numberAt observation "bytes" then
    throw (.decision (.semantic .invalid))
  let sources := field value "entropy"
  let ids ← tape (arrayAt sources "ids")
  let cursors ← tape (arrayAt sources "cursors")
  let temporaries ← tape (arrayAt sources "temporaries")
  let instances ← tape (arrayAt sources "instances")
  let some (.bool allow) := member (field value "owner_policy") "allow" | throw .usage
  let filesystem ← match textAt value "filesystem" with
    | "rename-noreplace" => pure NamespaceMode.renameNoReplace
    | "link-unlink" => pure NamespaceMode.linkUnlink
    | _ => throw .usage
  let ack := field value "capture_ack"
  return {
    clock := numberAt value "clock_ms"
    monotonic := numberAt value "monotonic_ms"
    ids
    cursors
    temporaries
    instances
    allow
    limits := activeLimits
    filesystem
    observationEvents := numberAt observation "events"
    observationBytes := numberAt observation "bytes"
    observationWindows := numberAt observation "windows"
    captureMode := (member value "capture_mode").map fun mode =>
      Decidable.decide (mode = .str "epoch-paged")
    captureAck := if present value "capture_ack" then
      some (textAt ack "transfer_id", numberAt ack "epoch", numberAt ack "sequence") else none }

def Config.policy (config : Config) : OwnerPolicy where
  lookup := fun _ _ => config.allow
  check := fun _ _ => config.allow
  workflow := fun _ _ _ => config.allow
  admission := fun _ _ => config.allow
  issuance := fun _ _ _ => config.allow
  semanticFailure := fun _ _ => config.allow
  provision := fun _ _ => config.allow

end Fvapi.Store.DevConfig
