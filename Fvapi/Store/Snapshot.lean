import Fvapi.Json.Decode
import Fvapi.Store.Allocation
import Fvapi.Store.Page

/-! C20–C25: resource profiles + immutable cursor/page decisions, no runtime state. -/
namespace Fvapi.Store

open Fvapi.Json

def JsonValid (value : Value) : Prop := Fvapi.Json.decode (Fvapi.Json.print value) = .ok value
instance snapshotJsonValidDecidable (value : Value) : Decidable (JsonValid value) := by
  unfold JsonValid
  cases Fvapi.Json.decode (Fvapi.Json.print value) with
  | error error => exact isFalse (by intro equality; cases equality)
  | ok decoded =>
    exact decidable_of_iff (decoded = value) (by
      constructor <;> intro equality <;> cases equality <;> rfl)

structure Limits where
  queueCommands : Nat
  queueRetainedBytes : Nat
  queueReplyBytes : Nat
  batchCommands : Nat
  batchRetainedBytes : Nat
  cursorHandles : Nat
  cursorBytes : Nat
  pinnedBytes : Nat
  replyBytes : Nat
  tailOperations : Nat
  tailBytes : Nat
  cursorLifetime : Nat
  deriving Repr, DecidableEq

def Limits.Valid (p : Limits) : Prop :=
  (∀ n ∈ [p.queueCommands, p.queueRetainedBytes, p.queueReplyBytes, p.batchCommands,
    p.batchRetainedBytes, p.cursorHandles, p.cursorBytes, p.pinnedBytes, p.replyBytes,
    p.tailOperations, p.tailBytes, p.cursorLifetime], 0 < n ∧ n ≤ maxNumber) ∧
  p.batchCommands ≤ p.queueCommands ∧ p.batchRetainedBytes ≤ p.queueRetainedBytes

inductive Purpose where
  | catalog | rows | answers | otherMatches | keyMatches | attempts
  deriving Repr, DecidableEq

structure CursorContext where
  store : String
  instanceId : String
  collectionId : String
  generation : Nat
  root : RecordRef .generation
  caller : String
  purpose : Purpose
  consumingRoute : String
  filters : Value
  resource : Option (String × Nat)
  orderVersion : Nat
  deriving Repr

structure Cursor where
  handle : String
  context : CursorContext
  position : Nat
  expires : Nat
  retainedBytes : Nat
  pinnedBytes : Nat
  deriving Repr

def ContextEqual (a b : CursorContext) : Prop :=
  a.store = b.store ∧ a.instanceId = b.instanceId ∧ a.collectionId = b.collectionId ∧
  a.generation = b.generation ∧
  a.root = b.root ∧ a.caller = b.caller ∧ a.purpose = b.purpose ∧
  a.consumingRoute = b.consumingRoute ∧ a.filters = b.filters ∧
  a.resource = b.resource ∧ a.orderVersion = b.orderVersion

def PurposeRoute : Purpose → String
  | .catalog => "catalog" | .rows => "rows" | .answers => "answers"
  | .otherMatches | .keyMatches => "matches" | .attempts => "row"

def purposeFilterSchema : Purpose → Schema
  | .catalog | .answers => .record []
  | .rows => .record [optional "state" stateSchema]
  | .otherMatches => .record [required "keys" keysSchema, required "hit" entrySchema]
  | .keyMatches => .record [required "keys" keysSchema,
      required "key_name" (enumeration ["spec_id", "artifact_sha256", "statement_digest"])]
  | .attempts => .record [required "row" (atom .id128), required "revision" (atom .positive)]

def CursorContext.Valid (c : CursorContext) : Prop :=
  Hex 32 c.store ∧ Hex 32 c.instanceId ∧ Hex 32 c.collectionId ∧
  c.generation ≤ maxNumber ∧ c.root.erase.Valid ∧
  ScalarDenotes .token (.str c.caller) ∧ c.orderVersion = 1 ∧
  c.consumingRoute = PurposeRoute c.purpose ∧ JsonValid c.filters ∧
  Denotes (purposeFilterSchema c.purpose) c.filters ∧
  (match c.purpose with
   | .otherMatches => KeysNonempty (field c.filters "keys") ∧ c.resource = none
   | .keyMatches => KeysNonempty (field c.filters "keys") ∧
       present (field c.filters "keys") (textAt c.filters "key_name") ∧ c.resource = none
   | .attempts => c.resource = some (textAt c.filters "row", numberAt c.filters "revision")
   | _ => c.resource = none)

inductive CursorResult where
  | valid (position : Nat)
  | invalid
  deriving Repr, DecidableEq

structure Usage where
  commands : Nat := 0
  retainedBytes : Nat := 0
  replyBytes : Nat := 0
  cursorCount : Nat := 0
  cursorBytes : Nat := 0
  pinnedBytes : Nat := 0
  deriving Repr, DecidableEq

inductive Resource where
  | commands | retainedBytes | replyBytes | cursorHandles | cursorBytes | pinnedBytes
  deriving Repr, DecidableEq

instance limitsValidDecidable (limits : Limits) : Decidable limits.Valid := by
  unfold Limits.Valid
  infer_instance
instance cursorContextValidDecidable (context : CursorContext) : Decidable context.Valid := by
  unfold CursorContext.Valid Hex
  split <;> infer_instance
instance contextEqualDecidable (a b : CursorContext) : Decidable (ContextEqual a b) := by
  unfold ContextEqual
  infer_instance

def cursor (table : List Cursor) (now : Nat) (handle : String)
    (context : CursorContext) : CursorResult :=
  match table.find? (fun cursor => cursor.handle == handle) with
  | none => .invalid
  | some cursor =>
    if ContextEqual cursor.context context ∧ now < cursor.expires then .valid cursor.position
    else .invalid

def reserve (limits : Limits) (used add : Usage) : Except Resource Usage :=
  if limits.queueCommands < used.commands + add.commands then .error .commands
  else if limits.queueRetainedBytes < used.retainedBytes + add.retainedBytes then
    .error .retainedBytes
  else if limits.queueReplyBytes < used.replyBytes + add.replyBytes then .error .replyBytes
  else if limits.cursorHandles < used.cursorCount + add.cursorCount then .error .cursorHandles
  else if limits.cursorBytes < used.cursorBytes + add.cursorBytes then .error .cursorBytes
  else if limits.pinnedBytes < used.pinnedBytes + add.pinnedBytes then .error .pinnedBytes
  else .ok ⟨used.commands + add.commands, used.retainedBytes + add.retainedBytes,
    used.replyBytes + add.replyBytes, used.cursorCount + add.cursorCount,
    used.cursorBytes + add.cursorBytes, used.pinnedBytes + add.pinnedBytes⟩

inductive PinError where
  | invalid | closed | missingEntry | missingRow | overflow
  | entropyUnavailable | collisionExhausted
  | busy (resource : Resource)
  deriving Repr, DecidableEq

def cursorUsage (table : List Cursor) : Usage :=
  ⟨0, 0, 0, table.length, (table.map Cursor.retainedBytes).sum,
    (table.map Cursor.pinnedBytes).sum⟩

def installCursor (table : List Cursor) (cursor : Cursor) : Except PinError (List Cursor) :=
  if cursor.handle ∈ table.map Cursor.handle then .error .invalid else .ok (table ++ [cursor])

def expireCursors (now : Nat) (table : List Cursor) : List Cursor :=
  table.filter fun cursor => now < cursor.expires

end Fvapi.Store
