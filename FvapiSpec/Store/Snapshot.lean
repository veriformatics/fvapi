import FvapiSpec.Store.History

/-! C20–C25: resource profiles + immutable cursor/page decisions, no runtime state. -/
namespace FvapiSpec.Store

open Fvapi.Json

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
  c.consumingRoute = PurposeRoute c.purpose ∧ FvapiSpec.Json.Valid c.filters ∧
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

inductive CursorDecision (table : List Cursor) (now : Nat) (handle : String)
    (expected : CursorContext) : CursorResult → Prop
  | valid {c : Cursor} : c ∈ table → c.handle = handle → ContextEqual c.context expected →
      now < c.expires → CursorDecision table now handle expected (.valid c.position)
  | invalid : (∀ c ∈ table, c.handle ≠ handle ∨ ¬ ContextEqual c.context expected ∨
      c.expires ≤ now) → CursorDecision table now handle expected .invalid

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

def UsageFits (p : Limits) (used add : Usage) : Prop :=
  used.commands + add.commands ≤ p.queueCommands ∧
  used.retainedBytes + add.retainedBytes ≤ p.queueRetainedBytes ∧
  used.replyBytes + add.replyBytes ≤ p.queueReplyBytes ∧
  used.cursorCount + add.cursorCount ≤ p.cursorHandles ∧
  used.cursorBytes + add.cursorBytes ≤ p.cursorBytes ∧
  used.pinnedBytes + add.pinnedBytes ≤ p.pinnedBytes

def Exhausted (p : Limits) (used add : Usage) : Resource → Prop
  | .commands => p.queueCommands < used.commands + add.commands
  | .retainedBytes => p.queueRetainedBytes < used.retainedBytes + add.retainedBytes
  | .replyBytes => p.queueReplyBytes < used.replyBytes + add.replyBytes
  | .cursorHandles => p.cursorHandles < used.cursorCount + add.cursorCount
  | .cursorBytes => p.cursorBytes < used.cursorBytes + add.cursorBytes
  | .pinnedBytes => p.pinnedBytes < used.pinnedBytes + add.pinnedBytes

def resourceOrder : Resource → Nat
  | .commands => 0 | .retainedBytes => 1 | .replyBytes => 2
  | .cursorHandles => 3 | .cursorBytes => 4 | .pinnedBytes => 5

inductive Reservation (p : Limits) (used add : Usage) : Except Resource Usage → Prop
  | accepted : UsageFits p used add → Reservation p used add (.ok {
      commands := used.commands + add.commands
      retainedBytes := used.retainedBytes + add.retainedBytes
      replyBytes := used.replyBytes + add.replyBytes
      cursorCount := used.cursorCount + add.cursorCount
      cursorBytes := used.cursorBytes + add.cursorBytes
      pinnedBytes := used.pinnedBytes + add.pinnedBytes })
  | busy {r : Resource} : Exhausted p used add r →
      (∀ other, Exhausted p used add other → resourceOrder r ≤ resourceOrder other) →
      Reservation p used add (.error r)

structure Page where
  items : List Value
  next : Option Nat
  total : Nat
  deriving Repr

/-- `encodedSize` includes response wrapper + the fixed-width continuation handle. -/
def PageExact (collection : List Value) (position limit budget : Nat)
    (encodedSize : List Value → Bool → Nat) (page : Page) : Prop :=
  0 < limit ∧ limit ≤ 1000 ∧ 0 < budget ∧ position ≤ collection.length ∧
  page.total = collection.length ∧
  let remaining := collection.drop position
  let n := page.items.length
  page.items = remaining.take n ∧
  n ≤ limit ∧ n ≤ remaining.length ∧
  (page.next = if n < remaining.length then some (position + n) else none) ∧
  (remaining = [] → n = 0) ∧
  (remaining ≠ [] → 0 < n ∧
    (if budget < encodedSize (remaining.take 1) (decide (1 < remaining.length)) then n = 1
     else encodedSize page.items (decide (n < remaining.length)) ≤ budget ∧
       ∀ m, n < m → m ≤ limit → m ≤ remaining.length →
         budget < encodedSize (remaining.take m) (decide (m < remaining.length))))

/-- Changes is a fresh-generation sequence query, not a cursor collection. -/
def ChangesExact (s : State) (caller : String) (since : Nat) (rows : List Row)
    (lastSeq : Nat) (more : Bool) : Prop :=
  let remaining := s.revisions.filter (fun r => r.caller == caller && since < r.seq)
  rows <+: remaining ∧
  lastSeq = (rows.getLast?.map Row.seq).getD since ∧
  more = decide (rows.length < remaining.length) ∧
  (more = true → rows ≠ [])

/-- Latest immutable fact of each numbered attempt at the pinned row revision. -/
def AttemptProjection (row : Row) (items : List Attempt) : Prop :=
  items.Pairwise (fun a b => b.number < a.number) ∧
  ∀ item, item ∈ items ↔ latestAttempt row.attempts item.number = some item

end FvapiSpec.Store
