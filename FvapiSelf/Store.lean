import FvapiSpec.Store
import FvapiSpec.Store.Formats

/-! The pure store's claims, each about functions the shipped program runs (gate stage `inventory`
checks that), bound to the reviewed relations of `FvapiSpec.Store` through the constructor-only
adapters of `FvapiSpec.Store.Formats` + `FvapiSpec.StoreModel`. "Exact" = the function's whole
answer is the one the relation assigns, in both directions, so every refusal is specified too.
`base` fills the surface fields a claim does not read. What the writer decides, startup, reads +
durability are not claimed here (`docs/obligations.md`, Pending); neither is a function that calls
the native SHA-256 itself: a statement may not rest on foreign code. -/
namespace FvapiSelf.Store

open FvapiSpec.Store FvapiSpec.StoreModel FvapiSpec.Store.Formats

/-- Reading a record or a blob from any bytes: the value, or the staged error; writing an
admissible payload: its canonical bytes. -/
def EnvelopeExact : Prop := ∀ base, EnvelopeExactFor (bindFormats base)

/-- The same for CURRENT, the control record that names the committed generation. -/
def CurrentExact : Prop := ∀ base, CurrentExactFor (bindFormats base)

/-- Following a list of references into the object graph: the cache or the error + the order of
reads, from every cache, for every answer of the disk. -/
def TraversalExact : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (observed : Fvapi.Store.ObjectObservations)
      (cache : Fvapi.Store.ReadCache) (references : List Fvapi.Store.ObjectRef)
      (result : Except Fvapi.Store.ReadError Fvapi.Store.ReadCache)
      (reads : List Fvapi.Store.ObjectKey),
    Fvapi.Store.visitList hash observed cache references = (result, reads) ↔
      VisitList (Convert.hash hash) (fun key => Convert.source (observed (Convert.keyBack key)))
        (Convert.cache cache) (references.map Convert.object)
        ((result.mapError Convert.error).map Convert.cache) (reads.map Convert.key)

/-- Every index family of a valid state equals its independently selected query over the
authoritative events: complete, ordered, nothing extra. -/
def IndexExact : Prop := ∀ base, IndexExactFor (bindIndex base)

/-- The checked counter: the sum, or the refusal at its last legal value + on an invalid old
one; it never wraps. -/
def CounterExact : Prop := ∀ old amount result, counter old amount = result ↔
  CounterOutcome old amount result

/-- Fresh identifiers: at most eight candidates of a valid entropy tape, never a used one, the
exact unused rest. -/
def IdentifierExact : Prop :=
  ∀ used input result remaining, EntropyValid (input.map toEntropy) →
    (allocation used 8 input = (result, remaining) ↔
      Allocate used 8 (input.map toEntropy) result remaining)

/-- Capacity: the first exhausted resource by name, or every charge added exactly once. -/
def ReservationExact : Prop :=
  ∀ limits used add result, reserve limits used add = result ↔
    Reservation (toLimits limits) (toUsage used) (toUsage add) result

/-- A page: the longest prefix of whole items inside the limit + the byte budget, or the first
item alone when even it is too large. -/
def PageExact : Prop :=
  ∀ collection position limit budget encodedSize,
    position ≤ collection.length → 0 < limit → limit ≤ 1000 → 0 < budget →
    FvapiSpec.Store.PageExact collection position limit budget encodedSize
      (page collection position limit budget encodedSize)

/-- A continuation handle in a valid table: its position in its own context, or the one refusal
for unknown, foreign + expired handles. -/
def CursorExact : Prop :=
  ∀ table now handle context result, CursorTableValid (table.map toCursor) →
    (cursor table now handle context = result ↔
      CursorDecision (table.map toCursor) now handle (toCursorContext context) result)

/-- The cursor table: installing a continuation + dropping the expired ones. -/
def CursorTableExact : Prop :=
  (∀ table cursor result,
    ((Fvapi.Store.installCursor (table.map fromCursor) (fromCursor cursor)).mapError
      toPinError).map (List.map toCursor) = result ↔ CursorInstall table cursor result) ∧
  ∀ now table, ExpiredCursors now table
    ((Fvapi.Store.expireCursors now (table.map fromCursor)).map toCursor)

end FvapiSelf.Store
