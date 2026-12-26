import Fvapi.Store.Session

/-! Commands of the native harnesses, each with the objects it brings. -/
namespace tests.store.native

open Fvapi.Json Fvapi.Store

def founder : String := "founder"
def storeId : String := fixedHex 0xf0

structure Submission where
  /-- The credential it comes with, one for each submission. -/
  tag : String
  sources : List Session.Source
  command : Value

private def blobOf (bytes : ByteArray) : Value := blobValue ⟨sha256 bytes, bytes.size⟩

/-- A command's context + the objects it brings. -/
private def context (tag route : String) (body : Value) (row : Option String := none)
    (received : Nat := 0) : List Session.Source × Value :=
  let scope := "synthetic scope snapshot".toUTF8
  let policy := "synthetic policy snapshot".toUTF8
  let captures := Fvapi.Json.print (.object [("format", .str "fvapi.captures.v1"),
    ("version", .int 1), ("captures", .object (row.map (("id", Value.str ·))).toList)])
  let body := Fvapi.Json.print body
  let content := encodeRecord .requestContent (.object [("caller_id", .str founder),
    ("route", .str route), ("body_mode", .str "json"), ("captures", blobOf captures),
    ("query", blobOf .empty), ("body", blobOf body)])
  let actor := Value.object [("caller_id", .str founder), ("principal", .str "founder.principal"),
    ("credential_id", .str tag), ("scope", blobOf scope), ("policy", blobOf policy)]
  ([.blob body, .blob scope, .blob policy, .blob captures, .blob .empty,
      .record .requestContent content],
    .object [("actor", actor), ("received_ms", .int received),
      ("content", refValue ⟨.requestContent, sha256 content, content.size⟩)])

def request (tag statement : String) (key : Option String := none) (received : Nat := 0) :
    Submission :=
  let fields := ("statement", Value.str statement) :: optionalValue "idempotency_key" Value.str key
  let (sources, context) := context tag "request" (.object fields) none received
  ⟨tag, sources, .object ([("type", .str "request"), ("context", context)] ++ fields)⟩

/-- A statement like no other. -/
def small (tag : String) (key : Option String := none) : Submission :=
  request tag s!"example : \"{tag}\" = \"{tag}\" := rfl" key

def large (size : Nat) : String :=
  "example : True := trivial -- " ++ String.ofList (List.replicate size 'x')

/-- The body is named, nobody brings it. -/
def Submission.lacking (submission : Submission) : Submission :=
  { submission with sources := submission.sources.drop 1 }

/-- Its content is said to be `reference`. -/
def Submission.naming (submission : Submission) (reference : Value) : Submission :=
  let set (name : String) (value : Value) : Value → Value
    | .obj fields => .obj (fields.map fun (key, old) => (key, if key == name then value else old))
    | old => old
  let context := set "content" reference (field submission.command "context")
  { submission with command := set "context" context submission.command }

/-- A lookup that found nothing in `state`; its place among the others is the store's to tell
(E-A80), as the failure's below. -/
def miss (tag spec : String) (state : State) : Submission :=
  let keys := Value.object [("spec_id", .str spec)]
  let (sources, context) := context tag "lookup" keys
  let counters := state.counters
  ⟨tag, sources, .object [("type", .str "lookup-miss"), ("context", context), ("keys", keys),
    ("basis", .object [("store_id", .str state.store), ("generation", .int state.generation),
      ("operation", .int counters.operation), ("catalog_revision", .int counters.catalog)]),
    ("expected_catalog_revision", .int counters.catalog)]⟩

def failure (tag : String) : Submission :=
  let (sources, context) := context tag "decline" (.object []) (some (fixedHex 0xff))
  ⟨tag, sources, .object [("type", .str "semantic-failure"), ("context", context),
    ("route", .str "decline"), ("status", .int 404), ("outcome", .str "unknown_row")]⟩

/-- Received when its run took the time, for the generation that it makes. -/
def timely (tag : String) (now generation : Nat) : Submission :=
  request tag s!"example : \"{tag}\" ≠ \"{generation}\" := by decide" none now

def decline (tag row : String) (revision : Nat) : Submission :=
  let reason := ("reason", Value.str "no longer wanted")
  let (sources, context) := context tag "decline" (.object [reason]) (some row)
  ⟨tag, sources, .object [("type", .str "row-update"), ("context", context), ("row", .str row),
    ("expected_revision", .int revision), ("action", .str "decline"), ("state", .str "declined"),
    reason]⟩

def nothing : Submission :=
  ⟨"", [], .object [("type", .str "noop"), ("caller_id", .str founder)]⟩

end tests.store.native
