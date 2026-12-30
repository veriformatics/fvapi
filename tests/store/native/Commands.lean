import Fvapi.Store.Session

/-! Commands of the native harnesses, each with the objects it brings. -/
namespace tests.store.native

open Fvapi.Json Fvapi.Store

/-- As long as an id that `fvapi admin init` draws: it stands in every record. -/
def founder : String := "9f3c1e7a5b2d48f6a1c07e93d5b8246f"
def storeId : String := fixedHex 0xf0

structure Submission where
  /-- The credential it comes with, one for each submission. -/
  tag : String
  sources : List Session.Source
  command : Value

def blobOf (bytes : ByteArray) : Value := blobValue ⟨sha256 bytes, bytes.size⟩

/-- A command's context + the objects it brings; `id` = the one that its route names. -/
def context (tag route : String) (body : ByteArray) (id : Option String := none)
    (query : ByteArray := .empty) (received : Nat := 0) : List Session.Source × Value :=
  let scope := "synthetic scope snapshot".toUTF8
  let policy := "synthetic policy snapshot".toUTF8
  let captures := Fvapi.Json.print (.object [("format", .str "fvapi.captures.v1"),
    ("version", .int 1), ("captures", .object (id.map (("id", Value.str ·))).toList)])
  let content := encodeRecord .requestContent (.object [("caller_id", .str founder),
    ("route", .str route), ("body_mode", .str (bodyMode route)), ("captures", blobOf captures),
    ("query", blobOf query), ("body", blobOf body)])
  let actor := Value.object [("caller_id", .str founder), ("principal", .str founder),
    ("credential_id", .str tag), ("scope", blobOf scope), ("policy", blobOf policy)]
  ([.blob body, .blob scope, .blob policy, .blob captures, .blob query,
      .record .requestContent content],
    .object [("actor", actor), ("received_ms", .int received),
      ("content", refValue ⟨.requestContent, sha256 content, content.size⟩)])

def requestOf (tag : String) (fields : List (String × Value)) (received : Nat := 0) :
    Submission :=
  let (sources, context) :=
    context tag "request" (Fvapi.Json.print (.object fields)) (received := received)
  ⟨tag, sources, .object ([("type", .str "request"), ("context", context)] ++ fields)⟩

def request (tag statement : String) (key : Option String := none) (received : Nat := 0) :
    Submission :=
  requestOf tag (("statement", .str statement) :: optionalValue "idempotency_key" Value.str key)
    received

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

/-- What an answer rests on: `state`; its place among the others is the store's to tell (E-A80), as
the failure's below. -/
def basisOf (state : State) : List (String × Value) :=
  let counters := state.counters
  [("basis", .object [("store_id", .str state.store), ("generation", .int state.generation),
      ("operation", .int counters.operation), ("catalog_revision", .int counters.catalog)]),
    ("expected_catalog_revision", .int counters.catalog)]

/-- A lookup that found nothing in `state`. -/
def missOf (tag : String) (keys : Value) (state : State) : Submission :=
  let (sources, context) := context tag "lookup" (Fvapi.Json.print keys)
  ⟨tag, sources, .object ([("type", .str "lookup-miss"), ("context", context), ("keys", keys)] ++
    basisOf state)⟩

def miss (tag spec : String) (state : State) : Submission :=
  missOf tag (.object [("spec_id", .str spec)]) state

def failure (tag : String) : Submission :=
  let (sources, context) := context tag "decline" (Fvapi.Json.print (.object []))
    (some (fixedHex 0xff))
  ⟨tag, sources, .object [("type", .str "semantic-failure"), ("context", context),
    ("route", .str "decline"), ("status", .int 404), ("outcome", .str "unknown_row")]⟩

/-- Received when its run took the time, for the generation that it makes. -/
def timely (tag : String) (now generation : Nat) : Submission :=
  request tag s!"example : \"{tag}\" ≠ \"{generation}\" := by decide" none now

def update (tag action state row : String) (revision : Nat) (more : List (String × Value))
    (body : List (String × Value) := more) : Submission :=
  let (sources, context) := context tag action (Fvapi.Json.print (.object body)) (some row)
  ⟨tag, sources, .object ([("type", .str "row-update"), ("context", context), ("row", .str row),
    ("expected_revision", .int revision), ("action", .str action), ("state", .str state)] ++ more)⟩

def decline (tag row : String) (revision : Nat) (reason : String := "no longer wanted") :
    Submission :=
  update tag "decline" "declined" row revision [("reason", .str reason)]

/-- A challenge for a row that a lookup made; `also` brings it. -/
def resolve (tag row : String) (revision : Nat) (statement : Option String := none) :
    Submission :=
  update tag "resolve" "queued" row revision [] (optionalValue "statement" Value.str statement)

def nothing : Submission :=
  ⟨"", [], .object [("type", .str "noop"), ("caller_id", .str founder)]⟩

/-- The record of the audit that a row's update is about to write itself (C05). -/
def Submission.audit (submission : Submission) : ByteArray :=
  let content := match submission.sources.getLast? with
    | some (.record _ content) => content
    | _ => .empty
  let context := field submission.command "context"
  encodeRecord .requestRecord (auditValue ⟨.requestContent, sha256 content, content.size⟩
    ⟨0, ⟨DevCommand.actor (field context "actor"), numberAt context "received_ms", .null⟩,
      textAt submission.command "action", 200, "row_updated"⟩)

/-- It names more. -/
def Submission.also (submission : Submission) (more : List (String × Value)) : Submission :=
  match submission.command with
  | .obj fields => { submission with command := .object (fields ++ more) }
  | _ => submission

end tests.store.native
