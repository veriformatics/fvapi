import Fvapi.Check.Answer
import Fvapi.Http.Types
import Fvapi.Wire.Decide

/-! What the service is about: the words that its program + the reviewed text of `FvapiSpec.Serve`
share (contract `docs/contracts/U7-server.md` parts A + C). -/
namespace Fvapi.Serve

open Fvapi.Http Fvapi.Json
open Fvapi.Wire hiding Bytes

/-! ## Who may ask (A1, A2) -/

def hexDigit (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- So many lowercase hex digits. -/
def Hex (count : Nat) (text : String) : Prop :=
  text.toList.length = count ∧ text.toList.all hexDigit

instance (count : Nat) (text : String) : Decidable (Hex count text) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A key; its id is no secret. -/
structure Key where
  id : String
  secret : String
  deriving DecidableEq

def Key.Fine (key : Key) : Prop := Hex 12 key.id ∧ Hex 64 key.secret

def Key.text (key : Key) : Bytes := ascii ("fvapi_" ++ key.id ++ "_" ++ key.secret)

/-- The one who may ask, as the file of the state names him. -/
structure Founder where
  caller : String
  store : String
  /-- Of his key. -/
  id : String
  /-- Of his key's text. -/
  digest : String
  /-- When the file was made, in ms since 1970. -/
  created : Nat
  deriving DecidableEq

def Founder.Fine (founder : Founder) : Prop :=
  Hex 32 founder.caller ∧ Hex 32 founder.store ∧ Hex 12 founder.id ∧ Hex 64 founder.digest ∧
    founder.created ≤ 9007199254740991

/-- All that the file says. -/
def Founder.value (founder : Founder) : Value := .obj [
  ("caller_id", .str founder.caller), ("created_ms", .int founder.created),
  ("format", .str "fvapi.keys.v1"), ("id", .str founder.id),
  ("key_sha256", .str founder.digest), ("store_id", .str founder.store)]

/-- The file; no other text is one. -/
def Founder.text (founder : Founder) : ByteArray := print founder.value

/-! ## Where a request goes (C1) -/

/-- The page's rows, each with its method + its path, segment by segment: a word stands for itself,
`none` for any one that is not empty. The first row that fits counts. -/
def routes : List (String × List (Option String) × Route) := [
  ("GET", [some "v1", some "health"], .health),
  ("GET", [some "v1", some "me"], .me),
  ("GET", [some "v1", some "catalog"], .catalog),
  ("GET", [some "v1", some "entries", none], .entry),
  ("GET", [some "v1", some "bundles", none], .bundle),
  ("GET", [some "v1", some "bundles", none, some "pieces", none], .bundle),
  ("POST", [some "v1", some "lookup"], .lookup),
  ("POST", [some "v1", some "check", none], .check),
  ("GET", [some "v1", some "lookup", some "matches"], .matches)]

/-! ## What is told (C3) -/

/-- To one without a key that is good, whatever he asks. -/
def nobody : Reply := { status := 401, body :=
  "{\"detail\":\"no key that is good here\",\"error\":\"unauthorized\"}".toUTF8 }

/-- To one who names no route. -/
def nowhere : Reply := { status := 404, body :=
  "{\"detail\":\"no route has this method + path\",\"error\":\"unknown_route\"}".toUTF8 }

def errorValue (code detail : String) : Value :=
  .obj [("detail", .str detail), ("error", .str code)]

def explained : Failure → String
  | .malformed => "the request is none that this route takes"
  | .duplicateKey => "a name is there twice"
  | .unknownKey => "a name is there that this route does not have"
  | .tooLarge => "the request is longer than this route takes"
  | .emptyQuery => "a lookup names one key at least"
  | .unsupportedDigest => "this service does not know the digest's tag"
  | .busy => "there is no room for it now"
  | .missingEntry => "there is no such entry"
  | .missingBundle => "there is no such bundle or piece of one"
  | .noChecker => "the entry has no checker"
  | .checkerBindingMismatch => "the entry has no such revision, or its checker is another one"
  | _ => "the service failed"

/-- A failure as the route's own error. -/
def refusal (route : Route) (failure : Failure) (detail : String := explained failure) :
    Nat × Value :=
  let error := (renderError route failure).getD ⟨500, "internal"⟩
  (error.status, errorValue error.code detail)

/-- The service's own failure, on every route. -/
def broken : Reply :=
  { status := 500, body := print (errorValue "internal" (explained .internal)) }

/-- A reply, with what the record of events says of it. -/
structure Told where
  reply : Reply
  /-- Of the error, `ok` without one. -/
  code : String
  /-- `false`: what the operation gave was no reply of its route. -/
  sound : Bool := true

/-! ## What the service asks of everything outside one request (C4–C7) -/

/-- Beyond what each connection has. -/
structure Need where
  /-- The body is longer than 65,536 bytes. -/
  body : Bool
  /-- It reads collections or entries. -/
  reads : Bool
  /-- Its reply is a file. -/
  transfer : Bool
  /-- A checker's program runs for it. -/
  checks : Bool
  deriving DecidableEq

inductive Operation where
  | health
  | catalog (caller : String) (cursor : Option String) (limit : Nat)
  | entry (id : String) (revision : Option Nat)
  | lookup (ask : Fvapi.Lookup.Ask)
  | matches (caller cursor : String) (limit : Nat)
  /-- An archive by its name, or the piece of this name that its manifest speaks of; or a
  certificate behind an answer of this caller. -/
  | bundle (caller archive : String) (piece : Option String)
  | check (ask : Check.Ask)

/-- What became of an operation. -/
inductive Outcome where
  /-- The reply of its route. -/
  | told (status : Nat) (body : Value)
  /-- The bytes that a name stands for. -/
  | object (bytes : ByteArray)
  /-- There is nothing of that name. -/
  | nothing
  /-- `unsure`: it may be on record all the same. -/
  | failed (error : Value) (unsure : Bool)

/-- What a request comes to that nothing refused: a reply at once, or an operation first. -/
inductive Step where
  | tell (status : Nat) (value : Value)
  | ask (operation : Operation)

def needOf (route : Route) (length : Nat) : Need :=
  ⟨65536 < length, route ∈ [.catalog, .entry, .lookup, .matches], route = .bundle,
    route = .check⟩

structure World (m : Type → Type) where
  /-- The file of the state, read anew. -/
  file : m (Option ByteArray)
  /-- Takes the places, all or none. -/
  room : Need → m Bool
  /-- Of the store, in ms since 1970. -/
  clock : m Nat
  perform : Operation → m Outcome

/-- A request that was let in, as its head tells it. -/
structure Admitted where
  route : Route
  captures : List Bytes
  query : ByteArray
  /-- Health has none. -/
  founder : Option Founder

inductive Verdict where
  | admitted (request : Admitted)
  | refused (told : Told)

/-! ## What a lookup + a check record of their request (C6) -/

/-- The founder may do everything. -/
def scope : ByteArray := "{\"format\":\"fvapi.scope.v1\",\"role\":\"founder\"}".toUTF8

/-- His requests are kept + feed the library. -/
def policy : ByteArray :=
  "{\"feeds_library\":true,\"format\":\"fvapi.policy.v1\",\"retained\":true}".toUTF8

/-- Of a route without captures. -/
def noCaptures : ByteArray := "{\"format\":\"fvapi.captures.v1\"}".toUTF8

def textOf? (value : Value) (name : String) : Option String :=
  (value.get? name).bind Value.asStr?

/-- The bytes that came + who sent them, when: a command's `context`, what it names. -/
def recordOf (hash : Store.Hash) (founder : Founder) (route mode : String)
    (captures query body : ByteArray) (now : Nat) : Value × List Store.Session.Source :=
  let blob (bytes : ByteArray) := Store.blobValue ⟨hash bytes, bytes.size⟩
  let content := Store.encodeRecord .requestContent (.object [("caller_id", .str founder.caller),
    ("route", .str route), ("body_mode", .str mode), ("captures", blob captures),
    ("query", blob query), ("body", blob body)])
  (.object [
      ("actor", .object [("caller_id", .str founder.caller), ("principal", .str founder.caller),
        ("credential_id", .str founder.id), ("scope", blob scope), ("policy", blob policy)]),
      ("received_ms", .int now),
      ("content", Store.refValue ⟨.requestContent, hash content, content.size⟩)],
    [.blob body, .blob scope, .blob policy, .blob captures, .blob query,
      .record .requestContent content])

/-- `keys` = the body as the route reads it. -/
def askOf (hash : Store.Hash) (founder : Founder) (query body : ByteArray) (keys : Value)
    (limit now : Nat) : Fvapi.Lookup.Ask :=
  let (context, sources) := recordOf hash founder "lookup" "json" noCaptures query body now
  { keys := ⟨textOf? keys "spec_id", textOf? keys "artifact_sha256",
      textOf? keys "statement_digest"⟩
    limit, context, sources }

/-- What stands in the path is on record as it came, an entry's name or not. -/
def capturesOf (id : String) : ByteArray :=
  print (.object [("format", .str "fvapi.captures.v1"), ("id", .str id)])

/-- `segment` = the path's, `id` = it where it can be an entry's name; `wire` = the query as the
route reads it. -/
def checkOf (hash : Store.Hash) (founder : Founder) (segment : String) (id : Option String)
    (query body : ByteArray) (wire : Value) (now : Nat) : Check.Ask :=
  let (context, sources) :=
    recordOf hash founder "check" "bytes" (capturesOf segment) query body now
  { id, input := body, context, sources
    spec := (textOf? wire "spec").getD ""
    revision := (((wire.get? "revision").bind Value.asInt?).getD 0).toNat }

end Fvapi.Serve
