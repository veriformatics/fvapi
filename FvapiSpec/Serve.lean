import Fvapi.Serve.Types
import FvapiSpec.Http
import FvapiSpec.Json
import FvapiSpec.Lookup
import FvapiSpec.Wire

/-! Who may ask, where a request goes, what becomes of it, all of it on one connection (contract
`docs/contracts/U7-server.md` parts A + C, § 0). -/
namespace FvapiSpec.Serve

open Fvapi.Http Fvapi.Json Fvapi.Serve
open Fvapi.Wire hiding Bytes
open FvapiSpec.Json (Valid)

/-! ## Who may ask (A4) -/

/-- The head shows this key: in its one `authorization` field, behind `Bearer` in any case + one
space or more. -/
def Shows (head : Head) (key : Key) : Prop :=
  key.Fine ∧ ∃ scheme spaces, head.values "authorization" = [scheme ++ spaces ++ key.text] ∧
    lower scheme = ascii "bearer" ∧ spaces ≠ [] ∧ ∀ b ∈ spaces, b = 32

/-- The file is a whole one, names the caller + the store of the running service, + its digest is
that of the key that the head shows. -/
structure Granted (hash : Fvapi.Store.Hash) (house : String × String) (file : Option ByteArray)
    (head : Head) (founder : Founder) : Prop where
  file : file = some founder.text
  fine : founder.Fine
  running : (founder.caller, founder.store) = house
  key : ∃ key, Shows head key ∧ key.id = founder.id ∧
    (hash key.text.toByteArray).hex = founder.digest

/-! ## Where a request goes (C1) -/

/-- The first `?` parts the target, if it has one. -/
def Splits (target path query : Bytes) : Prop :=
  63 ∉ path ∧ (target = path ++ 63 :: query ∨ (target = path ∧ query = []))

/-- These segments fit the pattern; `captures` = the ones for which it has no word. -/
inductive Fits : List (Option String) → List Bytes → List Bytes → Prop
  | done : Fits [] [] []
  | word {word : String} {pattern : List (Option String)} {segments captures : List Bytes} :
      Fits pattern segments captures →
      Fits (some word :: pattern) (ascii word :: segments) captures
  | capture {segment : Bytes} {pattern : List (Option String)} {segments captures : List Bytes} :
      segment ≠ [] → Fits pattern segments captures →
      Fits (none :: pattern) (segment :: segments) (segment :: captures)

/-- The method + the path are this row's; a slash stands before each segment + in none. -/
def Row (head : Head) (path : Bytes) (row : String × List (Option String) × Route)
    (captures : List Bytes) : Prop :=
  head.method = ascii row.1 ∧ ∃ segments, Fits row.2.1 segments captures ∧
    (∀ segment ∈ segments, 47 ∉ segment) ∧ path = segments.flatMap (47 :: ·)

/-- The first row that fits. -/
inductive Finds (head : Head) (path : Bytes) : Option (Route × List Bytes) → Prop
  | found {before after : List (String × List (Option String) × Route)}
      {row : String × List (Option String) × Route} {captures : List Bytes} :
      routes = before ++ row :: after → Row head path row captures →
      (∀ other ∈ before, ∀ captures, ¬Row head path other captures) →
      Finds head path (some (row.2.2, captures))
  | nowhere : (∀ row ∈ routes, ∀ captures, ¬Row head path row captures) →
      Finds head path none

/-! ## What the head alone refuses (C2) -/

/-- The query's own faults, then a body that no request of this route has. -/
inductive Early (route : Route) (query : ByteArray) (length : Nat) : Option Failure → Prop
  | query {failure : Failure} : FvapiSpec.Wire.QueryStage query (.error failure) →
      Early route query length (some failure)
  | noBody {pairs : List (String × String)} : FvapiSpec.Wire.QueryStage query (.ok pairs) →
      (FvapiSpec.Wire.reviewedTable route).requestMode = .none → 0 < length →
      Early route query length (some .malformed)
  | longBytes {pairs : List (String × String)} : FvapiSpec.Wire.QueryStage query (.ok pairs) →
      (FvapiSpec.Wire.reviewedTable route).requestMode = .bytes → 65536 < length →
      Early route query length (some .tooLarge)
  | longJson {pairs : List (String × String)} : FvapiSpec.Wire.QueryStage query (.ok pairs) →
      (FvapiSpec.Wire.reviewedTable route).requestMode = .json → 1048576 < length →
      Early route query length (some .tooLarge)
  | fine {pairs : List (String × String)} : FvapiSpec.Wire.QueryStage query (.ok pairs) →
      length ≤ (match (FvapiSpec.Wire.reviewedTable route).requestMode with
        | .none => 0 | .bytes => 65536 | .json => 1048576) →
      Early route query length none

/-! ## What a request means (C4, C6) -/

/-- Bytes by their digest + their size. -/
def blob (hash : Fvapi.Store.Hash) (bytes : ByteArray) : Value :=
  FvapiSpec.Store.blobValue ⟨⟨(hash bytes).hex⟩, bytes.size⟩

/-- On record go the one who asks, by his key, as what; when it was; what stands in the path
(`captures`); the very bytes that came, on this route a body of this kind. -/
def Records (hash : Fvapi.Store.Hash) (founder : Founder) (route mode : String)
    (captures query body : ByteArray) (now : Nat) (context : Value)
    (sources : List Fvapi.Store.Session.Source) : Prop :=
  ∃ content : ByteArray,
    content.data.toList = FvapiSpec.Json.canonical (FvapiSpec.Store.makeEnvelope .requestContent
      (FvapiSpec.Store.jsonObject [("caller_id", .str founder.caller), ("route", .str route),
        ("body_mode", .str mode), ("captures", blob hash captures), ("query", blob hash query),
        ("body", blob hash body)])) ∧
    context = FvapiSpec.Store.jsonObject [
      ("actor", FvapiSpec.Store.jsonObject [("caller_id", .str founder.caller),
        ("principal", .str founder.caller), ("credential_id", .str founder.id),
        ("scope", blob hash scope), ("policy", blob hash policy)]),
      ("received_ms", .int now),
      ("content", FvapiSpec.Store.refValue
        ⟨.requestContent, ⟨(hash content).hex⟩, content.size⟩)] ∧
    sources = [.blob body, .blob scope, .blob policy, .blob captures, .blob query,
      .record .requestContent content]

/-- This lookup asks for the keys + the limit of the request (`keys` = the body as the route reads
it). -/
structure Brings (hash : Fvapi.Store.Hash) (founder : Founder) (query body : ByteArray)
    (keys : Value) (limit now : Nat) (ask : Fvapi.Lookup.Ask) : Prop where
  spec : keys.get? "spec_id" = ask.keys.spec.map Value.str
  artifact : keys.get? "artifact_sha256" = ask.keys.artifact.map Value.str
  statement : keys.get? "statement_digest" = ask.keys.statement.map Value.str
  limit : ask.limit = limit
  record : Records hash founder "lookup" "json" noCaptures query body now ask.context ask.sources

/-- This check asks about the very bytes of the body: the checker of the entry that the path names,
if that can be an entry's name, with the specification + the revision of the query. The path's
segment goes on record as it came, a character for each byte. -/
structure Checks (hash : Fvapi.Store.Hash) (founder : Founder) (segment : Bytes)
    (query body : ByteArray) (named : Value) (now : Nat) (ask : Fvapi.Check.Ask) : Prop where
  id : ∀ id, ask.id = some id ↔
    id.toUTF8.data.toList = segment ∧ FvapiSpec.Wire.ScalarDenotes .ident (.str id)
  spec : named.get? "spec" = some (.str ask.spec)
  revision : named.get? "revision" = some (.int ask.revision)
  input : ask.input = body
  record : ∃ (name : String) (captures : ByteArray),
    name.toList.map Char.toNat = segment.map UInt8.toNat ∧
    captures.data.toList = FvapiSpec.Json.canonical (FvapiSpec.Store.jsonObject
      [("format", .str "fvapi.captures.v1"), ("id", .str name)]) ∧
    Records hash founder "check" "bytes" captures query body now ask.context ask.sources

/-- What a request that the page's relation takes (`wire`) comes to on its route. -/
inductive Means (hash : Fvapi.Store.Hash) (request : Admitted) (body : ByteArray)
    (wire : Fvapi.Wire.Request) (now : Nat) : Step → Prop
  | health : request.route = .health → Means hash request body wire now (.ask .health)
  | me {founder : Founder} : request.route = .me → request.founder = some founder →
      Means hash request body wire now (.tell 200 (.obj [("caller_id", .str founder.caller)]))
  | catalog {founder : Founder} {cursor : Option String} {limit : Nat} :
      request.route = .catalog → request.founder = some founder →
      wire.query.get? "cursor" = cursor.map Value.str →
      wire.query.get? "limit" = some (.int limit) → 1 ≤ limit → limit ≤ 1000 →
      Means hash request body wire now (.ask (.catalog founder.caller cursor limit))
  | entry {id : String} {revision : Option Nat} : request.route = .entry →
      request.captures = [id.toUTF8.data.toList] → FvapiSpec.Wire.ScalarDenotes .ident (.str id) →
      wire.query.get? "revision" = revision.map (fun number => .int number) →
      Means hash request body wire now (.ask (.entry id revision))
  /-- Bytes that are no name of an entry name none. -/
  | noEntry {segment : Bytes} : request.route = .entry → request.captures = [segment] →
      (∀ id : String, id.toUTF8.data.toList = segment →
        ¬FvapiSpec.Wire.ScalarDenotes .ident (.str id)) →
      Means hash request body wire now
        (.tell (refusal .entry .missingEntry).1 (refusal .entry .missingEntry).2)
  | lookup {founder : Founder} {keys : Value} {limit : Nat} {ask : Fvapi.Lookup.Ask} :
      request.route = .lookup → request.founder = some founder → wire.body = .json keys →
      wire.query.get? "limit" = some (.int limit) → 1 ≤ limit → limit ≤ 1000 →
      Brings hash founder request.query body keys limit now ask →
      Means hash request body wire now (.ask (.lookup ask))
  | matches {founder : Founder} {cursor : String} {limit : Nat} : request.route = .matches →
      request.founder = some founder → wire.query.get? "cursor" = some (.str cursor) →
      wire.query.get? "limit" = some (.int limit) → 1 ≤ limit → limit ≤ 1000 →
      Means hash request body wire now (.ask (.matches founder.caller cursor limit))
  | check {founder : Founder} {segment : Bytes} {ask : Fvapi.Check.Ask} : request.route = .check →
      request.founder = some founder → request.captures = [segment] →
      Checks hash founder segment request.query body wire.query now ask →
      Means hash request body wire now (.ask (.check ask))
  | archive {founder : Founder} {archive : String} : request.route = .bundle →
      request.founder = some founder → request.captures = [ascii archive] → Hex 64 archive →
      Means hash request body wire now (.ask (.bundle founder.caller archive none))
  | piece {founder : Founder} {archive piece : String} : request.route = .bundle →
      request.founder = some founder → request.captures = [ascii archive, ascii piece] →
      Hex 64 archive → Hex 64 piece →
      Means hash request body wire now (.ask (.bundle founder.caller archive (some piece)))
  /-- What is no SHA-256 in small hex digits is the name of no bytes. -/
  | noBundle {segment : Bytes} : request.route = .bundle → segment ∈ request.captures →
      (∀ name, Hex 64 name → ascii name ≠ segment) →
      Means hash request body wire now
        (.tell (refusal .bundle .missingBundle).1 (refusal .bundle .missingBundle).2)

/-! ## What an outcome means for the one who asked (C4; `docs/contracts/U8-bundles.md` C2) -/

/-- The bytes that a name stands for go out as they are where their SHA-256 is that name, the last
one of the path; else none of them does: the service's own failure. -/
inductive Hands (hash : Fvapi.Store.Hash) (request : Admitted) (bytes : ByteArray) : Told → Prop
  | own {before : List Bytes} : request.route = .bundle →
      request.captures = before ++ [ascii (hash bytes).hex] →
      Hands hash request bytes
        { reply := { status := 200, body := bytes, kind := .octets }, code := "ok" }
  | finding : (request.route = .bundle →
        ∀ before, request.captures ≠ before ++ [ascii (hash bytes).hex]) →
      Hands hash request bytes { reply := broken, code := "internal", sound := false }

/-- The store's refusals behind which the same request may go through later. -/
def Passing (error : Value) : Prop :=
  ∃ tag ∈ ["busy", "closed", "unavailable", "entropy_unavailable", "stale_basis"],
    error.get? "tag" = some (.str tag)

/-- `cursor`: the request brought one. -/
inductive Concludes (route : Route) (cursor : Prop) : Outcome → Nat × Value → Prop
  | told {status : Nat} {value : Value} :
      Concludes route cursor (.told status value) (status, value)
  | nothing : route ≠ .bundle → Concludes route cursor .nothing (refusal route .missingEntry)
  | noBundle : route = .bundle → Concludes route cursor .nothing (refusal route .missingBundle)
  /-- No word that invites a repetition. -/
  | unsure {error : Value} : Concludes route cursor (.failed error true)
      (refusal route .internal "the service failed; the operation may be on record")
  | passing {error : Value} : Passing error →
      Concludes route cursor (.failed error false) (refusal route .busy)
  | noCursor {error : Value} : cursor → error.get? "tag" = some (.str "invalid") →
      Concludes route cursor (.failed error false)
        (refusal route .malformed "this route has no such cursor, or has it no longer")
  | failed {error : Value} : ¬Passing error →
      ¬(cursor ∧ error.get? "tag" = some (.str "invalid")) →
      Concludes route cursor (.failed error false) (refusal route .internal)

/-! ## What is sent (C3) -/

/-- The value has its canonical text, + a client of the page takes that text for a reply of the
route: he finds the members in it that he knows. -/
def Reads (route : Route) (status : Nat) (value : Value) : Prop :=
  Valid value ∧
    ∃ read, FvapiSpec.Wire.ResponseOutcome route status (print value) (.ok (.json read))

/-- What a mapping gave goes out where a client reads it; else the service's own failure does. -/
inductive Sends (route : Route) : Nat × Value → Told → Prop
  | own {status : Nat} {value : Value} : Reads route status value →
      Sends route (status, value) ⟨{ status, body := print value },
        (textOf? value "error").getD "ok", true⟩
  | finding {status : Nat} {value : Value} : ¬Reads route status value →
      Sends route (status, value) { reply := broken, code := "internal", sound := false }

/-! ## A request in its order (C2) -/

/-- What everything outside answers during one request. -/
structure Script where
  file : Option ByteArray
  room : Bool
  clock : Nat
  outcome : Outcome

inductive Call where
  | file
  | room (need : Need)
  | clock
  | perform (operation : Operation)

/-- Answers by the script + writes every call down behind the ones before it. -/
def scripted (script : Script) : World (StateM (List Call)) where
  file := do modify (· ++ [.file]); return script.file
  room need := do modify (· ++ [.room need]); return script.room
  clock := do modify (· ++ [.clock]); return script.clock
  perform operation := do modify (· ++ [.perform operation]); return script.outcome

/-- Any one is let in to health, any other request with its founder; the calls that it took. -/
inductive Enters (hash : Fvapi.Store.Hash) (house : String × String) (script : Script)
    (head : Head) (path : Bytes) : Option Founder → List Call → Prop
  | health : head.method = ascii "GET" → path = ascii "/v1/health" →
      Enters hash house script head path none []
  | founder {founder : Founder} : ¬(head.method = ascii "GET" ∧ path = ascii "/v1/health") →
      Granted hash house script.file head founder →
      Enters hash house script head path (some founder) [.file]

/-- The verdict on a head + every call that was made for it: the first refusal counts, nothing is
called behind it. -/
inductive Judges (hash : Fvapi.Store.Hash) (house : String × String) (script : Script)
    (head : Head) (length : Nat) : Verdict → List Call → Prop
  | nobody {path query : Bytes} : Splits head.target path query →
      ¬(head.method = ascii "GET" ∧ path = ascii "/v1/health") →
      (∀ founder, ¬Granted hash house script.file head founder) →
      Judges hash house script head length
        (.refused { reply := nobody, code := "unauthorized" }) [.file]
  | nowhere {path query : Bytes} {founder : Option Founder} {calls : List Call} :
      Splits head.target path query → Enters hash house script head path founder calls →
      Finds head path none →
      Judges hash house script head length
        (.refused { reply := nowhere, code := "unknown_route" }) calls
  | early {path query : Bytes} {founder : Option Founder} {calls : List Call} {route : Route}
      {captures : List Bytes} {failure : Failure} {told : Told} :
      Splits head.target path query → Enters hash house script head path founder calls →
      Finds head path (some (route, captures)) →
      Early route query.toByteArray length (some failure) →
      Sends route (refusal route failure) told →
      Judges hash house script head length (.refused told) calls
  | full {path query : Bytes} {founder : Option Founder} {calls : List Call} {route : Route}
      {captures : List Bytes} {told : Told} :
      Splits head.target path query → Enters hash house script head path founder calls →
      Finds head path (some (route, captures)) → Early route query.toByteArray length none →
      script.room = false → Sends route (refusal route .busy) told →
      Judges hash house script head length (.refused told) (calls ++ [.room (needOf route length)])
  | admitted {path query : Bytes} {founder : Option Founder} {calls : List Call} {route : Route}
      {captures : List Bytes} :
      Splits head.target path query → Enters hash house script head path founder calls →
      Finds head path (some (route, captures)) → Early route query.toByteArray length none →
      script.room = true →
      Judges hash house script head length (.admitted ⟨route, captures, query.toByteArray, founder⟩)
        (calls ++ [.room (needOf route length)])

/-- The reply to a request that was let in + every call that was made for it: a request that the
page's relation refuses calls nothing; any other one takes one time + at most one operation. -/
inductive Runs (hash : Fvapi.Store.Hash) (script : Script) (request : Admitted)
    (body : ByteArray) : Told → List Call → Prop
  | refused {failure : Failure} {told : Told} :
      FvapiSpec.Wire.RequestOutcome request.route request.query body (.error failure) →
      Sends request.route (refusal request.route failure) told →
      Runs hash script request body told []
  | told {wire : Fvapi.Wire.Request} {status : Nat} {value : Value} {told : Told} :
      FvapiSpec.Wire.RequestOutcome request.route request.query body (.ok wire) →
      Means hash request body wire script.clock (.tell status value) →
      Sends request.route (status, value) told → Runs hash script request body told [.clock]
  | asked {wire : Fvapi.Wire.Request} {operation : Operation} {made : Nat × Value}
      {told : Told} :
      FvapiSpec.Wire.RequestOutcome request.route request.query body (.ok wire) →
      Means hash request body wire script.clock (.ask operation) →
      Concludes request.route ((wire.query.get? "cursor").isSome) script.outcome made →
      Sends request.route made told →
      Runs hash script request body told [.clock, .perform operation]
  | handed {wire : Fvapi.Wire.Request} {operation : Operation} {bytes : ByteArray} {told : Told} :
      FvapiSpec.Wire.RequestOutcome request.route request.query body (.ok wire) →
      Means hash request body wire script.clock (.ask operation) →
      script.outcome = .object bytes → Hands hash request bytes told →
      Runs hash script request body told [.clock, .perform operation]

/-! ## From the bytes of a connection to the calls (§ 0) -/

/-- What everything outside does while one request is in hand. -/
structure Moment extends Script where
  /-- The service ends: no request comes behind this one. -/
  stopping : Bool

/-- A reply as the connection has it. -/
def Moment.reply (moment : Moment) (told : Told) : Answer :=
  .reply { told.reply with last := told.reply.last || moment.stopping }

/-- The service's answers to the requests in these bytes, one after the other, each to what their
story wants then, + every call that was made for them; one moment for each request. The last one =
the request that was let in + has no reply yet. -/
inductive Serves (hash : Fvapi.Store.Hash) (house : String × String) (input : Bytes) :
    List Moment → List Answer → List Call → Option Admitted → Prop
  | start : Serves hash house input [] [] [] none
  | refuses {moments : List Moment} {answers : List Answer} {calls more : List Call}
      {before : Option Admitted} {said : Bytes} {head : Head} {length : Nat} {moment : Moment}
      {told : Told} : Serves hash house input moments answers calls before →
      FvapiSpec.Http.Story input answers said (.judge head length) →
      Judges hash house moment.toScript head length (.refused told) more →
      Serves hash house input (moments ++ [moment]) (answers ++ [moment.reply told])
        (calls ++ more) none
  | letsIn {moments : List Moment} {answers : List Answer} {calls more : List Call}
      {before : Option Admitted} {said : Bytes} {head : Head} {length : Nat} {moment : Moment}
      {request : Admitted} : Serves hash house input moments answers calls before →
      FvapiSpec.Http.Story input answers said (.judge head length) →
      Judges hash house moment.toScript head length (.admitted request) more →
      Serves hash house input (moments ++ [moment]) (answers ++ [.take]) (calls ++ more)
        (some request)
  | replies {moments : List Moment} {answers : List Answer} {calls more : List Call}
      {said : Bytes} {head : Head} {body : ByteArray} {moment : Moment} {request : Admitted}
      {told : Told} :
      Serves hash house input (moments ++ [moment]) answers calls (some request) →
      FvapiSpec.Http.Story input answers said (.run head body) →
      Runs hash moment.toScript request body told more →
      Serves hash house input (moments ++ [moment]) (answers ++ [moment.reply told])
        (calls ++ more) none

/-- What keeps a connection together with the service: how it begins, what a state says + wants,
what follows on bytes, what follows where the service is wanted. -/
structure Server (State : Type) where
  start : State
  say : State → ByteArray
  want : State → Want
  received : State → ByteArray → State
  served : World (StateM (List Call)) → (stopping : Bool) → State → StateM (List Call) State

/-- What can have come about: bytes as they were asked for, cut anyhow; for each head a moment of
its own, in which everything outside does what it will. `asked` = how often the service was wanted
so far. -/
inductive Lives {State : Type} (server : Server State) :
    Bytes → List Moment → (asked : Nat) → Bytes → List Call → State → Prop
  | start : Lives server [] [] 0 (server.say server.start).data.toList [] server.start
  | received {input told : Bytes} {moments : List Moment} {asked : Nat} {calls : List Call}
      {state : State} {phase : Phase} {piece : ByteArray} :
      Lives server input moments asked told calls state →
      server.want state = .receive phase → 0 < piece.size → piece.size ≤ phase.most →
      Lives server (input ++ piece.data.toList) moments asked
        (told ++ (server.say (server.received state piece)).data.toList) calls
        (server.received state piece)
  | judged {input told : Bytes} {moments : List Moment} {asked : Nat} {calls more : List Call}
      {state next : State} {head : Head} {length : Nat} {moment : Moment} :
      Lives server input moments asked told calls state →
      server.want state = .judge head length →
      (server.served (scripted moment.toScript) moment.stopping state).run [] = (next, more) →
      Lives server input (moments ++ [moment]) (asked + 1)
        (told ++ (server.say next).data.toList) (calls ++ more) next
  | ran {input told : Bytes} {moments : List Moment} {asked : Nat} {calls more : List Call}
      {state next : State} {head : Head} {body : ByteArray} {moment : Moment} :
      Lives server input (moments ++ [moment]) asked told calls state →
      server.want state = .run head body →
      (server.served (scripted moment.toScript) moment.stopping state).run [] = (next, more) →
      Lives server input (moments ++ [moment]) (asked + 1)
        (told ++ (server.say next).data.toList) (calls ++ more) next

end FvapiSpec.Serve
