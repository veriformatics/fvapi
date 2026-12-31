import Fvapi.Http.Machine
import Fvapi.Serve.Types

/-! What becomes of one request, + of a connection's requests one after the other (contract
`docs/contracts/U7-server.md` parts A + C). Pure, or over a `World` in any monad: the program runs
it over the machine, the claims over a written record. -/
namespace Fvapi.Serve

open Fvapi.Http Fvapi.Json
open Fvapi.Wire hiding Bytes

/-! ## Who asks (A4) -/

/-- Each byte as the character of its number. -/
def charsOf (text : Bytes) : List Char := text.map fun b => Char.ofNat b.toNat

def Key.read (text : Bytes) : Option Key :=
  let chars := charsOf text
  let key : Key := ⟨.ofList ((chars.drop 6).take 12), .ofList (chars.drop 19)⟩
  if (Hex 12 key.id ∧ Hex 64 key.secret) ∧ key.text = text then some key else none

def Founder.read (text : ByteArray) : Option Founder :=
  match decode text with
  | .error _ => none
  | .ok value =>
    let named (name : String) := (textOf? value name).getD ""
    let founder : Founder := ⟨named "caller_id", named "store_id", named "id",
      named "key_sha256", (((value.get? "created_ms").bind Value.asInt?).getD 0).toNat⟩
    if (Hex 32 founder.caller ∧ Hex 32 founder.store ∧ Hex 12 founder.id ∧
        Hex 64 founder.digest ∧ founder.created ≤ 9007199254740991) ∧ founder.text = text then
      some founder
    else none

/-- The key that a request brings: its one `authorization`, `Bearer`, spaces, the key. -/
def shown (head : Head) : Option Key :=
  match head.values "authorization" with
  | [value] =>
    let rest := value.drop 6
    if lower (value.take 6) = ascii "bearer" ∧ rest.head? = some 32 then
      Key.read (rest.dropWhile (· = 32))
    else none
  | _ => none

/-- `house`: the caller + the store of the running service. -/
def grant (hash : Store.Hash) (house : String × String) (file : Option ByteArray) (head : Head) :
    Option Founder :=
  match shown head, file.bind Founder.read with
  | some key, some founder =>
    if (founder.caller, founder.store) = house ∧ founder.id = key.id ∧
        (hash key.text.toByteArray).hex = founder.digest then some founder
    else none
  | _, _ => none

/-! ## Where it goes (C1) -/

/-- Up to the first `?`. -/
def pathOf (target : Bytes) : Bytes := target.takeWhile (· != 63)

/-- Behind the first `?`. -/
def queryOf (target : Bytes) : Bytes := (target.dropWhile (· != 63)).drop 1

/-- The captures, where the segments fit the pattern. -/
def fits : List (Option String) → List Bytes → Option (List Bytes)
  | [], [] => some []
  | some word :: pattern, segment :: segments =>
    if segment = ascii word then fits pattern segments else none
  | none :: pattern, segment :: segments =>
    if segment = [] then none else (fits pattern segments).map (segment :: ·)
  | _, _ => none

def find (head : Head) : Option (Route × List Bytes) :=
  match (pathOf head.target).splitOn 47 with
  | [] :: segments => routes.findSome? fun (method, pattern, route) =>
    if head.method = ascii method then (fits pattern segments).map (route, ·) else none
  | _ => none

/-! ## What the head decides (C2) -/

/-- Of the request's own order: its query's syntax, a name twice, then a body that the route refuses
by its length alone. -/
def early (route : Route) (query : ByteArray) (length : Nat) : Option Failure :=
  match parseQuery query with
  | .error failure => some failure
  | .ok _ => match (routeTable route).requestMode with
    | .none => if length = 0 then none else some .malformed
    | .bytes => if length ≤ 65536 then none else some .tooLarge
    | .json => if length ≤ 1048576 then none else some .tooLarge

/-! ## What it asks for (C4, C6) -/

def numberOf? (value : Value) (name : String) : Option Nat :=
  ((value.get? name).bind Value.asInt?).map Int.toNat

/-- A capture that can be an entry's name. -/
def named? : List Bytes → Option String
  | [segment] => do
    let id ← String.fromUTF8? segment.toByteArray
    if ScalarAccepts .ident (.str id) then some id else none
  | _ => none

/-- A capture that can be the name of bytes: a SHA-256 in small hex digits. -/
def digest? (segment : Bytes) : Option String := do
  let name ← String.fromUTF8? segment.toByteArray
  if Hex 64 name then some name else none

def stepOf (hash : Store.Hash) (request : Admitted) (wire : Wire.Request) (body : ByteArray)
    (now : Nat) : Step :=
  let limit := (numberOf? wire.query "limit").getD 100
  let cursor := textOf? wire.query "cursor"
  match request.route, request.founder, wire.body with
  | .health, _, _ => .ask .health
  | .me, some founder, _ => .tell 200 (.obj [("caller_id", .str founder.caller)])
  | .catalog, some founder, _ => .ask (.catalog founder.caller cursor limit)
  | .entry, some _, _ => match named? request.captures with
    | some id => .ask (.entry id (numberOf? wire.query "revision"))
    | none => let (status, value) := refusal .entry .missingEntry; .tell status value
  | .bundle, some founder, _ => match request.captures.map digest? with
    | [some archive] => .ask (.bundle founder.caller archive none)
    | [some archive, some piece] => .ask (.bundle founder.caller archive (some piece))
    | _ => let (status, value) := refusal .bundle .missingBundle; .tell status value
  | .lookup, some founder, .json keys =>
    .ask (.lookup (askOf hash founder request.query body keys limit now))
  | .check, some founder, _ =>
    let segment := String.ofList (charsOf (request.captures.headD []))
    .ask (.check (checkOf hash founder segment (named? request.captures) request.query body
      wire.query now))
  | .matches, some founder, _ => .ask (.matches founder.caller (cursor.getD "") limit)
  | route, _, _ => let (status, value) := refusal route .internal; .tell status value

/-! ## What is told (C3, C4) -/

/-- The store's refusals behind which the same request may go through later. -/
def passing : List String := ["busy", "closed", "unavailable", "entropy_unavailable", "stale_basis"]

/-- `cursor`: the request brought one. -/
def conclude (route : Route) (cursor : Bool) : Outcome → Nat × Value
  | .told status value => (status, value)
  | .object _ => refusal route .internal
  | .nothing => refusal route (if route = .bundle then .missingBundle else .missingEntry)
  | .failed error unsure =>
    let tag := (textOf? error "tag").getD ""
    if unsure then refusal route .internal "the service failed; the operation may be on record"
    else if tag ∈ passing then refusal route .busy
    else if cursor ∧ tag = "invalid" then
      refusal route .malformed "this route has no such cursor, or has it no longer"
    else refusal route .internal

/-- A client of the page takes this reply for one of the route's. -/
def conforms (route : Route) (status : Nat) (value : Value) : Bool :=
  match value, responseTable route status with
  | .obj members, some table =>
    ¬(route = .bundle ∧ status = 200) ∧ valid (.obj members) ∧
      featureNames? (.obj members) = some [] ∧ HasShape table.schema (.obj members) ∧
      HasRefinements table.schema (.obj members)
  | _, _ => false

/-- What no client would take is not sent: a finding. -/
def send (route : Route) (made : Nat × Value) : Told :=
  if conforms route made.1 made.2 then
    ⟨{ status := made.1, body := print made.2 }, (textOf? made.2 "error").getD "ok", true⟩
  else { reply := broken, code := "internal", sound := false }

/-- The bytes that a name stands for: any others are a finding. The name = the last capture. -/
def hand (hash : Store.Hash) (request : Admitted) (bytes : ByteArray) : Told :=
  if request.route = .bundle ∧ request.captures.getLast? = some (ascii (hash bytes).hex) then
    { reply := { status := 200, body := bytes, kind := .octets }, code := "ok" }
  else { reply := broken, code := "internal", sound := false }

/-! ## A request, in the order of C2 -/

section

variable {m : Type → Type} [Monad m]

/-- Behind the grant. -/
def admit (world : World m) (head : Head) (length : Nat) (founder : Option Founder) :
    m Verdict :=
  match find head with
  | none => return .refused { reply := nowhere, code := "unknown_route" }
  | some (route, captures) =>
    let query := (queryOf head.target).toByteArray
    match early route query length with
    | some failure => return .refused (send route (refusal route failure))
    | none => do
      if ← world.room (needOf route length) then
        return .admitted ⟨route, captures, query, founder⟩
      else return .refused (send route (refusal route .busy))

/-- May the body come that this head speaks of? -/
def judge (hash : Store.Hash) (house : String × String) (world : World m) (head : Head)
    (length : Nat) : m Verdict := do
  if head.method = ascii "GET" ∧ pathOf head.target = ascii "/v1/health" then
    admit world head length none
  else match grant hash house (← world.file) head with
    | none => return .refused { reply := nobody, code := "unauthorized" }
    | some founder => admit world head length (some founder)

def run (hash : Store.Hash) (world : World m) (request : Admitted) (body : ByteArray) :
    m Told := do
  match decideRequest request.route request.query body with
  | .error failure => return send request.route (refusal request.route failure)
  | .ok wire =>
    match stepOf hash request wire body (← world.clock) with
    | .tell status value => return send request.route (status, value)
    | .ask operation =>
      let cursor := (wire.query.get? "cursor").isSome
      match ← world.perform operation with
      | .object bytes => return hand hash request bytes
      | outcome => return send request.route (conclude request.route cursor outcome)

end

/-! ## The requests of a connection, one after the other -/

/-- What answers them. `Held` = what is kept of a request from its verdict to its reply's end. -/
structure Service (m : Type → Type) (Held : Type) where
  /-- A reply = refused. -/
  judge : Head → (length : Nat) → m (Held × Option Reply)
  run : Held → ByteArray → m (Held × Reply)
  /-- No request comes behind the one in hand. -/
  stopping : m Bool

/-- A request that has its verdict. -/
structure Hand (Held : Type) where
  held : Held
  /-- Its reply is made. -/
  done : Bool

section

variable {m : Type → Type} [Monad m]

/-- Where the machine wants the service: a head gets its verdict, a request that was let in its
reply. -/
def Service.answer {Held : Type} (service : Service m Held) (turn : Turn)
    (hand : Option (Hand Held)) : m (Turn × Option (Hand Held)) := do
  let made (held : Held) (reply : Reply) : m (Turn × Option (Hand Held)) := do
    let last := reply.last || (← service.stopping)
    return (turn.answered (.reply { reply with last }), some ⟨held, true⟩)
  match turn.want, hand with
  | .judge head length, _ =>
    match ← service.judge head length with
    | (held, none) => return (turn.answered .take, some ⟨held, false⟩)
    | (held, some reply) => made held reply
  | .run _ body, some hand =>
    let (held, reply) ← service.run hand.held body
    made held reply
  | .run _ _, none => return (ending .empty, none)
  | _, _ => return (turn, hand)

/-- What becomes of a request, from its verdict on. -/
structure Case where
  /-- As it was let in. -/
  request : Option Admitted := none
  told : Option Told := none

/-- The service itself; what the program keeps on record beside it = `Fvapi.Serve.House`. -/
def plain (hash : Store.Hash) (house : String × String) (world : World m) (stopping : m Bool) :
    Service m Case where
  judge head length := do
    match ← judge hash house world head length with
    | .admitted request => return ({ request := some request }, none)
    | .refused told => return ({ told := some told }, some told.reply)
  run case body := do
    match case.request with
    | some request =>
      let told ← run hash world request body
      return ({ case with told := some told }, told.reply)
    | none => return (case, broken)
  stopping

end

end Fvapi.Serve
