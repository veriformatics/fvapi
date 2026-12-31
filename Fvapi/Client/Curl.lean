import Fvapi.Client.Settings
import Fvapi.Version
import Fvapi.Wire.Decide

/-! One request = one run of curl, everything on its standard input (contract U9 B). -/
namespace Fvapi.Client

open Fvapi.Bundle (Bytes)

/-- One request to the service: the wire's route, its path below the origin with its query, its
body, the most bytes that its answer may have (B4). -/
structure Request where
  route : Wire.Route
  path : String
  body : Option Bytes := none
  most : Nat := 8388608

namespace Curl

abbrev Option' := String × Option String

/-- What a request's body is. -/
def media : Wire.Route → String
  | .check => "application/octet-stream"
  | _ => "application/json"

/-- B2, in this order. -/
def options (service : Service) (request : Request) : List Option' :=
  [("url", some (service.origin.text ++ request.path)),
    ("proto", some (if service.origin.secure then "=https" else "=http")),
    ("http1.1", none), ("noproxy", some "*")] ++
  (if service.origin.secure then
    ("tlsv1.2", none) :: (if service.authority.isSome then
      [("cacert", some "ca.pem"), ("capath", some "none")] else [])
  else []) ++
  [("header", some ("Authorization: Bearer " ++ service.key))] ++
  (if request.body.isSome then [("header", some ("Content-Type: " ++ media request.route)),
    ("header", some "Expect:"), ("data-binary", some "@body")] else []) ++
  [("user-agent", some ("fvapi/" ++ version)), ("connect-timeout", some "10"),
    ("max-time", some "900"), ("speed-limit", some "1024"),
    ("speed-time", some (if request.route = .check then "170" else "30")),
    ("max-filesize", some (toString request.most)), ("output", some "-"),
    ("write-out", some "%{http_code}"), ("silent", none), ("show-error", none), ("globoff", none)]

/-- Nothing in it that curl reads as its own: no quote, no backslash, no line's end. -/
def plain (value : String) : Bool :=
  value.toList.all fun c => 32 ≤ c.toNat && c.toNat < 127 && c != '"' && c != '\\'

/-- Every value is `plain` (claim `Asks`): nothing is escaped. -/
def line : Option' → String
  | (name, none) => name ++ "\n"
  | (name, some value) => name ++ " = \"" ++ value ++ "\"\n"

def sent (service : Service) (request : Request) : Option Sent :=
  let options := options service request
  if options.all fun (_, value) => value.all plain then
    some {
      lines := (String.join (options.map line)).toUTF8
      body := request.body
      authority := if service.origin.secure then service.authority else none
      most := request.most }
  else none

end Curl

/-- What came of one request (B3). -/
inductive Heard where
  /-- An answer that the wire allows on this route under this status. -/
  | answer (status : Nat) (response : Wire.Response)
  /-- 502, 503 or 504 with a body that the service never writes: the proxy's. -/
  | proxy (status : Nat)
  | bad (why : String)
  /-- More than so many bytes. -/
  | long (most : Nat)
  | unsupported (features : List String)
  | lost (exit : Nat) (why : String)

namespace Heard

/-- Three decimal digits. -/
def status? (digits : Bytes) : Option Nat :=
  if digits.size = 3 ∧ digits.data.all (fun byte => 48 ≤ byte && byte ≤ 57) then
    some (digits.data.foldl (fun n byte => 10 * n + (byte.toNat - 48)) 0)
  else none

def leaks (service : Service) (why : String) : Bool := (why.splitOn service.key).length != 1

/-- Another's words as a detail, nothing of them where they hold the key. -/
def reason (service : Service) (why : String) : String :=
  if leaks service why then "" else DigestAnswer.detail why

/-- A record of the service without its `detail` where that holds the key. -/
def scrubbed (service : Service) : Json.Value → Json.Value
  | .obj members => .obj (members.map fun
    | ("detail", .str why) => ("detail", .str (if leaks service why then "" else why))
    | member => member)
  | other => other

def read (service : Service) (request : Request) (ended : Ended) : Heard :=
  if ended.exit = 63 ∨ ended.more = true then .long request.most
  else if ended.exit ≠ 0 then .lost ended.exit (reason service ended.why)
  else
    let length := ended.out.size - 3
    match status? (ended.out.extract length ended.out.size) with
    | none => .lost 0 "curl gave no status"
    | some status =>
      if status < 100 ∨ 599 < status then .lost 0 "curl gave no status"
      else match Wire.decideResponse request.route status (ended.out.extract 0 length) with
        | .ok response => .answer status response
        | .unsupported features => .unsupported features
        | .badResponse =>
          if [502, 503, 504].contains status then .proxy status
          else .bad s!"an answer of status {status} that this route does not have"

/-- An error of the service: its code + its words. -/
def error? : Heard → Option (String × String)
  | .answer status (.json value) =>
    if status < 400 then none
    else some (((value.get? "error").bind Json.Value.asStr?).getD "",
      ((value.get? "detail").bind Json.Value.asStr?).getD "")
  | _ => none

/-- Is the same request to go again (B5)? A lookup + a check leave a record: they go again only
where the service says that nothing is on record, or where nothing was sent. -/
def again (request : Request) (heard : Heard) : Bool :=
  let recorded := request.route = .lookup ∨ request.route = .check
  match heard with
  | .lost exit _ => (if recorded then [6, 7] else [6, 7, 18, 28, 35, 52, 55, 56]).contains exit
  | .proxy _ => !recorded
  | .answer 503 _ => heard.error?.any (·.1 = "busy")
  | _ => false

def tooLong (most : Nat) : String := s!"an answer of more than {most} bytes"

/-- What a run ends with behind an answer that is no success. -/
def told (service : Service) : Heard → Told
  | .lost _ why => .unreachable why
  | .proxy status => .unreachable s!"status {status} from a proxy"
  | .bad why => .badResponse why
  | .long most => .badResponse (tooLong most)
  | .unsupported features =>
    .unsupported (reason service s!"the answer needs {", ".intercalate features}")
  | .answer _ (.json value) =>
    let code := ((value.get? "error").bind Json.Value.asStr?).getD "internal"
    let why := reason service (((value.get? "detail").bind Json.Value.asStr?).getD "")
    if code = "unsupported" then .unsupported why else .refused code why
  | .answer _ (.bytes _) => .badResponse "bytes in place of a record"

end Heard

/-- One answer per request; a run that nobody tells of counts as lost. -/
def hear (service : Service) : List Request → List Ended → List Heard
  | [], _ => []
  | _ :: requests, [] => .lost 0 "curl did not run" :: hear service requests []
  | request :: requests, ended :: later =>
    Heard.read service request ended :: hear service requests later

/-- The second answers in the places of those that were to come again. -/
def replaced : List (Request × Heard) → List Heard → List Heard
  | [], _ => []
  | (request, heard) :: rest, second =>
    if heard.again request then
      match second with
      | [] => heard :: replaced rest []
      | one :: more => one :: replaced rest more
    else heard :: replaced rest second

/-- These requests side by side, once. -/
def sending (service : Service) (requests : List Request) : Flow (List Heard) := do
  let some runs := requests.mapM (Curl.sent service)
    | .stop (.refused "internal" "a request holds a character that curl would read as its own")
  return hear service requests (← Flow.put (.send runs))

/-- These requests side by side, those that may go again behind each of the pauses. -/
def exchange (service : Service) : (pauses : List Nat) → (requests : List Request) →
    Flow (List Heard)
  | [], requests => sending service requests
  | pause :: pauses, requests => do
    let first := requests.zip (← sending service requests)
    let late := first.filter fun (request, heard) => heard.again request
    if late.isEmpty then return first.map (·.2)
    Flow.put (.wait pause)
    let second ← exchange service pauses (late.map (·.1))
    return replaced first second

/-- Up to three times in all, behind one second + two. -/
def ask (service : Service) (request : Request) : Flow Heard := do
  return (← exchange service [1, 2] [request]).headD (.lost 0 "curl did not run")

end Fvapi.Client
