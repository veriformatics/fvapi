import Fvapi.Wire.Decide

/-! Fuzz targets `wire-request` + `wire-response` (`docs/contracts/U3-codecs.md` "Fuzz"): W3's
claims over the compiled C. Input = a route byte, then the message. A violation panics, an abort
under `LEAN_ABORT_ON_PANIC=1` = the engine's crash. -/

namespace FvapiFuzz

open Fvapi.Json Fvapi.Wire

/-- The route a byte selects; every route is reachable. -/
def routeOf (b : UInt8) : Route := Route.all.getD (b.toNat % Route.all.length) .health

def bodyEq : Body → Body → Bool
  | .none, .none => true
  | .json x, .json y => x == y
  | .bytes x, .bytes y => x == y
  | _, _ => false

/-- After the route byte: the raw query up to the first LF (no query byte), then the body. An
accepted request's encoding decides back to it (`RequestEncode`); a refusal renders to a status +
code its route may answer (`StatusExact`). -/
@[export fvapi_fuzz_wire_request]
def requestTarget (b : ByteArray) : UInt8 :=
  match b[0]? with
  | none => 0
  | some r =>
    let route := routeOf r
    let cut := (b.findIdx? (· == 0x0A) 1).getD b.size
    match decideRequest route (b.extract 1 cut) (b.extract (cut + 1) b.size) with
    | .error failure =>
      if (renderError route failure).isSome then 0
      else panic! "wire-request: a refusal without a status"
    | .ok req =>
      let e := encodeRequest req
      match decideRequest route e.query e.body with
      | .error _ => panic! "wire-request: an accepted request's encoding is refused"
      | .ok again =>
        if again.query == req.query && bodyEq again.body req.body then 0
        else panic! "wire-request: an encoding decides to another request"

/-- After the route byte: a byte choosing one of the route's listed statuses or 599 (unlisted), then
the body. An accepted response's encoding decides back to it (`ResponseEncode`); an unsupported
answer names a feature. -/
@[export fvapi_fuzz_wire_response]
def responseTarget (b : ByteArray) : UInt8 :=
  match b[0]?, b[1]? with
  | some r, some s =>
    let route := routeOf r
    let listed := (routeTable route).responses.map (·.status)
    let status := listed.getD (s.toNat % (listed.length + 1)) 599
    match decideResponse route status (b.extract 2 b.size) with
    | .badResponse => 0
    | .unsupported names =>
      if names.isEmpty then panic! "wire-response: unsupported without a feature" else 0
    | .ok res =>
      match res, decideResponse route status (encodeResponse res) with
      | .json v, .ok (.json w) =>
        if w == v then 0 else panic! "wire-response: an encoding decides to another response"
      | .bytes x, .ok (.bytes y) =>
        if y == x then 0 else panic! "wire-response: an encoding decides to other bytes"
      | _, _ => panic! "wire-response: an accepted response's encoding is refused"
  | _, _ => 0

end FvapiFuzz
