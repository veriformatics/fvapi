import Fvapi.Json

/-! Fuzz target `json-decode` (`docs/contracts/U3-codecs.md` "Fuzz"): the compiled decoder +
printer on any input — a decoded value prints to bytes that decode back to it (J6's claims, over the
compiled C); a violation panics, an abort under `LEAN_ABORT_ON_PANIC=1` = the engine's crash. -/

namespace FvapiFuzz

open Fvapi.Json

@[export fvapi_fuzz_json]
def jsonTarget (b : ByteArray) : UInt8 :=
  match decode b with
  | .error _ => 0
  | .ok v =>
    match decode (print v) with
    | .ok w => if w == v then 0 else panic! "json-decode: decode (print v) ≠ v"
    | .error _ => panic! "json-decode: print v does not decode"

end FvapiFuzz
