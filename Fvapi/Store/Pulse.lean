import Fvapi.Store.Engine

/-! Does the owner of a running store still come round (`docs/contracts/U7-server.md` C9)? -/
namespace Fvapi.Store.Engine

open Fvapi.Json

/-- One command without an effect goes through the owner's hands; true once it is settled. -/
def pulse (engine : Engine) (caller : String) : IO Bool := do
  match ← engine.submit [] (.object [("type", .str "noop"), ("caller_id", .str caller)]) with
  | .error _ => return false
  | .ok ticket => match ← IO.wait ticket.answer with
    | some (.settled told _) => return (told.get? "error").isNone
    | _ => return false

end Fvapi.Store.Engine
