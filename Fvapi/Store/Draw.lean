import Fvapi.Sys.Files

/-! Sixteen random bytes for a reader's cursor (S16). The writer's machine draws its own. -/
namespace Fvapi.Store

open Fvapi.Sys

/-- A draw on its way: what has come so far, how many calls in a row a signal has ended. -/
structure Draw where
  got : ByteArray := .empty
  ended : Nat := 0

/-- What the answer to a call for the bytes that are missing makes of it: the draw goes on, or it is
over, with its bytes or without. -/
def Draw.hears (draw : Draw) : Option Files.Reply → Except (Option ByteArray) Draw
  | some (.bytes bytes) =>
    if bytes.isEmpty then .error none else
    let got := draw.got ++ bytes
    if got.size < 16 then .ok { got } else .error (some got)
  | some (.errno 4) =>
    if draw.ended < 64 then .ok { draw with ended := draw.ended + 1 } else .error none
  | _ => .error none

/-- As many calls as the machine takes for them, each for what is missing; `none`: it has none. -/
def Draw.all (call : Nat → IO (Option Files.Reply)) : IO (Option ByteArray) := do
  let mut draw : Draw := {}
  repeat
    match draw.hears (← call (16 - draw.got.size)) with
    | .ok next => draw := next
    | .error result => return result
  return none

end Fvapi.Store
