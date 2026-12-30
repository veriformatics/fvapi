import Fvapi.Store.Persistence

/-! Driver model cuts: observe the frozen call-time state before supplying a crash image.
This is a test-harness protocol, not a native suspension/power-loss claim. -/
namespace Fvapi.Store

structure PendingOperation where
  operation : String
  ticket : Option String
  commandIndex : Option Nat
  accepted : List String
  request : Bytes
  deriving Repr, DecidableEq

structure PausePoint where
  hook : String
  role : String
  occurrence : Nat
  deriving Repr, DecidableEq

structure PausedMachine where
  stopId : Nat
  point : PausePoint
  pending : PendingOperation
  frozen : Persistence
  deriving Repr, DecidableEq

inductive HandoffError where
  | wrongStop | invalidImage
  deriving Repr, DecidableEq

def crashPause (paused : PausedMachine) (stopId : Nat) (image : Image) :
    Except HandoffError Image :=
  if stopId ≠ paused.stopId then .error .wrongStop
  else if crashImage paused.frozen image then .ok image
  else .error .invalidImage

end Fvapi.Store
