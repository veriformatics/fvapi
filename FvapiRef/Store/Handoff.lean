import Fvapi.Store.Handoff

namespace Fvapi.Store

structure ResumePoint where
  point : PausePoint
  pending : PendingOperation
  persistence : Persistence
  skipReachedHook : Bool
  deriving Repr, DecidableEq

def pause (before : Persistence) (pending : PendingOperation) (point : PausePoint)
    (stopId : Nat) : Except Error PausedMachine :=
  if stopId = 0 ∨ maxNumber < stopId then .error .invalid
  else .ok ⟨stopId, point, pending, before⟩

def observePause (paused : PausedMachine) : Persistence := paused.frozen

def continuePause (paused : PausedMachine) (stopId : Nat) : Except HandoffError ResumePoint :=
  if stopId ≠ paused.stopId then .error .wrongStop
  else .ok ⟨paused.point, paused.pending, paused.frozen, true⟩

end Fvapi.Store
