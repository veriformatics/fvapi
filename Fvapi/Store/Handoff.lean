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

structure ResumePoint where
  point : PausePoint
  pending : PendingOperation
  persistence : Persistence
  skipReachedHook : Bool
  deriving Repr, DecidableEq

inductive HandoffError where
  | wrongStop | invalidImage
  deriving Repr, DecidableEq

/-- Pause installation/arrival has no future-image argument. Identities come from this state. -/
def AtPause (before : Persistence) (pending : PendingOperation) (point : PausePoint)
    (stopId : Nat) (paused : PausedMachine) : Prop :=
  0 < stopId ∧ stopId ≤ maxNumber ∧ paused = ⟨stopId, point, pending, before⟩

def ObservePause (paused : PausedMachine) (observation : Persistence) : Prop :=
  observation = paused.frozen

inductive ContinuePause (paused : PausedMachine) (stopId : Nat) :
    Except HandoffError ResumePoint → Prop
  | wrong : stopId ≠ paused.stopId → ContinuePause paused stopId (.error .wrongStop)
  | resume : stopId = paused.stopId → ContinuePause paused stopId
      (.ok ⟨paused.point, paused.pending, paused.frozen, true⟩)

inductive CrashPause (paused : PausedMachine) (stopId : Nat) (selected : Image) :
    Except HandoffError Image → Prop
  | wrong : stopId ≠ paused.stopId → CrashPause paused stopId selected (.error .wrongStop)
  | invalid : stopId = paused.stopId → ¬ CrashImage paused.frozen selected →
      CrashPause paused stopId selected (.error .invalidImage)
  | crash : stopId = paused.stopId → CrashImage paused.frozen selected →
      CrashPause paused stopId selected (.ok selected)

def pause (before : Persistence) (pending : PendingOperation) (point : PausePoint)
    (stopId : Nat) : Except Error PausedMachine :=
  if stopId = 0 ∨ maxNumber < stopId then .error .invalid
  else .ok ⟨stopId, point, pending, before⟩

def observePause (paused : PausedMachine) : Persistence := paused.frozen

def continuePause (paused : PausedMachine) (stopId : Nat) : Except HandoffError ResumePoint :=
  if stopId ≠ paused.stopId then .error .wrongStop
  else .ok ⟨paused.point, paused.pending, paused.frozen, true⟩

def crashPause (paused : PausedMachine) (stopId : Nat) (image : Image) :
    Except HandoffError Image :=
  if stopId ≠ paused.stopId then .error .wrongStop
  else if crashImage paused.frozen image then .ok image
  else .error .invalidImage

end Fvapi.Store
