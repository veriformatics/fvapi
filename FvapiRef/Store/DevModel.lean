import Fvapi.Store.DevModel
import FvapiRef.Store.ModelObserve
import FvapiRef.Store.ObserveReply

namespace Fvapi.Store.DevRuntime

export DevReply (headerBytes)

namespace ModelOps

open Fvapi.Json
open Fvapi.Store.ObserveSize (objSize memberSize arrSize)

variable {σ : Type}

/-- The inline stopped header around a complete observation. -/
def stopHeader (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat)
    (point : PausePoint) (observation : Value) : Value :=
  (stopOf pending machine stopId point).header machine.acknowledged observation

/-- The frozen inline stopped frame (proof oracle): the frozen encoder's complete value, wrapped,
then fitted to one frame (16 MiB). -/
def inlineStopFrozen (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat)
    (point : PausePoint) : Except Trap (Option (Value × List DevProtocol.Attachment)) := do
  let inline ← match ModelObserve.encode (machine.map ModelTables.Tables.project) with
    | .error name => throw (.capability name)
    | .ok result => pure result
  let some (observation, attachments) := inline | return none
  let header := stopHeader pending machine stopId point observation
  let fits : Bool := match DevTransfer.pageCost header attachments with
    | some (bytes, data) => bytes ≤ DevTransfer.pageBytes && bytes + data ≤ DevTransfer.pageBytes
    | none => false
  return if fits then some (header, attachments) else none

abbrev Segment := SegmentOf ModelTables.Tables

variable [ModelIO.World σ]

variable [Host σ]

end Fvapi.Store.DevRuntime.ModelOps
