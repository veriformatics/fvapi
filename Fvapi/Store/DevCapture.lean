import Fvapi.Store.DevState
import Fvapi.Store.ObserveStart

namespace Fvapi.Store.DevRuntime

open Fvapi.Json

/-- E-A25b: an observation transfer over the frozen `machine` (`none` = no model) under the next
run-local id, at the largest chunk size whose descriptor and pages all fit the observation limits
(`ObserveStart.choose`); none does ⇒ rc70 `observation_limit`. `wrap` = the reply around the
descriptor. The transfer holds the frozen source, its totals + frontiers: no eager item or part. -/
def startObservation (state : State) (request : Value) (machine : Option ModelIO.Machine)
    (acknowledgments : Hist Acknowledgment) (accepted : List String) (byteLimit : Nat)
    (stopId : Option Nat) (wrap : Value → Value) : Except Trap (State × Value) := do
  if 2 ^ 128 ≤ state.transferNext then throw (.capability "diagnostic_id_overflow")
  let cap : ObserveStart.Capture :=
    ⟨DevTransfer.hex32 state.transferNext, machine, acknowledgments, accepted, stopId⟩
  let some chunk := ObserveStart.choose cap byteLimit wrap |
    throw (.capability "observation_limit")
  let source := cap.source chunk
  let totals := ObserveStart.totals source chunk
  let start := ObserveStart.descriptor cap chunk totals
  return ({ state with
    transfer := some {
      id := cap.id
      kind := "observation"
      chunkBytes := chunk
      sections := (totals.map fun t => (⟨t.1, #[], #[], 0⟩ : DevTransfer.Section)).toArray
      request
      start
      limit := min DevTransfer.pageBytes byteLimit
      source := some source
      totals := (totals.map (·.2)).toArray }
    transferNext := state.transferNext + 1 }, start)

/-- N26-H (E-A25b "All V15 limits stay real", A64 R-2): the held capture state fits the observation
limits — the retained event count + printed bytes and the model's file + directory windows, the
bounds `ModelIO.emit` keeps at each append (an import or a lowered closed configure can leave them
exceeded). -/
def heldFits (machine : ModelIO.Machine) : Bool :=
  machine.events.size ≤ machine.eventLimit && machine.eventBytes ≤ machine.byteLimit &&
    ModelIO.ModelStore.windowCount machine.persistence ≤ machine.windowLimit

/-- N26-H's refusal on a capture route: the held limits fail, unless a transfer-starting route meets
an exhausted id first (`diagnostic_id_overflow` keeps its precedence there). -/
def heldRefuses (state : State) (machine : ModelIO.Machine) (startsTransfer : Bool) : Bool :=
  !(heldFits machine) && !(startsTransfer && Decidable.decide (2 ^ 128 ≤ state.transferNext))

end Fvapi.Store.DevRuntime
