import FvapiProof.Store.N26Sites
import FvapiProof.Store.G4ModelDriver

/-! Store walks SW-N26a at the states the model driver reaches: the site theorems' runtime identity
premise comes from the driver invariant (`G4Model.MachineOK.persistence`), never from a test at
run time. -/

namespace FvapiProof.Store.N26Reached

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime
open FvapiProof.Store.G4Model FvapiProof.Store.G4ModelDriver

open FvapiProof.Store.N26Sites (shown respFrame observeFrozen)

open private Fvapi.Store.DevRuntime.observeInline Fvapi.Store.DevRuntime.observeWith
  from Fvapi.Store.DevRuntime

/-- The stopped-frame seam (`pausedFrameWith inlineReply`, the shipped `pausedFrame` behind N26-H) =
the frozen stopped frame, as a frame, on every machine the driver holds. -/
theorem pausedFrame_reached (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (state : DevRuntime.State) (pending : Deferred) {machine : ModelIO.Machine}
    (ok : MachineOK machine) :
    (ModelOps.pausedFrameWith ModelOps.inlineReply state pending machine).map shown =
      (ModelOps.pausedFrameWith (fun pending machine stopId point =>
        (ModelOps.inlineStopFrozen pending machine stopId point).map
          (Option.map fun o => .value o.1 o.2)) state pending machine).map shown :=
  FvapiProof.Store.N26Sites.pausedFrame_eq shape state pending machine ok.persistence

/-- The observe seam (`observeWith observeInline`, the shipped `observe` behind N26-H) =
`observeWith` over the frozen inline encoder under the header cap, as frames, at every state the
model driver reaches, under the configuration it serves. -/
theorem observe_reached (shape : FvapiSpec.Store.Formats.Sha256Output32) (backend : Backend)
    {st : DevRuntime.State} {config : DevConfig.Config} (header : Value) (inv : ModelInv st)
    (cfg : ConfigOK config) :
    (Fvapi.Store.DevRuntime.observeWith Fvapi.Store.DevRuntime.observeInline backend st config
        header).map respFrame =
      (Fvapi.Store.DevRuntime.observeWith observeFrozen backend st config header).map respFrame :=
  FvapiProof.Store.N26Sites.observe_eq shape backend st config header
    (held_ok inv cfg).persistence

#print axioms pausedFrame_reached
#print axioms observe_reached

end FvapiProof.Store.N26Reached
