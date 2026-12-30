import Fvapi.Store.DevRuntime

namespace Fvapi.Store.DevRuntime

open Fvapi.Json

variable {σ : Type}

private def commandParser (hash : Hash) (state : Fvapi.Store.State) (data : CandidateData)
    (value : Value) : Except Trap (Except DecisionError Command) :=
  match DevCommand.decode state data value hash with
  | .ok command => .ok (.ok command)
  | .error .usage => .error .usage
  | .error (.decision error) => .ok (.error error)

variable [ModelIO.World σ] [ModelOps.Host σ]

variable [Fixtures σ]

end Fvapi.Store.DevRuntime
