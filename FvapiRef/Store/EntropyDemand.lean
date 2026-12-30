import Fvapi.Store.EntropyDemand
import FvapiRef.Store.Commands

namespace Fvapi.Store

/-- The Selection's pure-tail field is unused by proposal construction; live source state
belongs to the demand interpreter, not a prediction captured in this value. -/
def allocateCommandDemand (state : State) (command : Command) :
    EntropyDemand (Except AllocationError Selection × List Entropy) := do
  let used := allocatedHas state
  if needsRow state command then
    let (row, rowFacts) ← allocateDemandWith used 8
    match row with
    | .error error => return (.error error, rowFacts)
    | .ok row =>
      if needsAnswer command then
        let (answer, answerFacts) ← allocateDemandWith (fun id => id == row || used id) 8
        match answer with
        | .error error => return (.error error, rowFacts ++ answerFacts)
        | .ok answer => return (.ok ⟨some row, some answer, []⟩, rowFacts ++ answerFacts)
      else return (.ok ⟨some row, none, []⟩, rowFacts)
  else if needsAnswer command then
    let (answer, consumed) ← allocateDemandWith used 8
    match answer with
    | .error error => return (.error error, consumed)
    | .ok answer => return (.ok ⟨none, some answer, []⟩, consumed)
  else return (.ok ⟨none, none, []⟩, [])

end Fvapi.Store
