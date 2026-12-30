import Fvapi.Store.Allocation
import FvapiRef.Store.Commands

namespace Fvapi.Store

/-- Row then answer; one namespace includes the whole committed + staged state. -/
def allocateCommand (s : State) (c : Command) (facts : Facts) :
    Except AllocationError Selection × List Entropy :=
  let used := allocatedHas s
  if needsRow s c then
    let (row, rest) := allocateWith used 8 facts.entropy
    match row with
    | .error error => (.error error, rest)
    | .ok row =>
      if needsAnswer c then
        let (answer, remaining) := allocateWith (fun id => id == row || used id) 8 rest
        match answer with
        | .error error => (.error error, remaining)
        | .ok answer => (.ok ⟨some row, some answer, remaining⟩, remaining)
      else (.ok ⟨some row, none, rest⟩, rest)
  else if needsAnswer c then
    let (answer, remaining) := allocateWith used 8 facts.entropy
    match answer with
    | .error error => (.error error, remaining)
    | .ok answer => (.ok ⟨none, some answer, remaining⟩, remaining)
  else (.ok ⟨none, none, facts.entropy⟩, facts.entropy)

end Fvapi.Store
