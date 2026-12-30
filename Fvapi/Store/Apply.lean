import Fvapi.Store.Allocation
import Fvapi.Store.EntropyDemand
import Fvapi.Store.Checked
import Fvapi.Store.Candidates
import Fvapi.Store.Graph
import Fvapi.Store.Traversal
import Fvapi.Store.TraversalFast

namespace Fvapi.Store

open Fvapi.Json

/-- `finalizeBatch` for any per-command record (`finalizeBatch_eq_outcomes`). -/
def finalizeOutcomes {α : Type} (base state : State)
    (outcomes : List (Except DecisionError α)) : State × List (Except DecisionError α) :=
  if state.counters.operation = base.counters.operation then (base, outcomes)
  else if base.generation < maxNumber then
    ({ state with generation := base.generation + 1 }, outcomes)
  else (base, outcomes.map fun outcome => match outcome with
    | .ok _ => .error (.semantic (.overflow "generation"))
    | .error error => .error error)

structure DemandDecision where
  outcome : Except DecisionError Effect
  reads : List ObjectKey
  consumed : List Entropy

structure DemandBatch where
  state : State
  data : CandidateData
  outcomes : List (Except DecisionError Settled)
  reads : List (List ObjectKey)
  consumed : List Entropy

def finalizeOutcomesOf {α : Type} (base state : State) (outcomes : List (Except DecisionError α)) :
    State × List (Except DecisionError α) :=
  finalizeOutcomes base state outcomes

end Fvapi.Store
