import Fvapi.Store.Model
import Fvapi.Store.Objects
import Fvapi.Store.Candidates

namespace Fvapi.Store

inductive DecisionError where
  | semantic (error : Error)
  | object (error : ReadError)
  deriving Repr, DecidableEq

structure Effect where
  state : State
  result : Result
  deriving Repr

/-- E-A8: grammar precedes membership; an address alone never grants access to orphan bytes. -/
def selectedReadPermission (selected : List ObjectKey) (reference : ObjectRef) :
    Except DecisionError Unit :=
  if ¬ reference.Valid then .error (.object (.corrupt .reference))
  else if objectKey reference ∉ selected then .error (.semantic .callerReference)
  else .ok ()

/-- `selectedReadPermission` over a membership test (store walks SW-K1: a pin's live backing). -/
def selectedReadPermissionBy (member : ObjectKey → Bool) (reference : ObjectRef) :
    Except DecisionError Unit :=
  if ¬ reference.Valid then .error (.object (.corrupt .reference))
  else if !member (objectKey reference) then .error (.semantic .callerReference)
  else .ok ()

theorem selectedReadPermissionBy_eq (selected : List ObjectKey) (reference : ObjectRef) :
    selectedReadPermissionBy selected.contains reference =
      selectedReadPermission selected reference := by
  unfold selectedReadPermissionBy selectedReadPermission
  by_cases valid : reference.Valid
  · by_cases mem : objectKey reference ∈ selected
    · simp [valid, mem]
    · simp [valid, mem]
  · simp [valid]

structure CheckedDecision where
  outcome : Except DecisionError Effect
  reads : List ObjectKey
  remaining : List Entropy
  deriving Repr

structure CheckedBatch where
  state : State
  results : List (Except DecisionError Result)
  reads : List (List ObjectKey)
  remaining : List (List Entropy)
  deriving Repr

/-- A batch's per-command record: result + the counters after it. Retaining each serial
`Effect.state` instead kept every intermediate state alive, so each later `extend` copied whole
lists and a 1,024-command batch held 1,024 state copies (O(n²) in history). -/
structure Settled where
  result : Result
  counters : Counters
  deriving Repr

def Effect.settle (effect : Effect) : Settled := ⟨effect.result, effect.state.counters⟩

structure PreparedBatch where
  state : State
  data : CandidateData
  outcomes : List (Except DecisionError Settled)
  reads : List (List ObjectKey)
  remaining : List Entropy

end Fvapi.Store
