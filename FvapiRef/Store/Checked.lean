import Fvapi.Store.Checked

namespace Fvapi.Store

/-- E-A8: grammar precedes membership; an address alone never grants access to orphan bytes. -/
def selectedReadPermission (selected : List ObjectKey) (reference : ObjectRef) :
    Except DecisionError Unit :=
  if ¬ reference.Valid then .error (.object (.corrupt .reference))
  else if objectKey reference ∉ selected then .error (.semantic .callerReference)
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

structure CheckedBatch where
  state : State
  results : List (Except DecisionError Result)
  reads : List (List ObjectKey)
  remaining : List (List Entropy)
  deriving Repr

end Fvapi.Store
