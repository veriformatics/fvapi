import FvapiSpec.Store.Commands

namespace FvapiProof.Store.Model

open FvapiSpec.Store Fvapi.Json

/-! E-A53 regression law (replaces the firing `requestCallerMismatchIsInvalid`): the content/actor
caller join is a caller binding of every V04a context-bearing family, so a disagreement fails
`callerBindings` (C00d rank caller_reference) and no longer `Context.Valid`. -/
theorem callerMismatchFailsBinding (s : State) (ctx : Context) (mismatch : ¬ ctx.CallerBound) :
    (∀ intent key, ¬ callerBindings s (.request ctx intent key)) ∧
    (∀ r : Lookup, r.context = ctx → ¬ callerBindings s (.lookup r)) ∧
    (∀ r : Check, r.context = ctx → ¬ callerBindings s (.check r)) ∧
    (∀ u : Update, u.context = ctx → ¬ callerBindings s (.update u)) ∧
    (∀ a : Admission, a.context = ctx → ¬ callerBindings s (.admit a)) ∧
    (∀ r : SemanticFailure, r.context = ctx → ¬ callerBindings s (.semanticFailure r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> subst_vars <;> simp_all [callerBindings]

/-- C00d order (E-A53): every invalid-rank guard passing, a failed caller join is the first
failure, whatever later guard (basis, missing resource, CAS, intent, owner, entropy) also fails. -/
theorem callerMismatchFirstFailure (policy : OwnerPolicy) (s : State) (c : Command) (f : Facts)
    (wellFormed : commandWellFormed f c) (structural : commandStructure s f c)
    (unbound : ¬ callerBindings s c) : FirstFailure policy s c f .callerReference := by
  refine ⟨.binding unbound, fun other fails => ?_⟩
  cases fails with
  | invalid bad => exact absurd bad (by simp [wellFormed, structural])
  | _ => first | (simp [errorOrder, errorRank]; done) | (simp only [errorOrder, errorRank]; omega)

/-- …and a genuine invalid-rank defect still outranks a simultaneous caller mismatch. -/
theorem invalidOutranksCallerMismatch (policy : OwnerPolicy) (s : State) (c : Command) (f : Facts)
    (bad : ¬ commandWellFormed f c ∨ ¬ commandStructure s f c) :
    FirstFailure policy s c f .invalid := by
  refine ⟨.invalid bad, fun other _ => ?_⟩
  simp [errorOrder, errorRank]

#print axioms callerMismatchFailsBinding
#print axioms callerMismatchFirstFailure
#print axioms invalidOutranksCallerMismatch

end FvapiProof.Store.Model
