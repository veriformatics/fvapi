import FvapiProof.Store.ModelDemand
import Fvapi.Store.DevModel

/-! W4 (E-A41/E-A26): the live driver issues each allocator demand exactly once. A fresh demand
schedules one `getRandom` and keeps its program; an issued demand resumes its continuation once,
with the fact the executed primitive left (`lastFact`), and schedules nothing for a missing fact.
Each resume = one `EntropyDemand.run` step (`run_resume`), so the driver's evaluation = the run of
its demand program over the facts its primitives returned, and the decision/cursor refinements
(`ModelDemand`, `ModelCursorDemand`) carry it to the pure decision over those facts. -/
namespace FvapiProof.Store.ModelDriver

open Fvapi.Store Fvapi.Store.DevRuntime Fvapi.Store.DevRuntime.ModelOps

abbrev Machine := Fvapi.Store.ModelIO.Machine
abbrev Program := EntropyDemand (Except Trap Evaluated)

/-- Resuming a demand with a fact = one step of `run`. -/
theorem run_resume {α : Type} (command : Option Nat) (resume : Entropy → EntropyDemand α)
    (fact : Entropy) (rest : List Entropy) :
    (EntropyDemand.next command resume).run (fact :: rest) = (resume fact).run rest := rfl

theorem advance_none (pending : Deferred) (machine : Machine) (he : pending.evaluation = none) :
    advanceEvaluation pending machine = .ok (pending, machine, false) := by
  unfold advanceEvaluation
  rw [he]
  rfl

/-- A fresh demand: one `getRandom` scheduled for its purpose, program kept, marked issued. -/
theorem advance_fresh (pending : Deferred) (machine : Machine) (evaluation : Evaluation)
    (command : Option Nat) (resume : Entropy → Program)
    (he : pending.evaluation = some evaluation) (hi : evaluation.issued = false)
    (hp : evaluation.program = .next command resume) :
    advanceEvaluation pending machine = .ok ({ pending with
        evaluation := some { evaluation with
          program := .next command resume
          issued := true
          command } },
      { machine with program := [.getRandom evaluation.purpose] }, true) := by
  unfold advanceEvaluation
  simp only [he, hi, hp, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- An issued demand whose primitive left no fact: no continuation, no new primitive. -/
theorem advance_missing (pending : Deferred) (machine : Machine) (evaluation : Evaluation)
    (command : Option Nat) (resume : Entropy → Program)
    (he : pending.evaluation = some evaluation) (hi : evaluation.issued = true)
    (hp : evaluation.program = .next command resume) (hf : machine.lastFact = none) :
    advanceEvaluation pending machine = .error (.capability "model_demand_result") := by
  unfold advanceEvaluation
  simp only [he, hi, hp, hf, ↓reduceIte]
  rfl

/-- An issued demand resumes once with the primitive's fact; a next demand schedules exactly one
`getRandom`. -/
theorem advance_next (pending : Deferred) (machine : Machine) (evaluation : Evaluation)
    (command : Option Nat) (resume : Entropy → Program) (fact : Entropy)
    (command' : Option Nat) (resume' : Entropy → Program)
    (he : pending.evaluation = some evaluation) (hi : evaluation.issued = true)
    (hp : evaluation.program = .next command resume) (hf : machine.lastFact = some fact)
    (hnext : resume fact = .next command' resume') :
    advanceEvaluation pending machine = .ok ({ pending with
        evaluation := some { evaluation with
          program := .next command' resume'
          issued := true
          command := command' } },
      { machine with program := [.getRandom evaluation.purpose] }, true) := by
  unfold advanceEvaluation
  simp only [he, hi, hp, hf, hnext, ↓reduceIte]
  rfl

/-- An issued demand resumed into a finished program: its evaluated result, nothing scheduled
but the publication. -/
theorem advance_done (pending : Deferred) (machine : Machine) (evaluation : Evaluation)
    (command : Option Nat) (resume : Entropy → Program) (fact : Entropy)
    (result : Except Trap Evaluated)
    (he : pending.evaluation = some evaluation) (hi : evaluation.issued = true)
    (hp : evaluation.program = .next command resume) (hf : machine.lastFact = some fact)
    (hdone : resume fact = .done result) :
    advanceEvaluation pending machine = (do
      let evaluated ← result
      let pending := { pending with
        target := evaluated.target
        header := evaluated.header
        evaluation := none }
      match evaluated.publication with
      | none => return (pending, machine, false)
      | some publication =>
        let some installed := evaluated.target.root | throw (.capability "model_demand_root")
        return (pending, ModelWriter.publication machine publication.mode publication.before
          installed publication.tickets publication.unkeyed, true)) := by
  unfold advanceEvaluation
  simp only [he, hi, hp, hf, hdone, ↓reduceIte]
  rfl

#print axioms advance_fresh
#print axioms advance_next
#print axioms advance_done

end FvapiProof.Store.ModelDriver
