import Fvapi.Store.Schema

namespace Fvapi.Store.ModelFaults

inductive Result where
  | errno (value : Nat)
  | eintr (count : Nat)
  | short (count : Nat)
  | zero
  deriving Repr, DecidableEq

structure Fault where
  call : String
  role : Option String
  occurrence : Nat
  result : Result
  deriving Repr, DecidableEq

structure Armed where
  call : String
  role : String
  remaining : Nat
  deriving Repr

structure State where
  script : List Fault := []
  used : List Nat := []
  armed : Option Armed := none
  deriving Repr

private def width : Result → Nat
  | .eintr count => count
  | _ => 1

private def overlap (a b : Fault) : Bool :=
  a.call == b.call && a.role == b.role &&
    a.occurrence < b.occurrence + width b.result && b.occurrence < a.occurrence + width a.result

/-- Same-counter overlaps are already inconsistent without executing a target call. Different
role scopes are checked at their actual matching attempt, where both counters are known. -/
def valid (script : List Fault) : Bool :=
  (script.zipIdx).all fun (a, index) => (script.zipIdx).all fun (b, other) =>
    index == other || !overlap a b

private def faultMatches (fault : Fault) (call role : String) (allOccurrence roleOccurrence : Nat) :
    Bool :=
  fault.call == call && fault.role.all (fun wanted => wanted == role) &&
    fault.occurrence == (if fault.role.isSome then roleOccurrence else allOccurrence)

/-- Selection consumes only the row reached by this native attempt. EINTR expansion stays
attached to this retry point; a terminal policy failure clears it before cleanup calls. -/
def select (state : State) (call role : String) (allOccurrence roleOccurrence : Nat)
    (requested : Option Nat) : Except Unit (State × Option Result) := do
  let candidates := (state.script.zipIdx).filter fun (fault, index) =>
    index ∉ state.used && faultMatches fault call role allOccurrence roleOccurrence
  let armed := state.armed.filter fun armed =>
    armed.call == call && armed.role == role && 0 < armed.remaining
  if 1 < candidates.length ∨ (armed.isSome ∧ ¬ candidates.isEmpty) then throw ()
  let (next, result) ← match armed with
    | some armed =>
      let armed := if armed.remaining = 1 then none else
        some { armed with remaining := armed.remaining - 1 }
      pure ({ state with armed }, some (Result.errno 4))
    | none => match candidates with
      | [] => pure (state, none)
      | [(fault, index)] =>
        let next := { state with used := state.used ++ [index] }
        match fault.result with
        | .eintr count =>
          let armed := if count ≤ 1 then none else some (Armed.mk call role (count - 1))
          pure ({ next with armed }, some (Result.errno 4))
        | result => pure (next, some result)
      | _ => throw ()
  match result with
  | some (.short count) =>
    if call ∉ ["read", "write", "entropy"] ∨
        requested.all (fun requested => requested < count) then throw ()
  | some .zero => if call ∉ ["read", "write", "entropy"] ∨ requested.isNone then throw ()
  | _ => pure ()
  return (next, result)

end Fvapi.Store.ModelFaults
