import Fvapi.Store.GenIndex

namespace Fvapi.Store

/-- The first match among the first `count` elements. -/
@[specialize] def findPrefix {α : Type} (p : α → Bool) : Nat → List α → Option α
  | 0, _ => none
  | _, [] => none
  | count + 1, x :: xs => if p x then some x else findPrefix p count xs

/-- `latestRow state caller id`: the newest of `state`'s revisions beyond `base`, else the
committed spine's head. -/
def latestRowIdx (rows : RowIndex) (base state : State) (caller id : String) : Option Row :=
  match findPrefix (fun row => row.caller == caller && row.id == id)
      (state.revisions.length - base.revisions.length) state.revisions.newest with
  | some row => some row
  | none => (rows.get? (caller, id)).bind List.head?

/-- `state.revisions.find?` of the row's oldest revision with at least `position` attempts: the
oldest committed match (the spine is newest-first), else the oldest match beyond `base`. -/
def attemptsRevisionIdx (rows : RowIndex) (base state : State) (caller id : String)
    (position : Nat) : Option Row :=
  let enough := fun (row : Row) => decide (position ≤ row.attempts.length)
  match (rows.get? (caller, id)).bind (Hist.findScan enough) with
  | some row => some row
  | none => lastPrefix (fun row => row.caller == caller && row.id == id && enough row)
      (state.revisions.length - base.revisions.length) state.revisions.newest none

/-- `expectedStreamGeneration state`: the `.attempts` + `.evidence` arms indexed (the only arms
the switched preparation + construction chain reaches); every other arm = the frozen function. -/
def expectedStreamGenerationIdx (gens : GenIndex) (rows : RowIndex) (base state : State)
    (stream : Stream) (position : Nat) : Option Nat :=
  if position = 0 then none else match stream with
  | .attempts caller id =>
    (attemptsRevisionIdx rows base state caller id position).bind fun row =>
      introducedGenerationIdx gens base state (.row caller id row.revision)
  | .evidence entry => introducedGenerationIdx gens base state (.admission entry)
  | _ => expectedStreamGeneration state stream position

end Fvapi.Store
