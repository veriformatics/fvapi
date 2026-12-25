import Fvapi.Store.Commands

/-! Store walks SW-A4 (`docs/contracts/U4A-storewalk.md` `| SW-A4 |`): the shipped overflow check
bounded to the proposal's NEW revisions and the attempt it appended. The frozen `overflowing` (+ its
csimp twin) stays the raw/startup oracle (`replayTyped`); `FvapiProof.Store.A4Overflow` proves
`overflowingNew pre` = it on every reached `.ok` proposal of a valid `pre` (an OLD field past MAX
contradicts `pre.Valid`; a NEW revision keeps its base row's attempts + at most one). -/
namespace Fvapi.Store

/-- `(xs.take k).any p`, walked: no list built. -/
def anyFirst {α : Type} (p : α → Bool) : Nat → List α → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | k + 1, x :: xs => p x || anyFirst p k xs

/-- The proposal's NEW revisions = the newest `newCount` of `next` (histories only grow). -/
def newCount (pre next : State) : Nat := next.revisions.length - pre.revisions.length

/-- The attempt a command's row effect appends (`updateRow`; `admit`'s attached row). -/
def commandAttempt : Command → Option Attempt
  | .update u => u.attempt
  | .admit request => request.attempt
  | _ => none

/-- Attempts the proposal appended to its NEW row: 1 iff a NEW revision exists and the command
carries one. -/
def appendedCount (k : Nat) (command : Command) : Nat :=
  if k == 0 then 0
  else match commandAttempt command with
    | some _ => 1
    | none => 0

/-- `p` over the NEW row's appended attempts (its newest `appendedCount`), read from `next`. -/
def appendedAny (p : Attempt → Bool) (k : Nat) (rows : List Row) (command : Command) : Bool :=
  match rows with
  | row :: _ => anyFirst p (appendedCount k command) row.attempts.newest
  | [] => false

/-- `overflowing next command`'s checks, in its order, over the NEW part alone. -/
def overflowingNew (pre next : State) (command : Command) : Option String :=
  let k := newCount pre next
  let rows := next.revisions.newest
  let checks := (counterPairs next).map
      (fun pair => (pair.1, Decidable.decide (maxNumber < pair.2))) ++
    [("entry_revision", match command with
      | .admit request => request.expected == maxNumber | _ => false),
     ("row_revision", anyFirst (fun row => Decidable.decide (maxNumber < row.revision)) k rows),
     ("miss_count", anyFirst (fun row => Decidable.decide (maxNumber < row.count)) k rows),
     ("attempt_event",
       anyFirst (fun row => Decidable.decide (maxNumber < row.attempts.length)) k rows),
     ("attempt_number",
       appendedAny (fun a => Decidable.decide (maxNumber < a.number)) k rows command),
     ("attempt_version",
       appendedAny (fun a => Decidable.decide (maxNumber < a.version)) k rows command)]
  (checks.find? Prod.snd).map Prod.fst

/-- `overflowingNew`'s checks as a closed list, built once at initialization (Tier B M4 T2: the
frozen per-call `overflowChecks` list births 528 B per call, this one 0 B; m4-sectionA.json). -/
private def overflowChecksNew : List (String × (State → State → Command → Bool)) :=
  [("operation", fun _ next _ => Decidable.decide (maxNumber < next.counters.operation)),
   ("request", fun _ next _ => Decidable.decide (maxNumber < next.counters.request)),
   ("answer", fun _ next _ => Decidable.decide (maxNumber < next.counters.answer)),
   ("change", fun _ next _ => Decidable.decide (maxNumber < next.counters.change)),
   ("catalog", fun _ next _ => Decidable.decide (maxNumber < next.counters.catalog)),
   ("entry_revision", fun _ _ command => match command with
      | .admit request => request.expected == maxNumber | _ => false),
   ("row_revision", fun pre next _ =>
      anyFirst (fun row => Decidable.decide (maxNumber < row.revision)) (newCount pre next)
        next.revisions.newest),
   ("miss_count", fun pre next _ =>
      anyFirst (fun row => Decidable.decide (maxNumber < row.count)) (newCount pre next)
        next.revisions.newest),
   ("attempt_event", fun pre next _ =>
      anyFirst (fun row => Decidable.decide (maxNumber < row.attempts.length))
        (newCount pre next) next.revisions.newest),
   ("attempt_number", fun pre next command =>
      appendedAny (fun a => Decidable.decide (maxNumber < a.number)) (newCount pre next)
        next.revisions.newest command),
   ("attempt_version", fun pre next command =>
      appendedAny (fun a => Decidable.decide (maxNumber < a.version)) (newCount pre next)
        next.revisions.newest command)]

private def overflowingNewFast (pre next : State) (command : Command) : Option String :=
  (overflowChecksNew.find? fun check => check.2 pre next command).map Prod.fst

@[csimp] private theorem overflowingNew_eq_fast : @overflowingNew = @overflowingNewFast := by
  funext pre next command
  show ((overflowChecksNew.map fun check => (check.1, check.2 pre next command)).find?
    Prod.snd).map Prod.fst = _
  rw [List.find?_map, Option.map_map]
  rfl

end Fvapi.Store
