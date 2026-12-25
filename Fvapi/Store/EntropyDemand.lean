import Fvapi.Store.Allocation

namespace Fvapi.Store

/-- A candidate acquisition is suspended before its first primitive attempt. -/
inductive EntropyDemand (α : Type) where
  | done (value : α)
  /-- `command` = the zero-based batch/drain command this acquisition serves (V16
  `pending.command_index`); `none` outside a command evaluation (read cursors). -/
  | next (command : Option Nat) (resume : Entropy → EntropyDemand α)

namespace EntropyDemand

def bind {α β : Type} (program : EntropyDemand α)
    (next : α → EntropyDemand β) : EntropyDemand β :=
  match program with
  | .done value => next value
  | .next command resume => .next command fun fact => bind (resume fact) next

def map {α β : Type} (program : EntropyDemand α) (transform : α → β) : EntropyDemand β :=
  bind program fun value => .done (transform value)

instance : Monad EntropyDemand where
  pure := .done
  bind := bind

def run {α : Type} (program : EntropyDemand α) (facts : List Entropy) : α × List Entropy :=
  match program with
  | .done value => (value, facts)
  | .next _ resume => match facts with
    | [] => run (resume .unavailable) []
    | fact :: rest => run (resume fact) rest

/-- Tags every acquisition of `program` (not of a later `bind` continuation) as serving
`command`; `run` ignores tags. -/
def serving {α : Type} (command : Nat) : EntropyDemand α → EntropyDemand α
  | .done value => .done value
  | .next _ resume => .next (some command) fun fact => serving command (resume fact)

end EntropyDemand

/-- Same eight-candidate policy as allocate; each real result selects its own continuation. -/
def allocateDemandWith (used : String → Bool) : Nat →
    EntropyDemand (Except AllocationError String × List Entropy)
  | 0 => .done (.error .collisionExhausted, [])
  | budget + 1 => .next none fun fact =>
    match fact with
    | .unavailable => .done (.error .entropyUnavailable, [fact])
    | .candidate candidate =>
      if candidate.utf8ByteSize ≠ 32 ∨ candidate.toList.all lowerHex ≠ true then
        .done (.error .entropyUnavailable, [fact])
      else if used candidate then
        if budget = 0 then .done (.error .collisionExhausted, [fact])
        else (allocateDemandWith used budget).bind fun (result, consumed) =>
          .done (result, fact :: consumed)
      else .done (.ok candidate, [fact])

def allocateDemand (used : List String) := allocateDemandWith used.contains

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
