import Fvapi.Store.Commands

namespace Fvapi.Store

/-- Final MAX is usable; invalid old state differs from a checked successor overflow. -/
def counter (old amount : Nat) : Except Error Nat :=
  if maxNumber < old then .error .invalid
  else if maxNumber < old + amount then .error (.overflow "counter")
  else .ok (old + amount)

def allocateWith (used : String → Bool) : Nat → List Entropy →
    Except AllocationError String × List Entropy
  | 0, entropy => (.error .collisionExhausted, entropy)
  | _ + 1, [] => (.error .entropyUnavailable, [])
  | _ + 1, .unavailable :: rest => (.error .entropyUnavailable, rest)
  | budget + 1, .candidate candidate :: rest =>
    if candidate.utf8ByteSize ≠ 32 ∨ candidate.toList.all lowerHex ≠ true then
      (.error .entropyUnavailable, rest)
    else if used candidate then
      if budget = 0 then (.error .collisionExhausted, rest) else allocateWith used budget rest
    else (.ok candidate, rest)

def allocate (used : List String) := allocateWith used.contains

def allocationError : AllocationError → Error
  | .entropyUnavailable => .entropyUnavailable
  | .collisionExhausted => .collisionExhausted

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
