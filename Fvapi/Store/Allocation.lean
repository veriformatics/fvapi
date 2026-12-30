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

end Fvapi.Store
