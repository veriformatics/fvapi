import FvapiRef.Store.Allocation
import FvapiRef.Store.EntropyDemand

open Fvapi.Store

private def sampleId (c : Char) : String := String.ofList (List.replicate 32 c)
private def choices : List Entropy := [
  .candidate (sampleId 'a'), .candidate (sampleId 'b'), .unavailable, .candidate "invalid"]

private def tapes : Nat → List (List Entropy)
  | 0 => [[]]
  | depth + 1 => [] :: (tapes depth).flatMap fun rest => choices.map (fun fact => fact :: rest)

private def sameAllocation : Except AllocationError String → Except AllocationError String → Bool
  | .error first, .error second => first == second
  | .ok first, .ok second => first == second
  | _, _ => false

private def sameSelection : Except AllocationError Selection →
    Except AllocationError Selection → Bool
  | .error first, .error second => first == second
  | .ok first, .ok second => first.row == second.row && first.answer == second.answer
  | _, _ => false

private def commands : List (State × Command) := Id.run do
  let empty : BlobRef := ⟨⟨String.ofList (List.replicate 64 '0')⟩, 0⟩
  let context : Context := ⟨⟨"founder", "principal", "key", empty, empty⟩, 0, .null⟩
  let state : State := {
    store := sampleId '0', founder := "founder", generation := 0, counters := {} }
  let intent : Intent := ⟨"synthetic", none, none⟩
  let origin := newOrigin state context (sampleId 'a') .request {} (some intent) (some "key")
  let row := firstRow state origin 0
  let existing := { state with origins := .ofList [origin], revisions := .ofList [row] }
  let missed := { origin with
    kind := .miss, intent := none, idempotency := none,
    keys := ⟨some "spec.synthetic", none, none⟩ }
  let missState := { state with
    origins := .ofList [missed], revisions := .ofList [{ row with origin := missed }] }
  let basis : Basis := ⟨state.store, 0, 0, 0, 0⟩
  let lookup : Lookup := ⟨context, missed.keys, basis, 0, none, none⟩
  return [(state, .request context intent none), (existing, .request context intent (some "key")),
    (state, .lookup lookup), (missState, .lookup lookup),
    (state, .lookup { lookup with selected := some ⟨"entry", 1⟩, issuance := some .null }),
    (state, .noop "founder")]

def main : IO Unit := do
  let mut checks := 0
  for used in [[], [sampleId 'a'], [sampleId 'a', sampleId 'b']] do
    for budget in List.range 10 do
      for facts in tapes 4 do
        let (expected, expectedTail) := allocate used budget facts
        let ((actual, _), actualTail) := (allocateDemand used budget).run facts
        if ¬ sameAllocation expected actual ∨ expectedTail ≠ actualTail then
          throw (IO.userError "store-demand: allocator refinement")
        checks := checks + 1
  for (state, command) in commands do
    for facts in tapes 4 do
      let (expected, expectedTail) := allocateCommand state command ⟨0, facts⟩
      let ((actual, _), actualTail) := (allocateCommandDemand state command).run facts
      if ¬ sameSelection expected actual ∨ expectedTail ≠ actualTail then
        throw (IO.userError "store-demand: command allocation refinement")
      checks := checks + 1
  IO.println s!"store-demand: differential allocations={checks}: PASS"
