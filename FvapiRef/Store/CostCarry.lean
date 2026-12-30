import FvapiRef.Store.CostInput
import FvapiRef.Store.DevBudget

/-! E-A40 C2′: the μ input carry = a logical source + header projection under the guards' own
rules. `batchCarry` prices a batch frame with `DevBudget.chargedBytes`' keys, owned set +
residency; `ticketCarry` prices what `DevBudget.admissionBytes` certifies at enqueue (a waiting
ticket's future carry, not memory held at enqueue). Coefficients = C2's (`valueHeld`,
`sourceHeld`, `refCharge`, `frameWrappers`), unchanged; C2's sampled native calibration covers
`valueHeld`'s decoded header + the `sourceHeld` staged-blob increment alone (`refCharge` = an
accounting coefficient, no allocation; `frameWrappers` = layout), never the ownership exclusions,
absent-blob reservations or view-audit copies (C8). An unowned stored blob's 0 excludes its
payload only on a path meeting E-A54 (2)'s no-copy/no-retained-loan inspection; inspection,
copies + loans stay with their actual owner (C8).
Outside: decoded copies (analysis), queue input, unreferenced staging (A46.S), resident bytes. No
driver module imports this file: the compiled driver reuses `CostInput`'s specializations, so
`CostInput` stays as it is. -/
namespace Fvapi.Store.Cost

open Fvapi.Json

/-- One key's held source under the guards' rules: resident ⇒ none; stored bytes ⇒ `sourceHeld`
unless an unowned blob (payload with its staging owner under E-A54 (2)'s no-loan inspection);
else `absent`. -/
def keyHeld (resident owned : Std.HashSet ObjectKey) (observe : ObjectObservations)
    (absent : ObjectKey → Charge) (key : ObjectKey) : Charge :=
  if resident.contains key then {} else
    match observe key with
    | .bytes bytes =>
      if key.space == .blob && !owned.contains key then {} else sourceHeld bytes.size
    | _ => absent key

/-- A batch frame's carry: `DevBudget.chargedBytes`' keys, owned set + residency. -/
def batchCarry (resident : Std.HashSet ObjectKey) (observe : ObjectObservations) (header : Value)
    (commands : List Value) : Charge :=
  let perCommand := commands.map (DevBudget.commandCharge sha256 observe)
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (perCommand.flatMap (·.2.2))
  let keys := ((perCommand.map (·.1)).flatten.foldl dedupStep ([], {})).1.reverse
  frameWrappers + valueHeld header + sum (keys.map (keyHeld resident owned observe fun _ => {})) +
    times keys.length refCharge

/-- An absent blob at enqueue = a future staged source of its largest asserted length (reserved
capacity, not memory held at enqueue). -/
def absentHeld (asserted : List ObjectRef) (key : ObjectKey) : Charge :=
  if key.space == .blob then sourceHeld (DevBudget.assertedMax asserted key) else {}

/-- The carry `DevBudget.admissionBytes` certifies at enqueue (its keys + owned set); `none`
exactly when it is `none`. -/
def ticketCarry (resident : Std.HashSet ObjectKey) (view : ObjectObservations)
    (header command : Value) : Option Charge := do
  let keys ← DevBudget.admissionKeys sha256 view command
  let views := keys.map (DevBudget.recordView view)
  let asserted := references command ++ views.flatMap Prod.snd
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (DevBudget.ownedKeys view keys asserted)
  return frameWrappers + valueHeld header +
    sum (keys.map (keyHeld resident owned view (absentHeld asserted))) +
    times keys.length refCharge

end Fvapi.Store.Cost
