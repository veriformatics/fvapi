import Fvapi.Store.ModelWriter
import FvapiRef.Store.ModelIO

open Fvapi.Store Fvapi.Json

private def must : Except ModelIO.Failure ModelIO.Machine → IO ModelIO.Machine
  | .ok machine => pure machine
  | .error (.diagnostic name _) => throw (IO.userError s!"store-descriptions: {name}")
  | .error _ => throw (IO.userError "store-descriptions: operation failed")

private def attempts (machine : ModelIO.Machine) (call : String) : Nat :=
  ((machine.counts.filter fun count => count.call == call).map ModelIO.Count.attempts).sum

private def parent : ModelIO.Call := .openDirectory "$parent" "parent" "root_parent"

def main (args : List String) : IO Unit := do
  let mut machine := ModelIO.fresh 65536 16777216 65536 []
  for _ in List.range 32 do
    machine ← must (ModelIO.run { machine with program := [.before parent] })
    if (machine.descriptions.filter fun item => !item.closed).length ≠ 1 then
      throw (IO.userError "store-descriptions: positive live-description control")
    machine ← must (ModelIO.run { machine with program := [.before (.close "parent")] })
    if ¬ (machine.descriptions.filter fun item => !item.closed).isEmpty then
      throw (IO.userError "store-descriptions: close leaves live description")
  let ids := machine.events.toList.filterMap fun event =>
    if textAt event "kind" = "call_before" ∧ textAt event "call" = "close" then
      some (numberAt (field event "operands") "description") else none
  let fds := machine.events.toList.filterMap fun event =>
    if textAt event "kind" = "call_before" ∧ textAt event "call" = "close" then
      some (numberAt (field event "operands") "fd") else none
  if ids ≠ List.range' 1 32 ∨ fds ≠ List.replicate 32 3 ∨ machine.nextDescription ≠ 33 ∨
      machine.sequence ≠ 128 ∨ attempts machine "close" ≠ 32 then
    throw (IO.userError "store-descriptions: identity/count/guard trace")
  IO.FS.writeBinFile (args.headD ".lake/description-events.json")
    (Fvapi.Json.print (.arr machine.events.toList))
  let opened ← must (ModelIO.run { (ModelIO.fresh 65536 16777216 65536 []) with
    program := [.before parent] })
  let faulted := { opened with
    faults := { script := [⟨"close", some "root_parent", 1, .errno 5⟩] }
    program := [.before (.close "parent")] }
  let failed ← match ModelIO.run faulted with
    | .error (.operation _ failed) => pure failed
    | _ => throw (IO.userError "store-descriptions: positive close-error control")
  let cleaned ← must (ModelIO.run (ModelWriter.closing failed))
  if attempts failed "close" ≠ 1 ∨ attempts cleaned "close" ≠ 1 ∨
      failed.nextDescription ≠ 2 then
    throw (IO.userError "store-descriptions: error cleanup closes more than once")
  IO.println s!"store-descriptions: trace128, ids32, next33, close-error1; retained={
    machine.descriptions.length}/{failed.descriptions.length}/{cleaned.descriptions.length}"
  if ¬ machine.descriptions.isEmpty ∨ ¬ failed.descriptions.isEmpty ∨
      ¬ cleaned.descriptions.isEmpty then
    throw (IO.userError "store-descriptions: retired process metadata still retained")
  IO.println "store-descriptions: PASS"
