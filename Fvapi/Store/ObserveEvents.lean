import Fvapi.Store.ModelObserve
import Fvapi.Store.ObserveStart

/-! V15 of a run on real files (E-A67c): its sequence, counts + events, no image, so no section of
the model's has an item. The event values are the run's own: none is copied, nothing is printed to
be measured, and the frame writer puts a reply out in blocks. -/
namespace Fvapi.Store.ObserveEvents

open Fvapi.Json ModelIO

variable {σ : Type}

private def limit (machine : MachineOf σ) : Nat := min DevTransfer.pageBytes machine.byteLimit

private def counts (machine : MachineOf σ) : List Value :=
  (ModelObserve.sortCounts machine.counts).map ModelObserve.countValue

/-- The whole observation as one reply; `none` = it takes the paged form (E-A57 §1). -/
def inline (machine : MachineOf σ) (wrap : Value → Value) : Option Value :=
  let value := Value.object [("sequence", .int machine.sequence), ("counts", .arr (counts machine)),
    ("events", .arr machine.events.toList), ("attachments", .arr [])]
  if printSize value ≤ limit machine ∧ ObserveStart.replySize (wrap value) ≤ DevTransfer.pageBytes
  then some value else none

private def items (machine : MachineOf σ) : String → Array Value
  | "counts" => (counts machine).toArray
  | "events" => machine.events
  | "acknowledgments" => DevTransfer.acknowledgmentItems machine.acknowledged
  | _ => #[]

private def descriptor (machine : MachineOf σ) (transfer : DevTransfer.Transfer) : Value :=
  .object [("transfer", DevTransfer.transferValue transfer), ("epoch", .int machine.epoch),
    ("after_sequence", .int machine.afterSequence), ("sequence", .int machine.sequence),
    ("model", .bool false)]

/-- Every page a client can ask for fits: the one from each item, the empty one at a section's end.
An item's own page alone, or, where only the lack of a `next_position` lets it fit, the longest. -/
private def pagesFit (transfer : DevTransfer.Transfer) (page : Value → Value) : Bool :=
  transfer.sections.all fun sect =>
    let fits := fun position count => Decidable.decide (ObserveStart.replySize
      (page (DevTransfer.pageValue transfer sect position count)) ≤ transfer.limit)
    fits sect.items.size 0 && (List.range sect.items.size).all fun position =>
      fits position 1 || (DevTransfer.fitPage page transfer sect position).isSome

/-- The observation as a transfer; `none` = a reply it needs does not fit (E-A57 §§2–3). There is no
file to cut in parts, so the part size only has to be the largest whose descriptor fits. -/
def start (machine : MachineOf σ) (id : String) (request : Value) (reply page : Value → Value) :
    Option DevTransfer.Transfer := do
  let sections := (ObserveStart.names.map fun name =>
    (⟨name, items machine name, #[], 0⟩ : DevTransfer.Section)).toArray
  let sized := fun chunk =>
    let transfer : DevTransfer.Transfer := { id, kind := "observation", chunkBytes := chunk
                                             sections, request, start := .null
                                             limit := limit machine }
    { transfer with start := descriptor machine transfer }
  let chunk ← ObserveStart.search (fun chunk =>
      let start := (sized chunk).start
      machine.eventBytes + printSize start ≤ machine.byteLimit &&
        ObserveStart.replySize (reply start) ≤ limit machine)
    (fun _ => true) DevTransfer.chunkBytes
  if pagesFit (sized chunk) page then some (sized chunk) else none

end Fvapi.Store.ObserveEvents
