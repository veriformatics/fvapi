import Fvapi.Store.ActiveWork
import Fvapi.Store.Snapshot
import Fvapi.Store.RuntimeError
import Fvapi.Store.Read

namespace Fvapi.Store

open Fvapi.Json

structure PendingTicket where
  id : String
  command : Value
  /-- E-A54's charge A of the waiting input: one share of a drain's input charge. -/
  retained : Nat
  reply : Nat
  detached : Bool := false
  /-- E-A40: the active work certified for this ticket behind every ticket accepted before it. -/
  load : ActiveWork.Load := {}

/-- What the queue holds for one ticket: its input charge, the command again (a decoded string can
occupy twice its length), the ticket itself with its load + its list cell (≤ 512 B). -/
def PendingTicket.held (ticket : PendingTicket) : Nat :=
  ticket.retained + DevBudget.heldValue ticket.command + 512

structure CompletedTicket where
  id : String
  result : Value
  reply : Nat

structure QueueState where
  waiting : List PendingTicket := []
  completed : List CompletedTicket := []

def QueueState.usage (queue : QueueState) : Usage :=
  { commands := queue.waiting.length
    retainedBytes := queue.waiting.foldl (fun total ticket => total + ticket.held) 0
    replyBytes := queue.waiting.foldl (fun total ticket => total + ticket.reply) 0 }

def QueueState.replyBytes (queue : QueueState) : Nat :=
  queue.waiting.foldl (fun total ticket => total + ticket.reply) 0 +
    queue.completed.foldl (fun total ticket => total + ticket.reply) 0

/-- The active work of everything accepted before the next ticket. -/
def QueueState.load (queue : QueueState) : ActiveWork.Load :=
  queue.waiting.foldl (fun total ticket => total.add ticket.load) {}

def QueueState.contains (queue : QueueState) (id : String) : Bool :=
  queue.waiting.any (fun ticket => ticket.id == id) ||
    queue.completed.any (fun ticket => ticket.id == id)

/-- Admission transfers the entire reservation atomically. Cancellation after this point
changes only the waiter attachment; the writer keeps its command, inputs and reservation. -/
def enqueueTicket (limits : Limits) (queue : QueueState) (ticket : PendingTicket) :
    Except RuntimeError QueueState := do
  if queue.contains ticket.id then throw (.semantic .duplicate)
  if limits.batchRetainedBytes < ticket.retained then throw (.busy "batch_retained_bytes")
  let add : Usage := {
    commands := 1, retainedBytes := ticket.held, replyBytes := ticket.reply }
  match reserve limits queue.usage add with
  | .error resource => throw (.busy (resourceName resource))
  | .ok _ => pure ()
  if limits.replyBytes < queue.replyBytes + ticket.reply then throw (.busy "driver_reply")
  return { queue with waiting := queue.waiting ++ [ticket] }

def cancelTicket (queue : QueueState) (id : String) :
    Except RuntimeError (QueueState × String) :=
  if queue.completed.any (fun ticket => ticket.id == id) then .ok (queue, "already_completed")
  else if queue.waiting.any (fun ticket => ticket.id == id) then
    .ok ({ queue with waiting := queue.waiting.map fun ticket =>
      if ticket.id = id then { ticket with detached := true } else ticket }, "detached_accepted")
  else .error (.semantic .invalid)

def releaseCompletion (queue : QueueState) (id : String) : Except RuntimeError QueueState :=
  if queue.completed.any (fun ticket => ticket.id == id) then
    .ok { queue with completed := queue.completed.filter (fun ticket => ticket.id != id) }
  else .error (.semantic .invalid)

private def fittingPrefix (count bytes : Nat) : List PendingTicket → List PendingTicket
  | [] => []
  | ticket :: rest =>
    if count = 0 ∨ bytes < ticket.retained then []
    else ticket :: fittingPrefix (count - 1) (bytes - ticket.retained) rest

/-- The waiting FIFO prefix whose commands + input charges fit an active batch, within the 1,024
results one drain reply can list (V11, E-A60). -/
def drainPrefix (limits : Limits) (queue : QueueState) : List PendingTicket :=
  fittingPrefix (min limits.batchCommands 1024) limits.batchRetainedBytes queue.waiting

/-- The tickets one drain runs: the longest such prefix whose active work fits `root`, never below
its head, whose certificate covers it (E-A40). `staged` = the staged objects. -/
def drainSelection (limits : Limits) (root : SealedRoot) (staged : Nat) (queue : QueueState) :
    List PendingTicket :=
  let fitting := drainPrefix limits queue
  fitting.take (ActiveWork.fitting limits root staged (fitting.map PendingTicket.load))

def settleTickets (queue : QueueState) (selected : List PendingTicket) (results : List Value)
    (charge : String → Value → Nat) : Except RuntimeError QueueState :=
  if selected.length ≠ results.length ∨
      selected.map PendingTicket.id ≠ (queue.waiting.take selected.length).map PendingTicket.id ∨
      (selected.zip results).any (fun (ticket, result) =>
        ticket.reply < charge ticket.id result) then
    .error (.semantic .invalid)
  else .ok { queue with
    waiting := queue.waiting.drop selected.length
    -- In front: a settlement never copies the terminals still retained (ids are unique).
    completed := (selected.zip results).foldl (fun completed (ticket, result) =>
      ⟨ticket.id, result, charge ticket.id result⟩ :: completed) queue.completed }

end Fvapi.Store
