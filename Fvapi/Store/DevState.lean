import Fvapi.Store.DevConfig
import Fvapi.Store.DevProtocol
import Fvapi.Store.Queue
import Fvapi.Store.ModelIO
import Fvapi.Store.DevTransfer
import Fvapi.Store.ObserveReply
import Fvapi.Sys.Files.Types

namespace Fvapi.Store.DevRuntime

open Fvapi.Json

inductive Backend where
  | pure | model | native (root : Fvapi.Sys.Files.RootPath)

inductive Trap where
  | usage
  | capability (name : String)

structure SavedState where
  config : Option DevConfig.Config
  root : Option SealedRoot
  staged : CandidateData
  founder : String
  instanceId : String
  opened : Bool
  poisoned : Bool
  reads : ReadState
  queue : QueueState

structure DeferredPublication where
  mode : NamespaceMode
  before : SealedRoot
  tickets : List String
  unkeyed : List Nat

structure Evaluated where
  target : SavedState
  header : Value
  publication : Option DeferredPublication := none

structure Evaluation where
  purpose : ModelIO.EntropyPurpose
  program : EntropyDemand (Except Trap Evaluated)
  issued : Bool := false
  /-- The command the issued acquisition serves (`EntropyDemand.next`). -/
  command : Option Nat := none

structure Deferred where
  target : SavedState
  header : Value
  request : Value
  tickets : List String
  /-- The tickets waiting when the run began, itself included. -/
  queued : List PendingTicket
  evaluation : Option Evaluation := none
  /-- E-A50: the forecast predicted a driver-usage continuation; a normal header here = an
  unsound forecast, never an unreserved reply. -/
  noNormalHeader : Bool := false

/-- The ids V06 lists for a pause: built when one is read, not per run (E-A40: a queue can outgrow
any bound the run's own work has). -/
def Deferred.accepted (pending : Deferred) : List String := pending.queued.map PendingTicket.id

/-- A session's state over the world `σ` its machine runs in (contract
`docs/contracts/U4B-native.md` R1): `Tables` = the model + pure backends, `Held` = native. -/
structure StateOf (σ : Type) where
  config : Option DevConfig.Config := none
  root : Option SealedRoot := none
  staged : CandidateData := {}
  founder : String := ""
  instanceId : String := ""
  opened : Bool := false
  poisoned : Bool := false
  reads : ReadState := {}
  queue : QueueState := {}
  model : Option (ModelIO.MachineOf σ) := none
  pending : Option Deferred := none
  /-- E-A24b: the one live diagnostic transfer + the run-local id counter (never reused). -/
  transfer : Option DevTransfer.Transfer := none
  transferNext : Nat := 1
  /-- Pure backend's V08a acknowledgment log (the model keeps its own in the machine);
  release-completion never erases it. -/
  acknowledged : Hist Acknowledgment := {}
  /-- The root that a failed publication may have left in CURRENT, until a later one is installed:
  what a paused export's selection may be while `root` = the last installed one (E-A72). -/
  replaced : Option SealedRoot := none

abbrev State := StateOf ModelTables.Tables

structure ResponseOf (σ : Type) where
  state : StateOf σ
  reply : ObserveReply.Reply

abbrev Response := ResponseOf ModelTables.Tables

variable {σ : Type}

/-- A built reply's header; an inline observation has none before it is written
(`ObserveReply.Reply.denote` = what it writes). -/
def ResponseOf.header (response : ResponseOf σ) : Value :=
  match response.reply with
  | .value header _ => header
  | .inline _ => .null

def ResponseOf.attachments (response : ResponseOf σ) : List DevProtocol.Attachment :=
  match response.reply with
  | .value _ attachments => attachments
  | .inline _ => []

def saveState (state : StateOf σ) : SavedState := ⟨state.config, state.root, state.staged,
  state.founder, state.instanceId, state.opened, state.poisoned, state.reads, state.queue⟩

/-- A saved state in force again, no transfer held. The transfer counter is no part of it: whoever
restores inside one operation passes the current one on (E-A24b: a run never reuses an id). -/
def restoreState (saved : SavedState) (model : Option (ModelIO.MachineOf σ)) : StateOf σ :=
  { config := saved.config
    root := saved.root
    staged := saved.staged
    founder := saved.founder
    instanceId := saved.instanceId
    opened := saved.opened
    poisoned := saved.poisoned
    reads := saved.reads
    queue := saved.queue
    model := model }

end Fvapi.Store.DevRuntime
