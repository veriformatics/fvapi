import Fvapi.Store.Engine

/-! The limits that a service runs its store with (contract `docs/contracts/U4C-load.md` § 4: what
each number rests on). Charges, not bytes of the process: what the process holds = § 4 P6. -/
namespace Fvapi.Store.Engine

open Fvapi.Sys

/-- `batchRetainedBytes`: the least power of two that takes every command a client can send, over
the store of two years. `cursorHandles`: every reader's hold of the lock looks at each live cursor.
Pins + tails without an end: a view is charged objects that all views share, a service writes no
checkpoints. -/
def service : Limits := {
  queueCommands := 256, queueRetainedBytes := 1073741824, queueReplyBytes := 134217728
  batchCommands := 256, batchRetainedBytes := 536870912
  cursorHandles := 4096, cursorBytes := 4294967296, pinnedBytes := maxNumber
  replyBytes := 134217728, tailOperations := maxNumber, tailBytes := maxNumber
  cursorLifetime := 300000 }

def Settings.service (root : Files.RootPath) : Settings :=
  { root, limits := Engine.service, inboxEntries := 1024, inboxBytes := 268435456 }

/-- What `init` + `open'` ask of limits. -/
theorem service_starts : service.Valid ∧ service.batchCommands ≤ 1024 := by decide

end Fvapi.Store.Engine
