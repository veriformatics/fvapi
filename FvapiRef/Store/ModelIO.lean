import Fvapi.Store.ModelIO
import FvapiRef.Store.Fixture
import FvapiRef.Store.Persistence

namespace Fvapi.Store.ModelIO

open Fvapi.Json ModelTables

variable {σ : Type}

/-- The frozen list persistence: every method = the expression the interpreter used before the
skeleton was shared (pinned to lane `1de98d5`). -/
instance : ModelStore Persistence where
  fresh := freshParent
  inode p := p.live.inode
  binding p := p.live.binding
  step := Fvapi.Store.step
  windowCount p := p.files.length + p.directories.length
  liveBytes p := (p.live.inodes.map fun inode => inode.bytes.size).sum
  source root p path := sourceFromImage root p.live path
  root p := p.root
  selector p := p.selector
  withLock p lock := { p with lock }
  withRoot p root := { p with root }

abbrev Failure := FailureOf Tables

theorem waits_model [ModelStore σ] (machine : MachineOf σ) : waits machine = false := rfl

end Fvapi.Store.ModelIO
