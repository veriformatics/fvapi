import Fvapi.Store.ObserveSize

namespace Fvapi.Store.ObserveSize

open Fvapi.Json ModelIO

abbrev liveImages (t : ModelTables.Core) (c : Count) : Nat × Nat × Count :=
  liveImagesBy image t c

abbrev fileWindow (c : Count) (inode : Nat) (slot : ModelTables.FileSlot) : Nat × Count :=
  fileWindowBy image c inode slot

abbrev fileWindows (t : ModelTables.Core) (c : Count) : Nat × Nat × Count :=
  fileWindowsBy image t c

/-- The exact tally (every body read): the proofs' reference. -/
def tally (machine : MachineOf ModelTables.Tables) : Nat × Count := tallyBy image machine

/-- The inline selection charge `(bytes, count)`: `bytes` = the frozen guard's printed observation
+ distinct raw attachment bytes. -/
def charge (machine : MachineOf ModelTables.Tables) : Nat × Nat :=
  let measured := tally machine
  (measured.1 + measured.2.data, measured.2.distinct)

/-- The frozen inline guard on the counts: `true` = the observation fits inline. -/
def fits (machine : MachineOf ModelTables.Tables) : Bool :=
  fitsOf machine.byteLimit (tally machine)

end Fvapi.Store.ObserveSize
