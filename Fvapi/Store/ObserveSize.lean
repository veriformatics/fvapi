import Fvapi.Store.ModelObserve
import Fvapi.Store.ModelTables
import Fvapi.Json.Size

/-! Store walks SW-N26a: the inline observation's selection charge (the frozen `ModelObserve.encode`
guard's `bytes` + attachment count) counted over the keyed tables: no observation `Value`, no print,
no sorted copy, no attachment byte copy; the frozen guard decided on the counts (early exit). Sizes
are order-independent (fixed-width ids + digests; object members sum alike in any order), so the
fold follows the tables' own key order. `FvapiProof.Store.N26Size`: `fits` = the frozen guard over
the projection. -/

namespace Fvapi.Store.ObserveSize

open Fvapi.Json ModelIO

/-- A fixed-width placeholder id: every attachment / file id prints as 32 hex digits. -/
def id32 : String := Fvapi.Hash.hex (ByteArray.mk (Array.replicate 16 0))

/-- A fixed-width placeholder digest: every sha256 prints as 64 hex digits. -/
def hex64 : String := Fvapi.Hash.hex (ByteArray.mk (Array.replicate 32 0))

/-- One image occurrence's item, as the frozen encoder prints it (its id at the fixed width). -/
def imageValue (inode : Inode) : Value := .object [("inode", .int inode.id),
  ("device", .int inode.device), ("type", .str (ModelObserve.kindName inode.kind)),
  ("data", .str id32)]

/-- One distinct attachment's outer metadata, as `completeHeader` prints it. -/
def metaValue (bytes : Nat) : Value := .object [("id", .str id32), ("bytes", .int bytes),
  ("sha256", .str hex64)]

/-- Running counts over the distinct bodies (exact bytes, borrowed keys): their count, outer
metadata size and raw bytes. -/
structure Count where
  seen : Std.HashSet (List UInt8) := {}
  distinct : Nat := 0
  metadata : Nat := 0
  data : Nat := 0

/-- One image occurrence: a first-use body joins the distinct set. -/
def image (c : Count) (inode : Inode) : Count :=
  if c.seen.contains inode.bytes then c
  else { c with
    seen := c.seen.insert inode.bytes
    distinct := c.distinct + 1
    metadata := c.metadata + printSize (metaValue inode.bytes.length)
    data := c.data + inode.bytes.length }

/-- Printed size of an array from its elements' size sum + count (no element list built). -/
def arrSize (sum count : Nat) : Nat := if count = 0 then 2 else sum + count + 1

/-- Printed size of one object member `"key":value` from the value's size. -/
def memberSize (key : String) (value : Nat) : Nat := strSize key + 1 + value

/-- Printed size of an object from its members' size sum + count (members print in any order). -/
def objSize (sum count : Nat) : Nat := if count = 0 then 2 else sum + count + 1

/-- The live inodes' image items: (Σ item sizes, item count, the counts run by `img`), in key
order. -/
def liveImagesBy (img : Count → Inode → Count) (t : ModelTables.Core) (c : Count) :
    Nat × Nat × Count :=
  t.inodes.foldl (fun acc _ entries =>
    entries.foldl (fun acc entry =>
      (acc.1 + printSize (imageValue entry.1), acc.2.1 + 1, img acc.2.2 entry.1)) acc)
    (0, 0, c)

abbrev liveImages (t : ModelTables.Core) (c : Count) : Nat × Nat × Count :=
  liveImagesBy image t c

/-- The live bindings array: (Σ item sizes, item count), in key order. -/
def liveBindings (t : ModelTables.Core) : Nat × Nat :=
  t.names.foldl (fun acc parent names =>
    names.foldl (fun acc name entries =>
      entries.foldl (fun acc entry =>
        (acc.1 + printSize (ModelObserve.bindingValue ⟨parent, name, entry.1⟩), acc.2 + 1)) acc)
      acc) (0, 0)

/-- One file window's object size + the counts run by `img` (its stable image, then its pending
ones). -/
def fileWindowBy (img : Count → Inode → Count) (c : Count) (inode : Nat)
    (slot : ModelTables.FileSlot) : Nat × Count :=
  let stable : Option Nat × Count := match slot.stable with
    | some stableImage => (some (printSize (imageValue stableImage)), img c stableImage)
    | none => (none, c)
  let pending := slot.pending.newest.foldl (fun acc pendingImage =>
    (acc.1 + printSize (imageValue pendingImage), acc.2.1 + 1, img acc.2.2 pendingImage))
    (0, 0, stable.2)
  let members := memberSize "inode" (intSize inode) +
    memberSize "pending" (arrSize pending.1 pending.2.1)
  match stable.1 with
  | some size => (objSize (members + memberSize "stable" size) 3, pending.2.2)
  | none => (objSize members 2, pending.2.2)

abbrev fileWindow (c : Count) (inode : Nat) (slot : ModelTables.FileSlot) : Nat × Count :=
  fileWindowBy image c inode slot

/-- The file windows array: (Σ object sizes, count, the counts run by `img`), in key order. -/
def fileWindowsBy (img : Count → Inode → Count) (t : ModelTables.Core) (c : Count) :
    Nat × Nat × Count :=
  t.files.foldl (fun acc inode slots =>
    slots.foldl (fun acc slot =>
      let window := fileWindowBy img acc.2.2 inode slot.1
      (acc.1 + window.1, acc.2.1 + 1, window.2)) acc) (0, 0, c)

abbrev fileWindows (t : ModelTables.Core) (c : Count) : Nat × Nat × Count :=
  fileWindowsBy image t c

/-- One directory version's bindings array size. -/
def versionSize (directory : Nat) (names : ModelTables.NameMap) : Nat :=
  let sized := names.foldl (fun acc name entries =>
    entries.foldl (fun acc entry =>
      (acc.1 + printSize (ModelObserve.bindingValue ⟨directory, name, entry.1⟩), acc.2 + 1)) acc)
    (0, 0)
  arrSize sized.1 sized.2

/-- One directory window's object size. -/
def directoryWindow (directory : Nat) (slot : ModelTables.DirSlot) : Nat :=
  let pending := slot.pending.newest.foldl (fun acc names =>
    (acc.1 + versionSize directory names, acc.2 + 1)) (0, 0)
  objSize (memberSize "directory" (intSize directory) +
    memberSize "stable" (versionSize directory slot.stable) +
    memberSize "pending" (arrSize pending.1 pending.2)) 3

/-- The directory windows array: (Σ object sizes, count), in key order. -/
def directoryWindows (t : ModelTables.Core) : Nat × Nat :=
  t.directories.foldl (fun acc directory slots =>
    slots.foldl (fun acc slot => (acc.1 + directoryWindow directory slot.1, acc.2 + 1)) acc)
    (0, 0)

/-- The selector object's size (it reads the persistence's selector alone). -/
def selectorSize (t : ModelTables.Core) : Nat :=
  printSize (ModelObserve.selectorValue {
    live := ⟨[], []⟩
    files := []
    directories := []
    selector := t.selector
    root := t.root
    parent := t.parent
    lock := t.lock })

/-- The model object's size from its parts' (Σ sizes, count) pairs. -/
def modelSize (t : ModelTables.Core) (inodes bindings files directories : Nat × Nat) : Nat :=
  objSize (memberSize "root" (intSize t.root) + memberSize "parent" (intSize t.parent) +
    memberSize "lock" (intSize t.lock) +
    memberSize "live" (objSize (memberSize "inodes" (arrSize inodes.1 inodes.2) +
      memberSize "bindings" (arrSize bindings.1 bindings.2)) 2) +
    memberSize "files" (arrSize files.1 files.2) +
    memberSize "directories" (arrSize directories.1 directories.2) +
    memberSize "selector" (selectorSize t)) 7

/-- The observation object's size from its parts. -/
def observationSize (sequence : Nat) (counts events : Nat × Nat) (model : Nat)
    (blobs : Nat × Nat) : Nat :=
  objSize (memberSize "sequence" (intSize sequence) +
    memberSize "counts" (arrSize counts.1 counts.2) +
    memberSize "events" (arrSize events.1 events.2) + memberSize "model" model +
    memberSize "attachments" (arrSize blobs.1 blobs.2)) 5

/-- The inline observation's printed size + the final counts run by `img` (its distinct
attachments: count, outer metadata size, raw bytes). -/
def tallyBy (img : Count → Inode → Count) (machine : MachineOf ModelTables.Tables) : Nat × Count :=
  let t := machine.persistence.core
  let live := liveImagesBy img t {}
  let files := fileWindowsBy img t live.2.2
  let c := files.2.2
  let model := modelSize t (live.1, live.2.1) (liveBindings t) (files.1, files.2.1)
    (directoryWindows t)
  let counts := machine.counts.foldl (fun acc count =>
    (acc.1 + printSize (ModelObserve.countValue count), acc.2 + 1)) (0, 0)
  let events := machine.events.foldl (fun acc event => (acc.1 + printSize event, acc.2 + 1)) (0, 0)
  (observationSize machine.sequence counts events model (c.metadata, c.distinct), c)

/-- The exact tally (every body read): the proofs' reference. -/
def tally (machine : MachineOf ModelTables.Tables) : Nat × Count := tallyBy image machine

/-- The decision is fixed by the bodies alone: the distinct raw bytes exceed the limit, or a
1,025th distinct body. -/
def over (limit : Nat) (c : Count) : Bool :=
  Decidable.decide (limit < c.data) || Decidable.decide (1024 < c.distinct)

/-- `image`, reading no body once the distinct raw bytes or the distinct bodies are over
(`over`). -/
def imageCut (limit : Nat) (c : Count) (inode : Inode) : Count :=
  if over limit c then c else image c inode

/-- The shipped tally: no body is read once the distinct raw bytes or the distinct bodies are over
(`N26Size.tallyCut_spec`: the decision of `tally`, and = `tally` on a fit; `N26Size.fitsCut_eq`: the
shipped decision). A no-fit fixed by item widths alone still visits every row. -/
def tallyCut (machine : MachineOf ModelTables.Tables) : Nat × Count :=
  tallyBy (imageCut (min machine.byteLimit 16777216)) machine

/-- The inline selection charge `(bytes, count)`: `bytes` = the frozen guard's printed observation
+ distinct raw attachment bytes. -/
def charge (machine : MachineOf ModelTables.Tables) : Nat × Nat :=
  let measured := tally machine
  (measured.1 + measured.2.data, measured.2.distinct)

/-- The frozen inline guard on a tally: `true` = the observation fits inline. -/
def fitsOf (byteLimit : Nat) (measured : Nat × Count) : Bool :=
  !(Decidable.decide (min byteLimit 16777216 < measured.1 + measured.2.data) ||
    Decidable.decide (1024 < measured.2.distinct))

/-- The frozen inline guard on the counts: `true` = the observation fits inline. -/
def fits (machine : MachineOf ModelTables.Tables) : Bool :=
  fitsOf machine.byteLimit (tally machine)

/-- The shipped guard: `fits` decided on the early-exit tally. -/
def fitsCut (machine : MachineOf ModelTables.Tables) : Bool :=
  fitsOf machine.byteLimit (tallyCut machine)

end Fvapi.Store.ObserveSize
