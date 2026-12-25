import Fvapi.Store.ObserveSize

/-! Store walks SW-N26a: the inline observation as a value, from the keyed tables in key order: what
an inline reply stands for (`ObserveReply.Inline.denote`; the driver writes it without building it).
Key-order folds = the frozen encoder's sorted orders under the runtime identity invariant; a keyed
exact-byte intern gives the first-use ids. `FvapiProof.Store.N26Build.build_eq`: = the frozen
`ModelObserve.encode`'s value over the projection. -/

namespace Fvapi.Store.ObserveBuild

open Fvapi.Json ModelIO

/-- First-use attachments + the exact-byte index body → id. -/
structure Arena where
  attachments : Array DevProtocol.Attachment := #[]
  index : Std.HashMap (List UInt8) String := {}

/-- The body's id: its first use's ordinal (as the frozen intern), found by key. -/
def intern (arena : Arena) (bytes : Bytes) : Arena × String :=
  match arena.index[bytes]? with
  | some id => (arena, id)
  | none =>
    let number := arena.attachments.size + 1
    let key := Fvapi.Hash.hex ((List.range 16).map fun index =>
      UInt8.ofNat (number / 256 ^ (15 - index) % 256)).toByteArray
    (⟨arena.attachments.push ⟨key, bytes.toByteArray⟩, arena.index.insert bytes key⟩, key)

def image (arena : Arena) (inode : Inode) : Arena × Value :=
  let interned := intern arena inode.bytes
  (interned.1, .object [("inode", .int inode.id), ("device", .int inode.device),
    ("type", .str (ModelObserve.kindName inode.kind)), ("data", .str interned.2)])

/-- One more image item, pushed. -/
def imageStep (acc : Arena × Array Value) (inode : Inode) : Arena × Array Value :=
  let step := image acc.1 inode
  (step.1, acc.2.push step.2)

/-- The live inodes' image items in key order. -/
def liveImages (t : ModelTables.Core) : Arena × Array Value :=
  t.inodes.foldl (fun acc _ entries => entries.foldl (fun acc entry => imageStep acc entry.1) acc)
    ({}, #[])

/-- One file window: its stable image, then its pending images oldest first. -/
def fileWindow (arena : Arena) (inode : Nat) (slot : ModelTables.FileSlot) : Arena × Value :=
  let stable : Arena × List (String × Value) := match slot.stable with
    | none => (arena, [])
    | some stableImage =>
      let step := image arena stableImage
      (step.1, [("stable", step.2)])
  let pending := (slot.pending.map id).foldl imageStep (stable.1, #[])
  (pending.1, .object ([("inode", .int inode), ("pending", .arr pending.2.toList)] ++ stable.2))

/-- One more file window object, pushed. -/
def windowStep (acc : Arena × Array Value) (inode : Nat) (slot : ModelTables.FileSlot) :
    Arena × Array Value :=
  let step := fileWindow acc.1 inode slot
  (step.1, acc.2.push step.2)

/-- The file windows in key order. -/
def fileWindows (t : ModelTables.Core) (arena : Arena) : Arena × Array Value :=
  t.files.foldl (fun acc inode slots => slots.foldl (fun acc slot =>
    windowStep acc inode slot.1) acc) (arena, #[])

/-- One parent's bindings in name order, pushed. -/
def bindingItems (parent : Nat) (names : ModelTables.NameMap) (out : Array Value) : Array Value :=
  names.foldl (fun out name entries => entries.foldl (fun out entry =>
    out.push (ModelObserve.bindingValue ⟨parent, name, entry.1⟩)) out) out

/-- One directory version's bindings array. -/
def version (directory : Nat) (names : ModelTables.NameMap) : Value :=
  .arr (bindingItems directory names #[]).toList

def directoryWindow (directory : Nat) (slot : ModelTables.DirSlot) : Value :=
  .object [("directory", .int directory), ("stable", version directory slot.stable),
    ("pending", .arr (slot.pending.map (version directory)))]

/-- The directory windows in key order. -/
def directoryWindows (t : ModelTables.Core) : Array Value :=
  t.directories.foldl (fun out directory slots => slots.foldl (fun out slot =>
    out.push (directoryWindow directory slot.1)) out) #[]

/-- The live bindings in (parent, name) order. -/
def liveBindings (t : ModelTables.Core) : Array Value :=
  t.names.foldl (fun out parent names => bindingItems parent names out) #[]

/-- The selector object (it reads the persistence's selector alone). -/
def selector (t : ModelTables.Core) : Value :=
  ModelObserve.selectorValue {
    live := ⟨[], []⟩
    files := []
    directories := []
    selector := t.selector
    root := t.root
    parent := t.parent
    lock := t.lock }

/-- The inline observation + its attachments (one sha256 per distinct attachment, in
`completeHeader`). -/
def build (machine : MachineOf ModelTables.Tables) :
    Except String (Value × List DevProtocol.Attachment) := do
  let t := machine.persistence.core
  let live := liveImages t
  let files := fileWindows t live.1
  let attachments := files.1.attachments.toList
  let model := Value.object [("root", .int t.root), ("parent", .int t.parent),
    ("lock", .int t.lock),
    ("live", .object [("inodes", .arr live.2.toList), ("bindings", .arr (liveBindings t).toList)]),
    ("files", .arr files.2.toList), ("directories", .arr (directoryWindows t).toList),
    ("selector", selector t)]
  let header ← DevProtocol.completeHeader (.object []) attachments
  return (Value.object [("sequence", .int machine.sequence),
    ("counts", .arr ((ModelObserve.sortCounts machine.counts).map ModelObserve.countValue)),
    ("events", .arr machine.events.toList), ("model", model),
    ("attachments", field header "blobs")], attachments)

end Fvapi.Store.ObserveBuild
