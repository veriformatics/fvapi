import Fvapi.Store.ModelObserve
import Fvapi.Store.DevTransfer

namespace Fvapi.Store.ModelCapture

open Fvapi.Json ModelIO DevTransfer

/-- Files in first-use order: (transfer-local id, frozen bytes, length). -/
private abbrev Files := Array (String × List UInt8 × Nat)

/-- One file id per image occurrence (E-A24b makes interning optional): the files order is then
first use across inodes → file_windows.stable → file_pending, as the inventory requires. -/
private def image (files : Files) (inode : Inode) : Files × Value :=
  let id := hex32 (files.size + 1)
  (files.push (id, inode.bytes, inode.bytes.length), .object [("inode", .int inode.id),
    ("device", .int inode.device), ("type", .str (ModelObserve.kindName inode.kind)),
    ("file", .str id)])

/-- E-A25b observation sections in exact inventory order (15, empty ones listed); `none` = no
model (pure backend: model windows empty). Event items share the machine's retained buffer;
image bytes stay suffixes of the frozen machine's lists. -/
def sections (machine : Option (MachineOf Persistence)) (acknowledgments : Hist Acknowledgment)
    (accepted : List String) (size : Nat := chunkBytes) : Array Section := Id.run do
  let mut files : Files := #[]
  let mut model : Array Value := #[]
  let mut counts : Array Value := #[]
  let mut events : Array Value := #[]
  let mut inodes : Array Value := #[]
  let mut bindings : Array Value := #[]
  let mut fileWindows : Array Value := #[]
  let mut filePending : Array Value := #[]
  let mut directoryWindows : Array Value := #[]
  let mut directoryStable : Array Value := #[]
  let mut directoryPending : Array Value := #[]
  let mut pendingBindings : Array Value := #[]
  if let some machine := machine then
    let p := machine.persistence
    model := #[.object [("root", .int p.root), ("parent", .int p.parent), ("lock", .int p.lock),
      ("selector", ModelObserve.selectorValue p)]]
    counts := (ModelObserve.sortCounts machine.counts).toArray.map ModelObserve.countValue
    events := machine.events
    for inode in p.live.inodes.mergeSort (fun a b => a.id ≤ b.id) do
      let (next, value) := image files inode
      files := next
      inodes := inodes.push value
    bindings := (ModelObserve.sortBindings p.live.bindings).toArray.map ModelObserve.bindingValue
    let windows := p.files.mergeSort fun a b => a.inode ≤ b.inode
    for window in windows do
      let mut members := [("inode", Value.int window.inode),
        ("pending", Value.int window.pending.length)]
      if let some inode := window.stable then
        let (next, value) := image files inode
        files := next
        members := ("stable", value) :: members
      fileWindows := fileWindows.push (.object members)
    for window in windows do
      for (inode, position) in window.pending.zipIdx do
        let (next, value) := image files inode
        files := next
        filePending := filePending.push (.object [("inode", .int window.inode),
          ("position", .int position), ("image", value)])
    for window in p.directories.mergeSort (fun a b => a.directory ≤ b.directory) do
      let directory := Value.int window.directory
      directoryWindows := directoryWindows.push (.object [("directory", directory),
        ("stable", .int window.stable.length), ("pending", .int window.pending.length)])
      for (binding, position) in (ModelObserve.sortBindings window.stable).zipIdx do
        directoryStable := directoryStable.push (.object [("directory", directory),
          ("position", .int position), ("binding", ModelObserve.bindingValue binding)])
      for (version, index) in window.pending.zipIdx do
        directoryPending := directoryPending.push (.object [("directory", directory),
          ("version", .int index), ("count", .int version.length)])
        for (binding, position) in (ModelObserve.sortBindings version).zipIdx do
          pendingBindings := pendingBindings.push (.object [("directory", directory),
            ("version", .int index), ("position", .int position),
            ("binding", ModelObserve.bindingValue binding)])
  let (dataItems, parts) := dataSection files size
  let acceptedItems := (accepted.zipIdx.map fun (ticket, position) => Value.object [
    ("position", .int position), ("ticket", .str ticket)]).toArray
  let plain := fun (name : String) (items : Array Value) => (⟨name, items, #[], 0⟩ : Section)
  return #[plain "model" model, plain "counts" counts, plain "events" events,
    plain "inodes" inodes, plain "bindings" bindings, plain "file_windows" fileWindows,
    plain "file_pending" filePending, plain "directory_windows" directoryWindows,
    plain "directory_stable" directoryStable, plain "directory_pending" directoryPending,
    plain "directory_pending_bindings" pendingBindings, plain "files" (fileItems files),
    ⟨"data", dataItems, parts, 0⟩, plain "acknowledgments" (acknowledgmentItems acknowledgments),
    plain "accepted" acceptedItems]

end Fvapi.Store.ModelCapture
