import Fvapi.Store.ModelIO
import Fvapi.Store.DevProtocol

namespace Fvapi.Store.ModelObserve

open Fvapi.Json ModelIO

private structure Arena where
  attachments : List DevProtocol.Attachment := []

private def intern (arena : Arena) (bytes : Bytes) : Arena × String :=
  match arena.attachments.find? (fun item => item.data.data.toList == bytes) with
  | some item => (arena, item.id)
  | none =>
    let number := arena.attachments.length + 1
    let key := Fvapi.Hash.hex ((List.range 16).map fun index =>
      UInt8.ofNat (number / 256 ^ (15 - index) % 256)).toByteArray
    (⟨arena.attachments ++ [⟨key, bytes.toByteArray⟩]⟩, key)

def kindName : NodeKind → String
  | .regular => "regular" | .directory => "directory" | .symlink => "symlink"

private def image (arena : Arena) (inode : Inode) : Arena × Value :=
  let (arena, data) := intern arena inode.bytes
  (arena, .object [("inode", .int inode.id), ("device", .int inode.device),
    ("type", .str (kindName inode.kind)), ("data", .str data)])

private def images (arena : Arena) (nodes : List Inode) : Arena × List Value :=
  nodes.foldl (fun (arena, values) node =>
    let (arena, value) := image arena node
    (arena, values ++ [value])) (arena, [])

def bindingValue (binding : Binding) : Value := .object [
  ("parent", .int binding.parent), ("name", .str binding.name), ("inode", .int binding.inode)]

/-- V15 binding order: parent, then name (String order = code-point = UTF-8 byte order). -/
def sortBindings (values : List Binding) : List Binding :=
  values.mergeSort fun a b => if a.parent = b.parent then a.name ≤ b.name else a.parent ≤ b.parent

private def bindings (values : List Binding) : Value :=
  .arr ((sortBindings values).map bindingValue)

private def selector (value : Selector) : Value := .object [
  ("inode", .int value.inode), ("generation", refValue value.generation.erase),
  ("number", .int value.number)]

def selectorValue (p : Persistence) : Value := .object ([
  ("initialized", .bool p.selector.initialized), ("renamed", .bool p.selector.renamed),
  ("root_barrier", .bool p.selector.rootBarrier)] ++
  optionalValue "durable" selector p.selector.durable ++
  optionalValue "replacement" selector p.selector.replacement)

private def windows (machine : MachineOf Persistence) : Arena × Value := Id.run do
  let p := machine.persistence
  let (arena, liveImages) := images {} (p.live.inodes.mergeSort fun a b => a.id ≤ b.id)
  let mut arena := arena
  let mut files : List Value := []
  for window in p.files.mergeSort (fun a b => a.inode ≤ b.inode) do
    let stable := match window.stable with
      | none => (arena, [])
      | some inode =>
        let (arena, value) := image arena inode
        (arena, [("stable", value)])
    arena := stable.1
    let (withPending, pending) := images arena window.pending
    arena := withPending
    files := files ++ [.object ([("inode", .int window.inode),
      ("pending", .arr pending)] ++ stable.2)]
  let orderedDirectories := p.directories.mergeSort fun a b => a.directory ≤ b.directory
  let directories := orderedDirectories.map fun window =>
    Value.object [("directory", .int window.directory), ("stable", bindings window.stable),
      ("pending", .arr (window.pending.map bindings))]
  return (arena, .object [("root", .int p.root), ("parent", .int p.parent), ("lock", .int p.lock),
    ("live", .object [("inodes", .arr liveImages), ("bindings", bindings p.live.bindings)]),
    ("files", .arr files), ("directories", .arr directories), ("selector", selectorValue p)])

def countValue (count : Count) : Value := .object [
  ("call", .str count.call), ("role", .str count.role), ("attempts", .int count.attempts),
  ("ok", .int count.ok), ("errors", .int count.errors)]

def sortCounts (counts : List Count) : List Count :=
  counts.mergeSort fun a b => if a.call = b.call then a.role ≤ b.role else a.call ≤ b.call

/-- Complete inline V15 value when it fits the configured bytes and one frame (≤ 1,024
attachments, ≤ 16 MiB); `none` selects the paged alternative (E-A25b), never truncation. -/
def encode (machine : MachineOf Persistence) :
    Except String (Option (Value × List DevProtocol.Attachment)) := do
  let (arena, model) := windows machine
  let header ← DevProtocol.completeHeader (.object []) arena.attachments
  let observation := Value.object [("sequence", .int machine.sequence),
    ("counts", .arr ((sortCounts machine.counts).map countValue)),
    ("events", .arr machine.events.toList), ("model", model),
    ("attachments", field header "blobs")]
  let bytes := (Fvapi.Json.print observation).size +
    (arena.attachments.map fun item => item.data.size).sum
  if min machine.byteLimit 16777216 < bytes ∨ 1024 < arena.attachments.length then
    return none
  return some (observation, arena.attachments)

end Fvapi.Store.ModelObserve
