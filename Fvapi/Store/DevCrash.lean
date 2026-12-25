import Fvapi.Store.ModelIO
import Fvapi.Store.DevProtocol

namespace Fvapi.Store.DevCrash

open Fvapi.Json

private def fileSchema : Schema := .union [
  .record [required "inode" (atom .number),
    required "persist" (enumeration ["stable", "absent"])],
  .record [required "inode" (atom .number), required "persist" (literal "image"),
    required "image" (atom .id128)]]

private def directorySchema : Schema := .record [required "directory" (atom .number),
  required "names" (.array 0 maxNumber (.record [required "name" (atom (.text 1 4096)),
    optional "inode" (atom .number)]))]

private def persistenceSchema : Schema := .record [
  required "files" (.array 0 maxNumber fileSchema),
  required "directories" (.array 0 maxNumber directorySchema),
  required "current" (enumeration ["old", "new"])]

def schema : Schema := .record [required "op" (literal "crash"),
  required "stop_id" (atom .positive), required "persistence" persistenceSchema,
  required "blobs" (.array 0 1024 .object)]

private def imageFile (window : FileWindow) (value : Value)
    (attachments : List DevProtocol.Attachment) : Except Unit (Option Inode) := do
  match textAt value "persist" with
  | "stable" => return window.stable
  | "absent" => return none
  | _ =>
    let some shape := window.Values.getLast? | throw ()
    let some attachment := attachments.find? (fun item => item.id == textAt value "image") |
      throw ()
    return some { shape with bytes := attachment.data.data.toList }

/-- One choice per file window in id order: the chosen inodes. -/
def decodeFiles (p : Persistence) (files : List Value) (attachments : List DevProtocol.Attachment) :
    Except Unit (List Inode) := do
  let fileWindows := p.files.mergeSort fun a b => a.inode ≤ b.inode
  if files.map (fun value => numberAt value "inode") ≠ fileWindows.map FileWindow.inode then
    throw ()
  let selected ← (fileWindows.zip files).mapM fun (window, value) =>
    imageFile window value attachments
  return selected.filterMap id

/-- One name list per directory window in id order, exactly the window's deduplicated names. -/
def decodeNames (p : Persistence) (directories : List Value) : Except Unit (List Binding) := do
  let directoryWindows := p.directories.mergeSort fun a b => a.directory ≤ b.directory
  if directories.map (fun value => numberAt value "directory") ≠
      directoryWindows.map DirectoryWindow.directory then throw ()
  let bindings ← (directoryWindows.zip directories).mapM fun (window, value) => do
    let known := ((window.stable :: window.pending).flatten.map Binding.name).eraseDups.mergeSort
      (fun a b => a ≤ b)
    let names := arrayAt value "names"
    if names.map (fun value => textAt value "name") ≠ known then throw ()
    return names.filterMap fun name =>
      ((member name "inode").bind Value.asInt?).map fun inode =>
        Binding.mk window.directory (textAt name "name") inode.toNat
  return bindings.flatten

/-- V06a is validated against these exact frozen identities before any image is installed. -/
def decode (p : Persistence) (header : Value) (attachments : List DevProtocol.Attachment) :
    Except Unit Image := do
  if ¬ Denotes schema header then throw ()
  let choice := field header "persistence"
  let files := arrayAt choice "files"
  let inodes ← decodeFiles p files attachments
  let bindings ← decodeNames p (arrayAt choice "directories")
  let image : Image := ⟨inodes, bindings⟩
  let used := files.filterMap fun value => (member value "image").bind Value.asStr?
  if ¬ attachments.all (fun attachment => attachment.id ∈ used) then throw ()
  if p.selector.initialized then
    let chosen := if textAt choice "current" = "old" then p.selector.durable
      else p.selector.replacement.or p.selector.durable
    if image.binding p.root "CURRENT" ≠ chosen.map Selector.inode then throw ()
  if ¬ crashImage p image then throw ()
  return image

/-- Crash discards process ownership; every chosen file/name is the new stable image. -/
def install (before : ModelIO.MachineOf Persistence) (image : Image) :
    ModelIO.MachineOf Persistence :=
  let p := before.persistence
  let selected := do
    let inode ← image.binding p.root "CURRENT"
    let node ← image.inode inode
    if node.kind ≠ .regular then none else do
      let current ← (decodeCurrent node.bytes).toOption
      let some (.record reference) := objectRefOf (field current "generation") | none
      some (Selector.mk inode ⟨reference.digest, reference.bytes⟩ (numberAt current "number"))
  let persistence : Persistence := {
    live := image
    files := image.inodes.map fun inode => ⟨inode.id, some inode, []⟩
    directories := (image.inodes.filter fun inode => inode.kind == .directory).map fun inode =>
      ⟨inode.id, image.bindings.filter (fun binding => binding.parent == inode.id), []⟩
    selector := ⟨p.selector.initialized && selected.isSome, selected, none, false, true⟩
    root := p.root
    parent := p.parent
    lock := p.lock }
  { before with
    persistence := persistence
    descriptions := []
    readBuffers := []
    locked := none
    unkeyedIndex := none
    entropyActive := none
    entropyPurpose := none
    entropyOffset := 0
    collectingEntropy := false
    lastFact := none
    instanceId := none
    lastEntropy := none
    allocating := none
    currentTemp := none
    activeJob := none
    primaryError := none
    secondaryError := none
    cleanupCompleted := false
    retries := 0
    faults := { before.faults with armed := none }
    program := []
    stopped := none
    cut := none
    installed := false
    acquisition := none
    openedRoot := none
    currentAttempted := false }

end Fvapi.Store.DevCrash
