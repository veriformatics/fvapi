import Fvapi.Store.ModelIO
import Fvapi.Sys.Files.Types

/-! The world of a store on real files (contract `docs/contracts/U4B-native.md` R1–R4): what the
configuration fixed + what the kernel has told this process of the descriptors it holds. `request` =
the one libc call behind a policy call, `take` = what its answer leaves. -/
namespace Fvapi.Store

open Fvapi.Sys ModelIO

/-- One description: the policy's path for it + what `fstat` told. -/
structure Held.Entry where
  id : Nat
  /-- From the root (`""`); `$parent` = the directory that holds it. -/
  path : String
  facts : Option Files.Facts := none
  deriving Repr

/-- No image + no bytes beside a read buffer of the machine. -/
structure Held where
  root : Files.RootPath
  /-- V14/V15 are kept (a test driver's runs, unless they measure what a service's runs cost). -/
  observed : Bool := false
  /-- Candidates come from the configured tapes (a test driver's runs). -/
  taped : Bool := false
  entries : List Held.Entry := []
  /-- The kernel's bytes for the candidate being drawn. -/
  drawn : Bytes := .empty
  /-- The image an accepted import asks for (test driver): the loop makes it before the reply. -/
  wanted : Option (List FixtureNode) := none
  deriving Repr

namespace Held

private def entry (machine : MachineOf Held) (found : Description) : Option Entry :=
  machine.persistence.entries.find? (·.id == found.id)

private def told (machine : MachineOf Held) (found : Description) : Option Files.Facts :=
  (entry machine found).bind Entry.facts

private def fromRoot (path : String) : String := if path = "$root" then "" else path

/-- The latest live description that was opened as `path`. -/
def holder (machine : MachineOf Held) (path : String) : Option Description :=
  machine.descriptions.reverse.find? fun item =>
    !item.closed && (entry machine item).any (·.path == fromRoot path)

/-- The open directory + the one component behind `path`; `none` = no call can be made for it. -/
def place (machine : MachineOf Held) (path : String) : Option (Description × String) := do
  let (folder, name) := if path = "$root" then ("$parent", machine.persistence.root.name)
    else (parentPath path, (components path).getLast?.getD "")
  if ¬ Files.Component name then none
  let directory ← holder machine folder
  return (directory, name)

/-! Reads (E-A65). -/

/-- The longest file that can be the one a slot is read for: a longer one is walked to its end, not
kept. -/
private def longest (machine : MachineOf Held) (slot : String) : Option Nat :=
  if slot = "current" then some currentBound
  else if slot = "selected" then
    match machine.acquisition.bind Acquisition.suspended with
    | some suspended => match suspended.traversal.tasks with
      | .enter reference :: _ => some reference.bytes
      | _ => some 0
    | none => some 0
  else none

private def size (machine : MachineOf Held) (found : Description) : Nat :=
  ((told machine found).map Files.Facts.size).getD 0

/-- How much the next read asks for: what is left of the size `fstat` told, in small steps where
nothing is kept (a file that is compared with its job, or too long); at that size one byte. -/
def width (machine : MachineOf Held) (found : Description) : Nat :=
  let size := size machine found
  let kept := machine.activeJob.isNone && (longest machine found.slot).all (size ≤ ·)
  if found.position = size then 1
  else if found.position < size ∧ kept then min 1073741824 (size - found.position)
  else if found.position < size then min 65536 (size - found.position)
  else 65536

/-- Stands for bytes that were not kept: too long, so not the `length` bytes asked for. -/
private def unfit (length : Nat) : Bytes := if length = 0 then ⟨#[0]⟩ else .empty

/-- The read buffer once `bytes` more of `found` are read. For a file reused for a job: empty = the
job's own bytes so far, and all of them at its end. -/
private def buffered (machine : MachineOf Held) (found : Description) (bytes : Bytes) : Bytes :=
  let size := size machine found
  let prior := ((machine.readBuffers.find? fun item => item.1 == found.id).map Prod.snd).getD .empty
  match machine.activeJob with
  | some job =>
    if prior.size = 0 ∧ sameRun job.bytes found.position bytes 0 bytes.size ∧
        (bytes.size = 0 → found.position = job.bytes.size) then .empty else ⟨#[0]⟩
  | none =>
    let kept := if found.position < size then joined prior bytes else prior
    match longest machine found.slot with
    | some length => if length < size then unfit length else kept
    | none => kept

/-! Answers. -/

private def moved (machine : MachineOf Held) (found : Description) (count : Nat) :
    MachineOf Held :=
  { machine with descriptions := machine.descriptions.map fun item =>
      if item.id = found.id then { item with position := item.position + count } else item }

private def opened (machine : MachineOf Held) (path slot role : String) (file : Nat) :
    Option (MachineOf Held × Nat) :=
  if machine.descriptions.any (fun item => !item.closed && item.fd == file) then none else
  let entries := machine.persistence.entries.filter fun known =>
    machine.descriptions.any (·.id == known.id)
  some ({ machine with
    descriptions := machine.descriptions ++
      [⟨machine.nextDescription, file, 0, slot, role, 0, false⟩]
    nextDescription := machine.nextDescription + 1
    persistence := { machine.persistence with
      entries := entries ++ [⟨machine.nextDescription, fromRoot path, none⟩] } }, file)

/-- `fstat`'s facts + a run-local identity (E-A67c): that of a live description of the same file,
else a new one. -/
private def identified (machine : MachineOf Held) (found : Description) (facts : Files.Facts) :
    MachineOf Held :=
  let known := machine.descriptions.find? fun item => !item.closed && item.inode != 0 &&
    (told machine item).any fun other => other.device == facts.device && other.inode == facts.inode
  let identity := (known.map Description.inode).getD machine.nextInode
  { machine with
    descriptions := machine.descriptions.map fun item =>
      if item.id = found.id then { item with inode := identity } else item
    nextInode := if known.isSome then machine.nextInode else machine.nextInode + 1
    persistence := { machine.persistence with
      entries := machine.persistence.entries.map fun item =>
        if item.id = found.id then { item with facts := some facts } else item } }

/-- `bytes` more of a candidate. The driver's comes from its tape, the kernel's count alone counts
(E-A26); a service's sixteen bytes are the candidate. -/
private def draw (machine : MachineOf Held) (bytes : Bytes) :
    Except RuntimeError (MachineOf Held × Nat) :=
  if machine.persistence.taped then
    match machine.entropyActive with
    | some (.candidate id) => if Hex 32 id then .ok (machine, bytes.size)
        else .error (.semantic .entropyUnavailable)
    | _ => .error (.semantic .entropyUnavailable)
  else
    let drawn := if machine.entropyOffset = 0 then bytes else joined machine.persistence.drawn bytes
    if drawn.size < 16 then
      .ok ({ machine with persistence := { machine.persistence with drawn } }, bytes.size)
    else .ok ({ machine with
      persistence := { machine.persistence with drawn := .empty }
      entropyActive := some (.candidate (Fvapi.Hash.hex drawn)) }, bytes.size)

/-- What `settle` takes for `call`'s answer; `none` = no answer to that call: the boundary is
broken. -/
def take (machine : MachineOf Held) (call : Call) (reply : Files.Reply) :
    Option (Except RuntimeError (MachineOf Held × Nat)) :=
  let found := fun slot => (description machine slot).toOption
  match call, reply with
  -- No error has the number 0.
  | _, .errno 0 => none
  | _, .errno code => some (.error (.io (callName call) (.errno code) none))
  | .openDirectory path slot role, .opened file | .openRead path slot role, .opened file =>
    (opened machine path slot role file).map .ok
  | .create path slot role, .opened file =>
    (opened machine path slot role file).map fun (machine, file) =>
      .ok (if role = "lock" then { machine with lockCreated := true } else machine, file)
  | .stat slot _, .facts facts => (found slot).map fun found =>
      .ok (identified machine found facts, 0)
  | .read slot, .bytes bytes => (found slot).bind fun found =>
      if width machine found < bytes.size then none else
      let readBuffers := machine.readBuffers.filter (fun item => item.1 != found.id) ++
        [(found.id, buffered machine found bytes)]
      some (.ok ({ moved machine found bytes.size with readBuffers }, bytes.size))
  | .write slot bytes, .wrote count => (found slot).bind fun found =>
      if min bytes.size 1073741824 < count then none else
      some (.ok (moved machine found count, count))
  | .close slot, .done => (found slot).map fun found => .ok (retireDescription machine found.id, 0)
  | .lock, .done => (found "lock").map fun found =>
      .ok ({ machine with locked := some found.id }, 0)
  | .entropy _, .bytes bytes | .random _, .bytes bytes =>
    if 16 - machine.entropyOffset < bytes.size then none else some (draw machine bytes)
  | .mkdir _ _ _, .done | .syncFile _, .done | .publish _ _ _ _, .done | .unlink _ _, .done
  | .replaceCurrent _ _ _, .done | .syncDirectory _ _, .done => some (.ok (machine, 0))
  | _, _ => none

/-- The one libc call behind `call`; `none` = a path or a slot that nothing open leads to: an
internal defect, no call is made. -/
def request (machine : MachineOf Held) (call : Call) : Option Files.Call :=
  let file := fun slot => (description machine slot).toOption
  match call with
  | .mkdir path _ _ => (place machine path).map fun (directory, name) =>
      .makeDirectory directory.fd name
  | .openDirectory path _ _ =>
    if path = "$parent" then some (.openParent machine.persistence.root.parent) else
    (place machine path).map fun (directory, name) => .openAt directory.fd name .directory
  | .create path _ _ => (place machine path).map fun (directory, name) =>
      .createFile directory.fd name
  | .openRead path _ role => (place machine path).map fun (directory, name) =>
      .openAt directory.fd name (if role = "lock" then .lock else .read)
  | .stat slot _ => (file slot).map fun found => .stat found.fd
  | .read slot => (file slot).map fun found => .read found.fd (width machine found)
  | .write slot bytes => (file slot).map fun found => .write found.fd (run bytes 0 1073741824)
  | .syncFile slot => (file slot).map fun found => .sync found.fd
  | .close slot => (file slot).map fun found => .close found.fd
  | .publish source target _ mode => do
    let (directory, name) ← place machine source
    let (folder, final) ← place machine target
    if directory.id ≠ folder.id then none
    return match mode with
      | .renameNoReplace => .renameNew directory.fd name final
      | .linkUnlink => .link directory.fd name final
  | .unlink path _ => (place machine path).map fun (directory, name) => .unlink directory.fd name
  | .replaceCurrent source _ _ => do
    let (directory, name) ← place machine source
    let root ← holder machine "$root"
    if directory.id ≠ root.id then none
    return .replace directory.fd name "CURRENT"
  | .syncDirectory path _ => (holder machine path).map fun found => .sync found.fd
  | .lock => (file "lock").map fun found => .lock found.fd
  | .entropy _ | .random _ => some (.random (16 - machine.entropyOffset))

/-! The policy's questions. -/

/-- The root may be another file system than its parent: both count as the store's device, a node
below them if it is on the root's. -/
private def facts (machine : MachineOf Held) (found : Description) : Option ModelIO.Facts := do
  let entry ← entry machine found
  let facts ← entry.facts
  let kind := match facts.kind with
    | .regular => NodeKind.regular | .directory => .directory | .other => .symlink
  let root := (holder machine "$root").bind (told machine)
  let own := entry.path = "" ∨ entry.path = "$parent" ∨ root.any (·.device == facts.device)
  return ⟨kind, if own then 1 else 2, facts.size⟩

private def reused (machine : MachineOf Held) (path : String) :
    Except (FailureOf Held) (Description × ModelIO.Facts) := do
  let some reader := machine.descriptions.reverse.find? (fun item =>
    !item.closed && (entry machine item).any (·.path == path) &&
      machine.readBuffers.any (·.1 == item.id)) |
    throw (.diagnostic "model_read_buffer" machine)
  let some facts := facts machine reader | throw (.operation (.object (.corrupt .node)) machine)
  return (reader, facts)

private def requested (machine : MachineOf Held) : Call → Option Nat
  | .read slot => (description machine slot).toOption.map (width machine)
  | .write _ bytes => some (min bytes.size 1073741824)
  | .entropy _ | .random _ => some (16 - machine.entropyOffset)
  | _ => none

private def named (machine : MachineOf Held) (call : Call) : Named where
  place path := (place machine path).map fun (directory, name) => (directory.inode, name)
  root := ((holder machine "$root").map Description.inode).getD 0
  synced path := match holder machine path with
    | some found => (found.id, found.fd, found.inode)
    | none => (0, 0, 0)
  requested := requested machine call

/-- The native world over a hash: a parameter, since `fva trust` takes no claim that reaches foreign
code. -/
@[reducible] def world (hash : Hash) : ModelIO.World Held where
  external := true
  observed machine := machine.persistence.observed
  -- The run stops before every call.
  answer _ _ _ := .error (.object (.corrupt .graph))
  operands machine call := operandsWith (named machine call) machine call
  requested := requested
  errnoOf _ _ failure := match failure with
    | .io _ (.errno errno) _ => errno
    | _ => 5
  facts := facts
  reused := reused
  seen _ _ := false
  selectRoot image _ _ _ := .ok image
  sealRoot := .ok
  windowCount _ := 0
  liveBytes _ := 0
  hash

instance : ModelIO.World Held := world sha256

end Held
end Fvapi.Store
