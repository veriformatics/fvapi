import Fvapi.Store.Fixture
import Fvapi.Store.ModelTables
import Fvapi.Store.Handoff
import Fvapi.Store.RuntimeError
import Fvapi.Store.ModelFaults
import Fvapi.Store.Startup

namespace Fvapi.Store.ModelIO

open Fvapi.Json ModelTables

/-- What the model interpreter reads and writes of its persistence. One interpreter body
(`MachineOf σ`) runs over the frozen lists (`Persistence`) or the keyed tables (store walks SW-N22);
the list instance's methods = the frozen expressions verbatim. -/
class ModelStore (σ : Type) where
  fresh : σ
  inode : σ → Nat → Option Inode
  binding : σ → Nat → String → Option Nat
  step : σ → PersistenceOp → Except Error σ
  windowCount : σ → Nat
  liveBytes : σ → Nat
  source : Nat → σ → String → SourceRead
  root : σ → Nat
  selector : σ → SelectorWindow
  withLock : σ → Nat → σ
  withRoot : σ → Nat → σ

variable {σ : Type}

structure Description where
  id : Nat
  fd : Nat
  inode : Nat
  slot : String
  role : String
  position : Nat := 0
  closed : Bool := false
  deriving Repr

inductive EntropyPurpose where
  | ids | cursors | temporaries | instances
  deriving Repr, DecidableEq

inductive Call where
  | mkdir (path role : String) (exclusive : Bool)
  | openDirectory (path slot role : String)
  | create (path slot role : String)
  | openRead (path slot role : String)
  | stat (slot : String) (kind : NodeKind)
  | read (slot : String)
  | write (slot : String) (bytes : Bytes)
  | syncFile (slot : String)
  | close (slot : String)
  | publish (source target role : String) (mode : NamespaceMode)
  | unlink (path role : String)
  | replaceCurrent (source : String) (generation : RecordRef .generation) (number : Nat)
  | syncDirectory (path role : String)
  | lock
  | entropy (event : Entropy)
  | random (purpose : EntropyPurpose)
  deriving Repr

inductive FilePurpose where
  | immutable (published : List String)
  | current (generation : RecordRef .generation) (number : Nat) (initial : Bool)
  deriving Repr

structure FileJob where
  path : String
  bytes : Bytes
  role : String
  mode : NamespaceMode
  purpose : FilePurpose
  deriving Repr

structure TempAllocation where
  parent : String
  role : String
  remaining : Nat
  path : String
  deriving Repr

inductive Instruction where
  | file (job : FileJob)
  | fileBody (job : FileJob)
  | buildFile (job : FileJob)
  | fileDone
  | cleanupEnd
  | getTemp (parent role : String) (remaining : Nat)
  | tryTemp (parent role : String) (remaining : Nat)
  | tempReady
  | before (call : Call)
  | execute (call : Call) (callId occurrence : Nat) (role : String)
  | after (callId : Nat) (name role : String) (occurrence value : Nat)
  | afterError (callId : Nat) (name role : String) (occurrence errno : Nat)
  | guardType (slot : String) (kind : NodeKind)
  | phase (name : String)
  | initialize (generation : RecordRef .generation) (number : Nat)
  | adopt (generation : RecordRef .generation) (number : Nat)
  | sealRoot
  | completion (ticket : String) (generation : Nat)
  | unkeyedCompletion (index : Nat)
  | equalBytes (path : String) (bytes : Bytes)
  | captureCurrent
  | captureObject (key : ObjectKey)
  /-- E-A24b export start: the bytes just read through slot `file` for `path`. -/
  | captureExport (path : String)
  | startupNext
  | getRandom (purpose : EntropyPurpose)
  | randomDone
  | getInstance
  | instanceReady
  | abort (error : RuntimeError)
  deriving Repr

structure Count where
  call : String
  role : String
  attempts : Nat := 0
  ok : Nat := 0
  errors : Nat := 0
  deriving Repr

structure Cut where
  hook : String
  occurrence : Nat
  role : Option String
  deriving Repr

private instance : Repr StartupSuspended where
  reprPrec suspended precedence := reprPrec suspended.traversal precedence

private instance : Repr (Std.HashMap ObjectKey SourceRead) where
  reprPrec index precedence := reprPrec index.size precedence

structure Acquisition where
  limits : Limits
  current : Bytes := .empty
  /-- Acquired object bytes by key; `suspended` = startup frozen at its next unacquired read. -/
  index : Std.HashMap ObjectKey SourceRead := {}
  suspended : Option StartupSuspended := none
  deriving Repr

private instance : Repr SealedRoot where
  reprPrec root precedence := reprPrec root.reference precedence

structure MachineOf (σ : Type) where
  persistence : σ
  descriptions : List Description := []
  readBuffers : List (Nat × Bytes) := []
  nextInode : Nat := 2
  nextDescription : Nat := 1
  nextCall : Nat := 1
  sequence : Nat := 0
  counts : List Count := []
  /-- Retained epoch (E-A25b): the events in `(afterSequence, sequence]`. `eventBytes` = printed
  size of `.arr events`, kept per append (one print per event, not per log). -/
  events : Array Value := #[]
  eventBytes : Nat := 2
  /-- E-A25b observer epoch: 1 + acknowledged boundaries; `afterSequence` = last acknowledged
  epoch end. Run-wide ledger ⇒ survives close, configure, crash, recover + resume. -/
  epoch : Nat := 1
  afterSequence : Nat := 0
  occurrences : List ((String × String) × Nat) := []
  program : List Instruction := []
  cut : Option Cut := none
  stopped : Option (Nat × PausePoint) := none
  nextStop : Nat := 1
  /-- SW-N25: newest-first `Hist` (O(1) push, latest, count); readers project chronologically. -/
  acknowledged : Hist Acknowledgment := {}
  /-- E-A24b export start: (path, bytes) read through the modeled syscalls for this export. -/
  exported : List (String × Bytes) := []
  /-- This run created LOCK (empty, never written) ⇒ its bytes are observed; an imported store's
  LOCK is only opened for locking, so an export reads it. -/
  lockCreated : Bool := false
  unkeyedIndex : Option Nat := none
  temporaries : List Entropy := []
  ids : List Entropy := []
  cursors : List Entropy := []
  instances : List Entropy := []
  faults : ModelFaults.State := {}
  retries : Nat := 0
  entropyActive : Option Entropy := none
  entropyPurpose : Option EntropyPurpose := none
  entropyOffset : Nat := 0
  collectingEntropy : Bool := false
  lastFact : Option Entropy := none
  instanceId : Option String := none
  lastEntropy : Option String := none
  allocating : Option TempAllocation := none
  currentTemp : Option String := none
  activeJob : Option FileJob := none
  primaryError : Option RuntimeError := none
  secondaryError : Option (String × Nat) := none
  cleanupCompleted : Bool := false
  locked : Option Nat := none
  currentAttempted : Bool := false
  installed : Bool := false
  acquisition : Option Acquisition := none
  openedRoot : Option SealedRoot := none
  eventLimit : Nat
  byteLimit : Nat
  windowLimit : Nat
  deriving Repr

/-- The machine with its persistence mapped (SW-N22: `map Tables.project` = the list machine the
frozen diagnostic consumers read; `map Tables.ofPersistence` = the keyed machine of a list one). -/
def MachineOf.map {σ τ : Type} (f : σ → τ) (m : MachineOf σ) : MachineOf τ :=
  { m with persistence := f m.persistence }

inductive FailureOf (σ : Type) where
  | operation (error : RuntimeError) (machine : MachineOf σ)
  | diagnostic (name : String) (machine : MachineOf σ)
  | usage (machine : MachineOf σ)

def freshParent : Persistence :=
  let parent : Inode := ⟨0, 1, .directory, .empty⟩
  ⟨⟨[parent], []⟩, [⟨0, some parent, []⟩], [⟨0, [], []⟩],
    ⟨false, none, none, false, false⟩, 1, 0, 0⟩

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

/-- The keyed tables (SW-N22): `project` of every result = the list instance's result on `project`
(`FvapiProof/Store/N22Machine.lean`). -/
instance : ModelStore Tables where
  fresh := Tables.ofPersistence freshParent
  inode := Tables.inode
  binding := Tables.binding
  step := Tables.step
  windowCount := Tables.windowCount
  liveBytes := Tables.liveBytes
  source := Tables.source
  root := Tables.root
  selector := Tables.selector
  withLock := Tables.withLock
  withRoot := Tables.withRoot

abbrev Machine := MachineOf Tables
abbrev Failure := FailureOf Tables

def fresh [ModelStore σ] (events bytes windows : Nat) (temporaries : List Entropy) : MachineOf σ :=
  { persistence := ModelStore.fresh, nextInode := 1, eventLimit := events, byteLimit := bytes,
    windowLimit := windows, temporaries }

/-- E-A25b closed-boundary acknowledgment: releases the retained epoch's events alone; every
counter, identity, ack and persistence fact stays. -/
def acknowledgeEpoch (machine : MachineOf σ) : MachineOf σ :=
  { machine with
    events := #[]
    eventBytes := 2
    afterSequence := machine.sequence
    epoch := machine.epoch + 1 }

def source (machine : MachineOf σ) : EntropyPurpose → List Entropy
  | .ids => machine.ids | .cursors => machine.cursors
  | .temporaries => machine.temporaries | .instances => machine.instances

private def consumeSource (machine : MachineOf σ) : EntropyPurpose → MachineOf σ
  | .ids => { machine with ids := machine.ids.drop 1 }
  | .cursors => { machine with cursors := machine.cursors.drop 1 }
  | .temporaries => { machine with temporaries := machine.temporaries.drop 1 }
  | .instances => { machine with instances := machine.instances.drop 1 }

private def randomPurpose : Call → Option EntropyPurpose
  | .entropy _ => some .temporaries
  | .random purpose => some purpose
  | _ => none

def components (path : String) : List String :=
  if path = "" then [] else path.splitOn "/"

private def resolve [ModelStore σ] (p : σ) (root : Nat) (path : String) : Option Inode := do
  let inode ← (components path).foldlM (fun parent name => do
    let node ← ModelStore.inode p parent
    if node.kind ≠ .directory then none else ModelStore.binding p parent name) root
  ModelStore.inode p inode

private def pathParent [ModelStore σ] (p : σ) (path : String) : Option (Nat × String) := do
  if path = "$root" then some (0, "store") else do
    let parts := components path
    let name ← parts.getLast?
    let parent ← resolve p (ModelStore.root p) (String.intercalate "/" parts.dropLast)
    if parent.kind = .directory then some (parent.id, name) else none

private def pathNode [ModelStore σ] (p : σ) (path : String) : Option Inode :=
  if path = "$parent" then ModelStore.inode p 0
  else if path = "$root" then (ModelStore.binding p 0 "store").bind (ModelStore.inode p)
  else resolve p (ModelStore.root p) path

def description (machine : MachineOf σ) (slot : String) :
    Except RuntimeError Description :=
  match machine.descriptions.reverse.find? (fun item => item.slot == slot && !item.closed) with
  | none => .error (.io "read" .alreadyClosed none)
  | some description => .ok description

def callName : Call → String
  | .mkdir _ _ _ => "mkdir" | .openDirectory "$root" _ _ => "open_root"
  | .openDirectory _ _ _ => "open_directory" | .create _ _ _ => "create_file"
  | .openRead _ _ _ => "read_file" | .stat _ _ => "stat" | .read _ => "read"
  | .write _ _ => "write" | .syncFile _ => "sync_file" | .close _ => "close"
  | .publish _ _ _ .renameNoReplace => "publish_rename"
  | .publish _ _ _ .linkUnlink => "publish_link"
  | .unlink _ _ => "unlink_temp" | .replaceCurrent _ _ _ => "replace_current"
  | .syncDirectory _ _ => "sync_directory" | .lock => "lock"
  | .entropy _ | .random _ => "entropy"

private def callRole (machine : MachineOf σ) : Call → String
  | .mkdir _ role _ | .openDirectory _ _ role | .create _ _ role | .openRead _ _ role
  | .publish _ _ role _ | .unlink _ role | .syncDirectory _ role => role
  | .stat slot _ | .read slot | .write slot _ | .syncFile slot | .close slot =>
    ((description machine slot).toOption.map Description.role).getD "store"
  | .replaceCurrent _ _ _ => "current_temp" | .lock => "lock"
  | .entropy _ | .random _ => "store"

private def flags (values : List String) : Value := .arr (values.map Value.str)

/-- How much a call asks for at most (V15 `requested`). -/
private def requested (machine : MachineOf σ) : Call → Option Nat
  | .read _ => some 1073741824
  | .write _ bytes => some (min bytes.size 1073741824)
  | .entropy _ | .random _ => some (16 - machine.entropyOffset)
  | _ => none

/-- What a world knows of a call's operands (V15). -/
structure Named where
  /-- The identity of a path's directory + the path's last component. -/
  place : String → Option (Nat × String)
  root : Nat
  /-- The description that a directory's barrier goes through: its id, its number, its identity. -/
  synced : String → Nat × Nat × Nat
  requested : Option Nat

/-- V15's operands of one call, the same text for every world. -/
def operandsWith (named : Named) (machine : MachineOf σ) (call : Call) : Value :=
  let openOperands := fun (path : String) (create directory lock : Bool) =>
    let (parent, name) := (named.place path).getD (0, "store")
    let fs := if create then ["O_WRONLY", "O_CREAT", "O_EXCL", "O_CLOEXEC", "O_NOFOLLOW"]
      else if directory then ["O_RDONLY", "O_DIRECTORY", "O_CLOEXEC", "O_NOFOLLOW"]
      else [(if lock then "O_RDWR" else "O_RDONLY"), "O_CLOEXEC", "O_NOFOLLOW", "O_NONBLOCK"]
    Value.object ([("parent", .int parent), ("name", .str name), ("flags", flags fs)] ++
      if create then [("mode", .int 384)] else [])
  let fd := fun (slot : String) (requested : Option Nat) =>
    let found := (description machine slot).toOption
    Value.object ([("description", .int ((found.map Description.id).getD 0)),
      ("fd", .int ((found.map Description.fd).getD 0)),
      ("inode", .int ((found.map Description.inode).getD 0))] ++
      optionalValue "requested" (fun value => .int value) requested)
  match call with
  | .mkdir path _ _ =>
    let (parent, name) := (named.place path).getD (0, "store")
    .object [("parent", .int parent), ("name", .str name), ("mode", .int 448)]
  | .openDirectory path _ _ => openOperands path false true false
  | .create path _ _ => openOperands path true false false
  | .openRead path _ role => openOperands path false false (role = "lock")
  | .stat slot _ | .syncFile slot | .close slot => fd slot none
  | .read slot | .write slot _ => fd slot named.requested
  | .publish source target _ mode =>
    let (parent, name) := (named.place source).getD (0, "")
    let (targetParent, targetName) := (named.place target).getD (0, "")
    .object [("source_parent", .int parent), ("source", .str name),
      ("target_parent", .int targetParent), ("target", .str targetName),
      ("flags", flags (if mode = .renameNoReplace then ["RENAME_NOREPLACE"] else []))]
  | .replaceCurrent source _ _ =>
    let (parent, name) := (named.place source).getD (0, "")
    .object [("source_parent", .int parent), ("source", .str name),
      ("target_parent", .int named.root), ("target", .str "CURRENT"), ("flags", flags [])]
  | .unlink path _ =>
    let (parent, name) := (named.place path).getD (0, "")
    .object [("parent", .int parent), ("name", .str name), ("flags", flags [])]
  | .syncDirectory path _ =>
    let (id, fd, inode) := named.synced path
    .object [("description", .int id), ("fd", .int fd), ("inode", .int inode)]
  | .lock =>
    match fd "lock" none with
    | .obj members => .object (members ++ [("flags", flags ["LOCK_EX", "LOCK_NB"])])
    | other => other
  | .entropy _ | .random _ => .object [("requested", .int (16 - machine.entropyOffset)),
      ("flags", flags [])]

private def named [ModelStore σ] (machine : MachineOf σ) (call : Call) : Named where
  place := pathParent machine.persistence
  root := ModelStore.root machine.persistence
  synced path :=
    let node := pathNode machine.persistence path
    let found := machine.descriptions.reverse.find? fun item =>
      !item.closed && node.any (fun inode => item.inode == inode.id)
    ((found.map Description.id).getD 0, (found.map Description.fd).getD 0,
      (node.map Inode.id).getD 0)
  requested := requested machine call

private def operands [ModelStore σ] (machine : MachineOf σ) (call : Call) : Value :=
  operandsWith (named machine call) machine call

private def transition [ModelStore σ] (machine : MachineOf σ) (operation : PersistenceOp) :
    Except RuntimeError (MachineOf σ) :=
  match ModelStore.step machine.persistence operation with
  | .error _ => .error (.object (.corrupt .graph))
  | .ok persistence => .ok { machine with persistence }

private def openDescription (machine : MachineOf σ) (slot role : String) (inode : Inode) :
    MachineOf σ × Nat :=
  let used := (machine.descriptions.filter fun item => !item.closed).map Description.fd
  let fd := ((List.range' 3 (used.length + 1)).find? fun fd => fd ∉ used).getD
    (used.length + 3)
  let found : Description := ⟨machine.nextDescription, fd, inode.id, slot, role, 0, false⟩
  ({ machine with
    descriptions := machine.descriptions ++ [found]
    nextDescription := machine.nextDescription + 1 }, fd)

/-- Events retain the description id; nextDescription preserves nonreuse. Closed process
records/buffers have no remaining owner and must not accumulate across capture epochs. -/
def retireDescription (machine : MachineOf σ) (id : Nat) : MachineOf σ :=
  { machine with
    descriptions := machine.descriptions.filter (fun item => item.id != id)
    readBuffers := machine.readBuffers.filter (fun item => item.1 != id)
    locked := machine.locked.filter (fun owner => owner != id) }

private def fillEntropy (machine : MachineOf σ) (event : Entropy) (short : Option Nat) :
    Except RuntimeError (MachineOf σ × Nat) :=
  if short = some 0 then .ok (machine, 0) else
  match event with
  | .candidate id =>
    if ¬ Hex 32 id then .error (.semantic .entropyUnavailable) else
    let requested := 16 - machine.entropyOffset
    .ok (machine, min requested (short.getD requested))
  | .unavailable => .error (.semantic .entropyUnavailable)

/-- What stays to match of a job's bytes once the next `count` bytes of the file reused for it, from
`start`, are read: nothing of the file is kept (E-A40). A byte that differs or one too many leaves
more than the whole job, for good. -/
def compared (job file : Bytes) (start count : Nat) (left : Bytes) : Bytes :=
  let read := min count (file.size - start)
  if sameRun left 0 file start read then left.extract read left.size else job.push 0

private def perform [ModelStore σ] (machine : MachineOf σ) (call : Call) (short : Option Nat) :
    Except RuntimeError (MachineOf σ × Nat) := do
  let image := machine.persistence
  match call with
  | .mkdir path _ exclusive =>
    let some (parent, name) := pathParent image path | throw (.object (.corrupt .node))
    if (ModelStore.binding image parent name).isSome then
      if exclusive then throw .exists else throw (.io "mkdir" (.errno 17) none)
    let node : Inode := ⟨machine.nextInode, 1, .directory, .empty⟩
    let machine ← transition machine (.create node)
    let machine ← transition machine (.createDirectory node.id)
    let machine ← transition machine (.namespace parent name (some node.id))
    -- E-A75: a store's root = the directory its own init made, also where an earlier one was lost.
    let machine := if path = "$root" then
      { machine with persistence := ModelStore.withRoot machine.persistence node.id } else machine
    return ({ machine with nextInode := node.id + 1 }, 0)
  | .openDirectory path slot role =>
    let some node := pathNode image path | throw (.object (.corrupt .node))
    if node.kind ≠ .directory then throw (.object (.corrupt .node))
    return openDescription machine slot role node
  | .create path slot role =>
    let some (parent, name) := pathParent image path | throw (.object (.corrupt .node))
    if (ModelStore.binding image parent name).isSome then
      throw (.io "create_file" (.errno 17) none)
    let node : Inode := ⟨machine.nextInode, 1, .regular, .empty⟩
    let machine ← transition machine (.create node)
    let machine ← transition machine (.namespace parent name (some node.id))
    let machine := { machine with nextInode := node.id + 1 }
    let machine := if role = "lock" then
      { machine with
        persistence := ModelStore.withLock machine.persistence node.id
        lockCreated := true } else machine
    return openDescription machine slot role node
  | .openRead path slot role =>
    let some node := pathNode image path | throw (.object (.corrupt .node))
    if node.kind = .symlink then throw (.object (.corrupt .node))
    return openDescription machine slot role node
  | .stat slot _ =>
    let found ← description machine slot
    let some _ := ModelStore.inode image found.inode | throw (.io "stat" (.errno 9) none)
    return (machine, 0)
  | .read slot =>
    let found ← description machine slot
    let some node := ModelStore.inode image found.inode | throw (.object (.corrupt .node))
    let requested := min 1073741824 (node.bytes.size - found.position)
    let length := min requested (short.getD requested)
    let descriptions := machine.descriptions.map fun item =>
      if item.id = found.id then { item with position := item.position + length } else item
    let prior := (machine.readBuffers.find? fun item => item.1 == found.id).map Prod.snd
    -- A file reused for a job is compared as it is read; its buffer = what stays to match.
    let buffer := match machine.activeJob with
      | some job =>
        let left := prior.getD job.bytes
        if job.bytes.size < left.size then left
        else compared job.bytes node.bytes found.position length left
      | none => joined (prior.getD .empty)
          (run node.bytes found.position (found.position + length))
    let readBuffers := machine.readBuffers.filter (fun item => item.1 != found.id) ++
      [(found.id, buffer)]
    return ({ machine with descriptions, readBuffers }, length)
  | .write slot bytes =>
    let found ← description machine slot
    let some node := ModelStore.inode image found.inode | throw (.object (.corrupt .node))
    let length := min (min bytes.size 1073741824) (short.getD 1073741824)
    if length = 0 then return (machine, 0)
    -- Written whole, a job's bytes are shared with its file.
    let written := joined node.bytes (run bytes 0 length)
    let machine ← transition machine (.mutate { node with bytes := written })
    let descriptions := machine.descriptions.map fun item =>
      if item.id = found.id then { item with position := item.position + length } else item
    return ({ machine with descriptions }, length)
  | .syncFile slot =>
    let found ← description machine slot
    let machine ← transition machine (.syncFile found.inode)
    return (machine, 0)
  | .close slot =>
    let found ← description machine slot
    return (retireDescription machine found.id, 0)
  | .publish source target _ mode =>
    let some (parent, name) := pathParent image source | throw (.object (.corrupt .node))
    let some (targetParent, targetName) := pathParent image target |
      throw (.object (.corrupt .node))
    let some inode := ModelStore.binding image parent name | throw (.object (.corrupt .node))
    if (ModelStore.binding image targetParent targetName).isSome then
      throw (.io (callName call) (.errno 17) none)
    let machine ← transition machine (.namespace targetParent targetName (some inode))
    let machine ← if mode = .renameNoReplace then transition machine (.namespace parent name none)
      else pure machine
    return (machine, 0)
  | .unlink path _ =>
    let some (parent, name) := pathParent image path | throw (.object (.corrupt .node))
    if (ModelStore.binding image parent name).isNone then
      throw (.io "unlink_temp" (.errno 2) none)
    let machine ← transition machine (.namespace parent name none)
    return (machine, 0)
  | .replaceCurrent source generation number =>
    let some inode := (pathNode image source).map Inode.id | throw (.object (.corrupt .node))
    let machine ← transition machine (.replaceCurrent ⟨inode, generation, number⟩
      ((components source).getLast?.getD ""))
    return (machine, 0)
  | .syncDirectory path _ =>
    let some node := pathNode image path | throw (.object (.corrupt .node))
    let some found := machine.descriptions.reverse.find? (fun item =>
      !item.closed && item.inode == node.id) | throw (.io "sync_directory" .alreadyClosed none)
    let machine ← transition machine (.syncDirectory found.inode)
    let machine ← if found.inode == ModelStore.root machine.persistence &&
        (ModelStore.selector machine.persistence).initialized &&
        (ModelStore.selector machine.persistence).renamed then
      transition machine .sealRoot else pure machine
    return (machine, 0)
  | .lock =>
    let found ← description machine "lock"
    if machine.locked.any (fun owner => owner != found.id) then throw .storeLocked
    return ({ machine with locked := some found.id }, 0)
  | .entropy event => fillEntropy machine event short
  | .random _ => fillEntropy machine (machine.entropyActive.getD .unavailable) short

private def errnoOf [ModelStore σ] (machine : MachineOf σ) (call : Call)
    (failure : RuntimeError) : Nat :=
  match failure with
  | .io _ (.errno errno) _ | .object (.io _ errno _) => errno
  | .exists => 17
  | .storeLocked => 11
  | .semantic .collisionExhausted => 17
  | .object (.corrupt .node) => match call with
    | .openDirectory path _ _ =>
      if (pathNode machine.persistence path).isSome then 20 else 2
    | .openRead path _ _ =>
      if (pathNode machine.persistence path).any (fun node => node.kind == .symlink) then 40
      else 2
    | _ => 2
  | _ => 5

/-- `execute`'s syscall result under the injected fault (none = the real call). -/
private def executeResult [ModelStore σ] (before : MachineOf σ) (call : Call)
    (injected : Option ModelFaults.Result) : Except RuntimeError (MachineOf σ × Nat) :=
  match injected with
  | some (.errno errno) => .error (RuntimeError.io (callName call) (.errno errno) none)
  | some (.short length) => perform before call (some length)
  | some .zero => perform before call (some 0)
  | some (.eintr _) => .error (RuntimeError.io (callName call) (.errno 4) none)
  | none => perform before call none

/-- The node behind an open description, as `fstat` tells it. -/
structure Facts where
  kind : NodeKind
  device : Nat
  size : Nat
  deriving Repr

private def factsOf [ModelStore σ] (machine : MachineOf σ) (found : Description) : Option Facts :=
  (ModelStore.inode machine.persistence found.inode).map fun node =>
    ⟨node.kind, node.device, node.bytes.size⟩

/-- The final name a job was compared against: its open reader + facts. -/
private def reusedFile [ModelStore σ] (machine : MachineOf σ) (path : String) :
    Except (FailureOf σ) (Description × Facts) := do
  let some inode := pathNode machine.persistence path |
    throw (.operation (.object (.corrupt .node)) machine)
  let some reader := machine.descriptions.reverse.find? (fun description =>
    !description.closed && description.inode == inode.id &&
      machine.readBuffers.any (fun buffer => buffer.1 == description.id)) |
    throw (.diagnostic "model_read_buffer" machine)
  return (reader, ⟨inode.kind, inode.device, inode.bytes.size⟩)

private def stepped [ModelStore σ] (image : σ) (operation : PersistenceOp) :
    Except RuntimeError σ :=
  (ModelStore.step image operation).mapError fun _ => .object (.corrupt .graph)

/-- CURRENT's selection once its root barrier holds: `initialize` (`initial`) | `adopt`. -/
private def selectRoot [ModelStore σ] (image : σ) (initial : Bool)
    (generation : RecordRef .generation) (number : Nat) : Except RuntimeError σ := do
  let some inode := ModelStore.binding image (ModelStore.root image) "CURRENT" |
    throw (.object (.corrupt .node))
  let selected : Selector := ⟨inode, generation, number⟩
  stepped image (if initial then .initialize selected else .adopt selected)

/-- What the policy asks the world it runs in (contract `docs/contracts/U4B-native.md` R1). A model
world answers from its tables, each method the interpreter's frozen expression; the native one from
what the kernel told this process. -/
class World (σ : Type) where
  /-- A kernel answers the calls: `runSteps` stops before one, `settle` takes its answer. -/
  external : Bool
  /-- V14/V15's events, counts + occurrences are kept, the fault script applies. -/
  observed : MachineOf σ → Bool
  answer : MachineOf σ → Call → Option ModelFaults.Result → Except RuntimeError (MachineOf σ × Nat)
  operands : MachineOf σ → Call → Value
  requested : MachineOf σ → Call → Option Nat
  errnoOf : MachineOf σ → Call → RuntimeError → Nat
  facts : MachineOf σ → Description → Option Facts
  reused : MachineOf σ → String → Except (FailureOf σ) (Description × Facts)
  /-- E-A64: a hint that an immutable name exists; it decides a schedule, never a verdict. -/
  seen : MachineOf σ → String → Bool
  selectRoot : σ → Bool → RecordRef .generation → Nat → Except RuntimeError σ
  sealRoot : σ → Except RuntimeError σ
  windowCount : σ → Nat
  liveBytes : σ → Nat
  /-- What startup checks objects with. A parameter: `fva trust` takes no statement that reaches
  foreign code, production SHA-256 included. -/
  hash : Hash

instance (priority := low) modelWorld [ModelStore σ] : World σ where
  external := false
  observed _ := true
  answer := executeResult
  operands := operands
  requested := requested
  errnoOf := errnoOf
  facts := factsOf
  reused := reusedFile
  seen machine path :=
    Decidable.decide (ModelStore.source (ModelStore.root machine.persistence)
      machine.persistence path ≠ SourceRead.missing)
  selectRoot := selectRoot
  sealRoot image := stepped image .sealRoot
  windowCount := ModelStore.windowCount
  liveBytes := ModelStore.liveBytes
  hash := sha256

private def occurrence (machine : MachineOf σ) (hook role : String) : Nat :=
  (((machine.occurrences.find? fun item => item.1 == (hook, role)).map Prod.snd).getD 0) + 1

/-- V09 diagnostics a run reaches through its own observation/stop limits (`emit`): E-A50's
forecast classifies them noNormalHeader. Every other model diagnostic = an internal defect or
fuel exhaustion, never proof of no normal header. -/
def runDiagnostics : List String := ["observation_limit", "stop_id_overflow"]

/-- One V15 event + its hook; `event` is built only for an observed run. -/
private def emit [World σ] (machine : MachineOf σ) (hook role : String) (event : Unit → Value) :
    Except (FailureOf σ) (MachineOf σ) := do
  if !World.observed machine then return machine
  if machine.eventLimit ≤ machine.events.size ∨ maxNumber ≤ machine.sequence then
    throw (.diagnostic "observation_limit" machine)
  let event := match event () with
    | .obj members => Value.object (("seq", .int (machine.sequence + 1)) :: members)
    | other => other
  let eventBytes := machine.eventBytes + (Fvapi.Json.print event).size +
    (if machine.events.isEmpty then 0 else 1)
  let windows := World.windowCount machine.persistence
  if machine.byteLimit < eventBytes ∨ machine.windowLimit < windows then
    throw (.diagnostic "observation_limit" machine)
  let count := occurrence machine hook role
  let all := occurrence machine hook "*"
  let occurrences := machine.occurrences.filter (fun item => item.1 != (hook, role) &&
      item.1 != (hook, "*")) ++ [((hook, role), count), ((hook, "*"), all)]
  let machine := { machine with
    sequence := machine.sequence + 1
    events := machine.events.push event
    eventBytes
    occurrences }
  match machine.cut with
  | none => return machine
  | some cut =>
    if cut.hook = hook ∧ cut.role.all (fun wanted => wanted == role) ∧
        cut.occurrence = (if cut.role.isSome then count else all) then
      if maxNumber < machine.nextStop then throw (.diagnostic "stop_id_overflow" machine)
      return { machine with
        cut := none
        stopped := some (machine.nextStop, ⟨hook, role,
          if cut.role.isSome then count else all⟩)
        nextStop := machine.nextStop + 1 }
    return machine

private def updateCount [World σ] (machine : MachineOf σ) (name role : String)
    (success : Option Bool) : MachineOf σ :=
  if !World.observed machine then machine else
  let old := (machine.counts.find? fun count => count.call == name && count.role == role).getD
    ⟨name, role, 0, 0, 0⟩
  let count := match success with
    | none => { old with attempts := old.attempts + 1 }
    | some true => { old with ok := old.ok + 1 }
    | some false => { old with errors := old.errors + 1 }
  { machine with counts := machine.counts.filter (fun count =>
    !(count.call == name && count.role == role)) ++ [count] }

private def calls (values : List Call) : List Instruction := values.map Instruction.before

def parentPath (path : String) : String :=
  String.intercalate "/" (components path).dropLast

private def joined (parent name : String) : String :=
  if parent = "" then name else parent ++ "/" ++ name

private def parentRole (job : FileJob) : String :=
  if job.path.startsWith "records/" then "record_shard" else "blob_shard"

private def finishFile (job : FileJob) : List Instruction :=
  let parent := parentPath job.path
  (if parent = "" then [] else calls [
    .syncDirectory parent (parentRole job), .close "shard"]) ++ [.fileDone]

private def chunks : Nat → Bytes → List Instruction
  | 0, _ => []
  | fuel + 1, bytes =>
    if bytes.size = 0 then [] else
    -- One write takes the job's own buffer.
    if bytes.size ≤ 1073741824 then [.before (.write "file" bytes)] else
      .before (.write "file" (bytes.extract 0 1073741824)) ::
        chunks fuel (bytes.extract 1073741824 bytes.size)

private def publishFile (job : FileJob) (source : String) : List Instruction :=
  match job.purpose with
  | .immutable published => calls [.syncFile "file", .close "file",
      .publish source job.path job.role job.mode] ++
      (if job.mode = .linkUnlink then calls [.unlink source job.role] else []) ++
      published.map Instruction.phase ++ finishFile job
  | .current generation number initial =>
    [.phase "current.written"] ++ calls [.syncFile "file"] ++ [.phase "current.synced"] ++
      calls [.close "file"] ++ [.phase "current.closed"] ++
      (if initial then calls [.publish source "CURRENT" "current_temp" job.mode] ++
        (if job.mode = .linkUnlink then calls [.unlink source "current_temp"] else []) ++
        [.phase "init.current_published"] ++ calls [.syncDirectory "$root" "root",
          .syncDirectory "$parent" "root_parent"] ++
        [.initialize generation number, .phase "init.root_durable", .phase "snapshot.installed"]
      else calls [.replaceCurrent source generation number] ++ [.phase "current.replaced"] ++
        calls [.syncDirectory "$root" "root"] ++ [.sealRoot, .phase "root.synced",
          .phase "snapshot.installed"]) ++ [.fileDone]

private def retryable : Call → Bool
  | .mkdir _ _ _ | .publish _ _ _ _ | .unlink _ _ | .replaceCurrent _ _ _ | .close _ => false
  | _ => true

private def closeFailed (machine : MachineOf σ) (call : Call) : MachineOf σ :=
  match call with
  | .close slot => match (description machine slot).toOption with
    | none => machine
    | some found => retireDescription machine found.id
  | _ => machine

private def callFailure [World σ] (machine : MachineOf σ) (call : Call) (callId count : Nat)
    (role : String) (failure : RuntimeError) : MachineOf σ := Id.run do
  let name := callName call
  let errno := World.errnoOf machine call failure
  let mut machine := closeFailed (updateCount machine name role (some false)) call
  let mut following := machine.program
  if machine.primaryError.isSome then
    return { machine with
      nextCall := callId + 1
      secondaryError := machine.secondaryError.or (some (name, errno))
      faults := { machine.faults with armed := none }
      program := .afterError callId name role count errno :: following }
  let mut terminal := some (if name ∈ ["open_root", "open_directory", "read_file"] ∧
      errno ∈ [2, 20, 40, 18, 21] then RuntimeError.object (.corrupt
        (if role = "current" then .current else .node)) else failure)
  if errno = 4 ∧ retryable call then
    if machine.retries < 64 then
      machine := { machine with retries := machine.retries + 1 }
      following := .before call :: following
      terminal := none
    else terminal := some (if name = "entropy" then .semantic .entropyUnavailable
      else .io name .retryExhausted none)
  else
    match call with
    -- E-A68: a reached errno means the same whether the world or the fault script gave it.
    | .mkdir _ _ exclusive =>
      if errno = 17 then terminal := if exclusive then some .exists else none
    | .lock => if errno = 11 then terminal := some .storeLocked
    | .create path _ _ =>
      if errno = 17 then
        if let some allocation := machine.allocating then
          if allocation.path = path then
            let rest := match following with | .tempReady :: rest => rest | _ => following
            following := .getTemp allocation.parent allocation.role allocation.remaining :: rest
            machine := { machine with retries := 0 }
            terminal := none
    | .publish source target _ mode =>
      if errno ∈ [38, 22, 95] then terminal := some (.unsupportedFilesystem mode)
      else if errno = 17 then
        if let some job := machine.activeJob then
          match job.purpose with
          | .immutable _ =>
            following := calls [.openRead target "existing" "reused_orphan",
              .stat "existing" .regular, .read "existing"] ++ [.equalBytes target job.bytes] ++
              calls [.syncFile "existing", .close "existing"] ++
              (if mode = .renameNoReplace then calls [.unlink source job.role] else []) ++ following
            terminal := none
          | .current _ _ _ => pure ()
    | .entropy _ | .random _ => terminal := some (.semantic .entropyUnavailable)
    | _ => pure ()
  if let some error := terminal then
    if name = "entropy" ∧ machine.collectingEntropy then
      machine := { machine with
        lastFact := some .unavailable
        entropyActive := none
        entropyPurpose := none
        entropyOffset := 0 }
    else following := [.abort error]
    machine := { machine with faults := { machine.faults with armed := none } }
  return { machine with
    nextCall := callId + 1
    program := .afterError callId name role count errno :: following }

/-- `execute`'s entropy step: an acquisition call either continues the active fact or consumes
the next source event as the active one; `replaceCurrent` marks the attempt. -/
private def executeStart (before : MachineOf σ) (call : Call) :
    Except (FailureOf σ) (MachineOf σ) :=
  match randomPurpose call with
  | some purpose => do
    let observed := before.entropyActive.getD ((source before purpose).head?.getD .unavailable)
    if let .entropy expected := call then
      if observed ≠ expected then throw (.diagnostic "model_entropy_source" before)
    if before.entropyActive.isSome then
      if before.entropyPurpose ≠ some purpose then
        throw (.diagnostic "model_entropy_continuation" before)
      pure before
    else pure { (consumeSource before purpose) with
      entropyActive := some observed
      entropyPurpose := some purpose
      entropyOffset := 0 }
  | none => match call with
    | .replaceCurrent _ _ _ => pure { before with currentAttempted := true }
    | _ => pure before

/-- A reached call before its answer: the attempt counted, its entropy event taken, its fault
chosen. -/
def issue [World σ] (machine : MachineOf σ) (call : Call) (role : String) :
    Except (FailureOf σ) (MachineOf σ × Option ModelFaults.Result) := do
  let before ← executeStart (updateCount machine (callName call) role none) call
  if !World.observed before then return (before, none)
  let allCount := (before.counts.filter fun item => item.call == callName call).map Count.attempts
  let roleCount := ((before.counts.find? fun item =>
    item.call == callName call && item.role == role).map Count.attempts).getD 0
  let (faults, injected) ← match ModelFaults.select before.faults (callName call) role
      allCount.sum roleCount (World.requested before call) with
    | .error _ => throw (.usage before)
    | .ok selected => pure selected
  let before := { before with faults }
  if (randomPurpose call).isSome then
    if let some (.short length) := injected then
      if 0 < length ∧ ¬ before.entropyActive.any (fun event => match event with
          | .candidate id => Decidable.decide (Hex 32 id) | .unavailable => false) then
        throw (.usage before)
  return (before, injected)

/-- What a successful call leaves to do: short progress, the type guard, the fact an acquisition
completed, the `after` hook. -/
private def callProgress (machine : MachineOf σ) (call : Call) (callId count : Nat) (role : String)
    (value : Nat) : MachineOf σ := Id.run do
  let mut after := { machine with retries := 0, nextCall := callId + 1 }
  let mut following := after.program
  match call with
  | .stat slot kind => following := .guardType slot kind :: following
  | .read slot => if 0 < value then following := .before (.read slot) :: following
  | .write slot bytes =>
    if value = 0 ∧ ¬ bytes.isEmpty then
      following := [.abort (.io "write" .noProgress none)]
    else if value < bytes.size then
      following := .before (.write slot (bytes.extract value bytes.size)) :: following
  | _ => pure ()
  if (randomPurpose call).isSome then
    if value = 0 then
      after := { after with
        lastFact := some .unavailable
        entropyActive := none
        entropyPurpose := none
        entropyOffset := 0 }
      if ¬ after.collectingEntropy then following := [.abort (.semantic .entropyUnavailable)]
    else if after.entropyOffset + value < 16 then
      after := { after with entropyOffset := after.entropyOffset + value }
      following := .before call :: following
    else
      let fact := after.entropyActive.getD .unavailable
      let id := match fact with | .candidate id => some id | .unavailable => none
      after := { after with
        entropyActive := none
        entropyPurpose := none
        entropyOffset := 0
        lastFact := some fact
        lastEntropy := id }
  return { after with program := .after callId (callName call) role count value :: following }

/-- The program after `call`'s answer: a failure's retry, reuse or abort, else its progress. -/
def settle [World σ] (before : MachineOf σ) (call : Call) (callId count : Nat) (role : String)
    (result : Except RuntimeError (MachineOf σ × Nat)) : MachineOf σ :=
  match result with
  | .error failure => callFailure before call callId count role failure
  | .ok (after, value) =>
    callProgress (updateCount after (callName call) role (some true)) call callId count role value

/-- E-A65: a read that ended = a whole file: its count is the size the description's `fstat` gave.
An end reported before it, or bytes past it, are no content. -/
private def wholeRead [World σ] (machine : MachineOf σ) (found : Description) : Bool :=
  (World.facts machine found).any fun facts => facts.size == found.position

private def action [World σ] (machine : MachineOf σ) (instruction : Instruction) :
    Except (FailureOf σ) (MachineOf σ) := do
  match instruction with
  | .file job =>
    let parent := parentPath job.path
    let prepare := if parent = "" then [] else calls [
      .mkdir parent (parentRole job) false,
      .openDirectory parent "shard" (parentRole job), .stat "shard" .directory]
    return { machine with program := prepare ++ [.fileBody job] ++ machine.program }
  | .fileBody job =>
    let machine := { machine with activeJob := some job, currentTemp := none }
    let reuse := match job.purpose with
      | .immutable _ => World.seen machine job.path
      | .current _ _ _ => false
    if reuse then
      let published := match job.purpose with | .immutable names => names | _ => []
      let program := calls [.openRead job.path "file" "reused_orphan", .stat "file" .regular,
        .read "file"] ++ [Instruction.equalBytes job.path job.bytes] ++
        calls [.syncFile "file", .close "file"] ++ published.map Instruction.phase ++ finishFile job
      return { machine with program := program ++ machine.program }
    let program := Instruction.getTemp (parentPath job.path) job.role 8 ::
      .buildFile job :: machine.program
    return { machine with program }
  | .getTemp parent role remaining =>
    if remaining = 0 then throw (.operation (.semantic .collisionExhausted) machine)
    return { machine with
      lastEntropy := none
      program := .before (.random .temporaries) ::
        .tryTemp parent role remaining :: machine.program }
  | .tryTemp parent role remaining =>
    let some id := machine.lastEntropy | throw (.diagnostic "model_entropy_result" machine)
    let path := joined parent (".fvapi-tmp-" ++ id)
    return { machine with
      allocating := some ⟨parent, role, remaining - 1, path⟩
      program := .before (.create path "file" role) :: .tempReady :: machine.program }
  | .tempReady =>
    let some allocation := machine.allocating | throw (.diagnostic "model_temp_state" machine)
    return { machine with currentTemp := some allocation.path, allocating := none }
  | .buildFile job =>
    let some path := machine.currentTemp | throw (.diagnostic "model_temp_result" machine)
    let program := calls [.stat "file" .regular] ++
      chunks (job.bytes.size / 1073741824 + 1) job.bytes ++ publishFile job path
    return { machine with program := program ++ machine.program }
  | .fileDone => return { machine with currentTemp := none, activeJob := none }
  | .cleanupEnd =>
    let some primary := machine.primaryError |
      throw (.diagnostic "model_cleanup_error" machine)
    let failure := match primary with
      | .io operation cause secondary =>
        RuntimeError.io operation cause (secondary.or machine.secondaryError)
      | .object (.io operation errno secondary) =>
        .object (.io operation errno (secondary.or machine.secondaryError))
      | _ => primary
    throw (.operation failure { machine with cleanupCompleted := true })
  | .abort error => throw (.operation error machine)
  | .guardType slot kind =>
    let found ← match description machine slot with
      | .error error => throw (.operation error machine)
      | .ok found => pure found
    let some node := World.facts machine found |
      throw (.operation (.object (.corrupt .node)) machine)
    if node.kind ≠ kind ∨ node.device ≠ 1 then
      let stage := if found.role = "current" then CorruptStage.current else .node
      throw (.operation (.object (.corrupt stage)) machine)
    return machine
  | .equalBytes path _ =>
    let (reader, node) ← World.reused machine path
    let actual := ((machine.readBuffers.find? fun buffer => buffer.1 == reader.id).map Prod.snd)
    -- S06: an end reported before the file's size is no end; the bytes behind it stay unread.
    if node.kind = .regular ∧ actual = some .empty ∧ reader.position = node.size then
      return machine
    throw (.operation (.object (.corrupt .graph)) machine)
  | .getRandom purpose =>
    return { machine with
      collectingEntropy := true
      lastFact := none
      lastEntropy := none
      program := .before (.random purpose) :: .randomDone :: machine.program }
  | .randomDone =>
    if machine.lastFact.isNone then throw (.diagnostic "model_random_result" machine)
    return { machine with collectingEntropy := false }
  | .getInstance =>
    return { machine with program := .getRandom .instances :: .instanceReady :: machine.program }
  | .instanceReady =>
    match machine.lastFact with
    | some (.candidate id) => return { machine with instanceId := some id }
    | _ => throw (.operation (.semantic .entropyUnavailable) machine)
  | .captureExport path =>
    let found ← match description machine "file" with
      | .error error => throw (.operation error machine)
      | .ok found => pure found
    let some bytes := (machine.readBuffers.find? fun item => item.1 == found.id).map Prod.snd |
      throw (.diagnostic "model_export_buffer" machine)
    if !wholeRead machine found then throw (.operation (.object (.corrupt .length)) machine)
    return { machine with exported := machine.exported ++ [(path, bytes)] }
  | .captureCurrent | .captureObject _ =>
    let slot := match instruction with | .captureCurrent => "current" | _ => "selected"
    let found ← match description machine slot with
      | .error error => throw (.operation error machine)
      | .ok found => pure found
    let some bytes := (machine.readBuffers.find? fun item => item.1 == found.id).map Prod.snd |
      throw (.diagnostic "model_startup_buffer" machine)
    let some acquisition := machine.acquisition |
      throw (.diagnostic "model_startup_acquisition" machine)
    -- Each `.need` names an unacquired key (StartupStep.Sound): a second capture of one key
    -- would mix two observations of one object under one startup ⇒ internal defect.
    if let .captureObject key := instruction then
      if acquisition.index.contains key then
        throw (.diagnostic "model_startup_recapture" machine)
    if !wholeRead machine found then
      let stage := if slot = "current" then CorruptStage.current else .length
      throw (.operation (.object (.corrupt stage)) machine)
    let acquisition := match instruction with
      | .captureCurrent => { acquisition with current := bytes }
      | .captureObject key => { acquisition with
          index := acquisition.index.insert key (.bytes bytes) }
      | _ => acquisition
    return { machine with acquisition := some acquisition }
  | .startupNext =>
    let some acquisition := machine.acquisition |
      throw (.diagnostic "model_startup_acquisition" machine)
    let acquired : ObjectKey → Option SourceRead := fun key => acquisition.index[key]?
    -- startupBegin/startupResume = `startup` one demand at a time (startupBegin_sound): each
    -- `.need` = the frozen traversal's next read, never another DFS; reconstruct runs once.
    let step := match acquisition.suspended with
      | some suspended => startupResume (World.hash σ) acquisition.limits acquired suspended
      | none => startupBegin (World.hash σ) acquisition.limits acquisition.current acquired
    match step with
    | .need key suspended =>
      let path := objectPath key
      let parent := parentPath path
      let role := if key.space = .record then "record_shard" else "blob_shard"
      let directory := if key.space = .record then "records" else "blobs"
      let ancestors := if (description machine directory).isOk then [] else
        calls [.openDirectory directory directory directory, .stat directory .directory]
      let program := ancestors ++ calls [.openDirectory parent "read_shard" role,
          .stat "read_shard" .directory, .openRead path "selected" "object_final",
          .stat "selected" .regular, .read "selected"] ++ [.captureObject key] ++
        calls [.close "selected", .close "read_shard"] ++ [.startupNext] ++ machine.program
      return { machine with
        program
        acquisition := some { acquisition with suspended := some suspended } }
    | .done (result, _) =>
      match result with
      | .error error => throw (.operation (.object error) machine)
      | .ok root =>
        let remainingDirectories := ["records", "blobs", "tmp"].filter fun name =>
          ¬ (description machine name).isOk
        let directories := remainingDirectories.flatMap fun name =>
          calls [.openDirectory name name name, .stat name .directory]
        let program := directories ++ [.phase "open.validated",
          .before (.syncDirectory "$root" "root"),
          .adopt ⟨root.reference.digest, root.reference.bytes⟩ root.state.generation,
          .phase "open.adopted"] ++ machine.program
        return { machine with
          openedRoot := some root
          acquisition := none
          program }
  | .before call =>
    let name := callName call
    let role := callRole machine call
    let count := occurrence machine ("before." ++ name) role
    let program := .execute call machine.nextCall count role :: machine.program
    let event := fun _ => Value.object [("kind", .str "call_before"),
      ("call_id", .int machine.nextCall), ("call", .str name), ("role", .str role),
      ("occurrence", .int count), ("operands", World.operands machine call)]
    emit { machine with program, nextCall := machine.nextCall + 1 } ("before." ++ name) role event
  | .execute call callId count role =>
    let (before, injected) ← issue machine call role
    return settle before call callId count role (World.answer before call injected)
  | .after callId name role _ value =>
    let count := occurrence machine ("after." ++ name) role
    emit machine ("after." ++ name) role fun _ => .object [("kind", .str "call_after"),
      ("call_id", .int callId), ("call", .str name), ("role", .str role),
      ("occurrence", .int count), ("result", .object [("ok", .bool true), ("value", .int value)])]
  | .afterError callId name role _ errno =>
    let count := occurrence machine ("after." ++ name) role
    emit machine ("after." ++ name) role fun _ => .object [("kind", .str "call_after"),
      ("call_id", .int callId), ("call", .str name), ("role", .str role),
      ("occurrence", .int count), ("result", .object [("ok", .bool false), ("errno", .int errno)])]
  | .phase hook =>
    let machine := if hook = "snapshot.installed" then { machine with installed := true }
      else machine
    emit machine hook "store" fun _ => .object [("kind", .str "phase"), ("hook", .str hook),
      ("role", .str "store"), ("occurrence", .int (occurrence machine hook "store"))]
  | .initialize generation number =>
    match World.selectRoot machine.persistence true generation number with
    | .error error => throw (.operation error machine)
    | .ok persistence => return { machine with persistence }
  | .adopt generation number =>
    match World.selectRoot machine.persistence false generation number with
    | .error error => throw (.operation error machine)
    | .ok persistence => return { machine with persistence, installed := true }
  | .sealRoot =>
    match World.sealRoot machine.persistence with
    | .error error => throw (.operation error machine)
    | .ok persistence => return { machine with persistence }
  | .completion ticket generation =>
    if !World.observed machine then return machine
    let machine := { machine with
      acknowledged := machine.acknowledged.pushMany [(⟨ticket, generation⟩ : Acknowledgment)]
      unkeyedIndex := none }
    emit machine "completion" "store" fun _ => .object [("kind", .str "completion"),
      ("ticket", .str ticket), ("generation", .int generation), ("status", .str "ok")]
  | .unkeyedCompletion index =>
    let hook := "completion.released"
    emit { machine with unkeyedIndex := some index } hook "store" fun _ => .object [
      ("kind", .str "phase"), ("hook", .str hook), ("role", .str "store"),
      ("occurrence", .int (occurrence machine hook "store"))]

/-- The program's next step is a call that a kernel answers. -/
def waits [World σ] (machine : MachineOf σ) : Bool :=
  World.external σ && match machine.program with
    | .execute _ _ _ _ :: _ => true
    | _ => false

theorem waits_model [ModelStore σ] (machine : MachineOf σ) : waits machine = false := rfl

/-- File factories, eight-candidate allocation, byte progress and 64-EINTR retry blocks
have a finite input-derived expansion. Exhaustion is diagnostic, never a store success. -/
def runSteps [World σ] : Nat → MachineOf σ → Except (FailureOf σ) (MachineOf σ)
  | 0, machine => if machine.program.isEmpty ∨ machine.stopped.isSome ∨ waits machine then
      .ok machine
      else .error (.diagnostic "model_instruction_budget" machine)
  | fuel + 1, machine =>
    if machine.stopped.isSome || waits machine then .ok machine else
    match machine.program with
    | [] => .ok machine
    | instruction :: rest => do
      let machine ← action { machine with program := rest } instruction
      runSteps fuel machine

/-- The instructions before the next call that a kernel answers. Each one is used up or puts a call
within the next three ⇒ the program is its own budget, and no step per call reads it whole
(`FvapiProof.Store.NativeRun.run_unspent`). -/
def toCall [World σ] : List Instruction → MachineOf σ → Except (FailureOf σ) (MachineOf σ)
  | [], machine => runSteps 4 machine
  | _ :: left, machine =>
    if machine.stopped.isSome || waits machine then .ok machine else
    match machine.program with
    | [] => .ok machine
    | instruction :: rest => do
      let machine ← action { machine with program := rest } instruction
      toCall left machine

def cleanup (machine : MachineOf σ) (primary : RuntimeError) (all : Bool) : MachineOf σ :=
  let live := machine.descriptions.filter fun item => !item.closed &&
    (all || item.slot ∈ ["file", "existing", "shard"])
  let ordinary := live.filter fun item => item.role ∉ ["lock", "root", "root_parent"]
  let roots := live.filter fun item => item.role ∈ ["root", "root_parent"]
  let locks := live.filter fun item => item.role == "lock"
  { machine with
    program := ((ordinary ++ roots ++ locks).map fun item => .before (.close item.slot)) ++
      [.cleanupEnd]
    -- A failure met at a stop ends the operation: nothing is left to continue from it.
    stopped := none
    primaryError := some primary
    secondaryError := none
    cleanupCompleted := false
    retries := 0
    allocating := none
    currentTemp := none
    activeJob := none
    entropyActive := none
    entropyPurpose := none
    entropyOffset := 0
    collectingEntropy := false
    lastFact := none
    instanceId := none
    lastEntropy := none
    faults := { machine.faults with armed := none } }

private def instructionBytes : Instruction → Nat
  | .file job | .fileBody job | .buildFile job => job.bytes.size
  | .before (.write _ bytes) | .execute (.write _ bytes) _ _ _ => bytes.size
  | .equalBytes _ bytes => bytes.size
  | _ => 0

def run [World σ] (machine : MachineOf σ) : Except (FailureOf σ) (MachineOf σ) :=
  if World.external σ then toCall machine.program machine else
  let length := machine.program.length + 1
  let source := World.liveBytes machine.persistence
  let supplied := (machine.program.map instructionBytes).sum
  let budget := 65536 * (length + machine.temporaries.length + 1) +
    1024 * length * (source + supplied + 1)
  runSteps budget machine

end Fvapi.Store.ModelIO
