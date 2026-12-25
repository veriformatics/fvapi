import FvapiSpec.Store.Graph

/-! Crash-v1: independent inode bytes + directory bindings, successful-barrier scopes,
old-or-new CURRENT assumption, acknowledgments + positive recovery requirement. -/
namespace FvapiSpec.Store

inductive NodeKind where
  | regular | directory | symlink
  deriving Repr, DecidableEq

structure Inode where
  id : Nat
  device : Nat
  kind : NodeKind
  bytes : Bytes
  deriving Repr, DecidableEq

structure Binding where
  parent : Nat
  name : String
  inode : Nat
  deriving Repr, DecidableEq

structure Image where
  inodes : List Inode
  bindings : List Binding
  deriving Repr, DecidableEq

def Image.inode (i : Image) (id : Nat) : Option Inode := i.inodes.find? (fun n => n.id == id)
def Image.binding (i : Image) (parent : Nat) (name : String) : Option Nat :=
  (i.bindings.find? fun b => b.parent == parent && b.name == name).map Binding.inode

def Image.Valid (i : Image) : Prop :=
  (i.inodes.map Inode.id).Nodup ∧ (i.bindings.map fun b => (b.parent, b.name)).Nodup ∧
  ∀ b ∈ i.bindings, ∃ parent child, i.inode b.parent = some parent ∧
    parent.kind = .directory ∧ i.inode b.inode = some child ∧ parent.device = child.device

def replaceInode (i : Image) (node : Inode) : Image :=
  { i with inodes := i.inodes.filter (fun old => old.id != node.id) ++ [node] }

def replaceBinding (i : Image) (parent : Nat) (name : String) (inode : Option Nat) : Image :=
  { i with bindings := i.bindings.filter (fun old => !(old.parent == parent && old.name == name)) ++
      inode.toList.map (fun id => ⟨parent, name, id⟩) }

structure FileWindow where
  inode : Nat
  stable : Option Inode
  pending : List Inode
  deriving Repr, DecidableEq

structure DirectoryWindow where
  directory : Nat
  stable : List Binding
  pending : List (List Binding)
  deriving Repr, DecidableEq

structure Selector where
  inode : Nat
  generation : RecordRef .generation
  number : Nat
  deriving Repr, DecidableEq

/-- The selector window is a qualified atomic-replacement assumption, not live rename safety. -/
structure SelectorWindow where
  initialized : Bool
  durable : Option Selector
  replacement : Option Selector
  renamed : Bool
  rootBarrier : Bool
  deriving Repr, DecidableEq

structure Persistence where
  live : Image
  files : List FileWindow
  directories : List DirectoryWindow
  selector : SelectorWindow
  root : Nat
  parent : Nat
  lock : Nat
  deriving Repr, DecidableEq

def FileWindow.Values (w : FileWindow) : List Inode := w.stable.toList ++ w.pending

/-- Unsynced whole/partial/zero-filled bytes, including enlarged final-size torn files. -/
def Torn (images : List Inode) (node : Inode) : Prop :=
  ∃ shape ∈ images, node.id = shape.id ∧ node.device = shape.device ∧ node.kind = shape.kind ∧
    node.bytes.length ≤ shape.bytes.length ∧
    ∀ (index : Nat) (byte : UInt8), node.bytes[index]? = some byte →
      byte = 0 ∨ ∃ source ∈ images, source.bytes[index]? = some byte

def FileCrashChoice (window : FileWindow) (node : Option Inode) : Prop :=
  if window.pending = [] then node = window.stable
  else (window.stable = none ∧ node = none) ∨
    ∃ selected, node = some selected ∧ Torn window.Values selected

/-- Directory persistence is per binding, not a recursive payload barrier. -/
def DirectoryCrashChoice (window : DirectoryWindow) (image : Image) : Prop :=
  let versions := window.stable :: window.pending
  ∀ name : String,
    ∃ version ∈ versions,
      image.binding window.directory name =
        (version.find? (fun b => b.name == name)).map Binding.inode

def SelectorCrashChoice (window : SelectorWindow) (root : Nat) (image : Image) : Prop :=
  if window.initialized = false then True
  else if window.rootBarrier = true then
    ∃ selected, (window.replacement.or window.durable) = some selected ∧
      image.binding root "CURRENT" = some selected.inode
  else if window.renamed = true then
    (∃ old, window.durable = some old ∧ image.binding root "CURRENT" = some old.inode) ∨
    (∃ new, window.replacement = some new ∧ image.binding root "CURRENT" = some new.inode)
  else ∃ selected, window.durable = some selected ∧
    image.binding root "CURRENT" = some selected.inode

/-- Every possible crash image is quantified; recovery refusal is not a persistence choice. -/
def CrashImage (p : Persistence) (image : Image) : Prop :=
  (∀ window ∈ p.files, FileCrashChoice window (image.inode window.inode)) ∧
  (∀ node ∈ image.inodes, ∃ window ∈ p.files, window.inode = node.id) ∧
  (∀ window ∈ p.directories, DirectoryCrashChoice window image) ∧
  (∀ binding ∈ image.bindings, ∃ window ∈ p.directories,
    window.directory = binding.parent) ∧
  SelectorCrashChoice p.selector p.root image

/-- A directory barrier preserves named directory inode identity/type, not child file data. -/
def stabilizedDirectories (p : Persistence) (directory : Nat) : List FileWindow :=
  p.files.map fun window =>
    match p.live.inode window.inode with
    | some node =>
        if node.kind == .directory && (node.id == directory ||
          p.live.bindings.any (fun binding => binding.parent == directory && binding.inode ==
            node.id)) then
          ⟨node.id, some node, []⟩
        else window
    | none => window

/-- File/name alternatives reset only at that resource's own successful barrier. -/
inductive PersistenceStep : Persistence → Persistence → Prop
  | fileMutation {p : Persistence} {node : Inode} {old : FileWindow} :
      old ∈ p.files → old.inode = node.id →
      PersistenceStep p { p with
        live := replaceInode p.live node
        files := p.files.filter (fun w => w.inode != node.id) ++
          [{ old with pending := old.pending ++ [node] }] }
  | fileCreation {p : Persistence} {node : Inode} : p.live.inode node.id = none →
      (∀ w ∈ p.files, w.inode ≠ node.id) →
      PersistenceStep p { p with
        live := replaceInode p.live node
        files := p.files ++ [⟨node.id, none, [node]⟩] }
  | fileBarrier {p : Persistence} {node : Inode} {window : FileWindow} :
      p.live.inode node.id = some node → window ∈ p.files → window.inode = node.id →
      PersistenceStep p { p with files := p.files.filter (fun w => w.inode != node.id) ++
        [⟨node.id, some node, []⟩] }
  | namespace {p : Persistence} {parent : Nat} {name : String} {inode : Option Nat}
      {window : DirectoryWindow} : window ∈ p.directories → window.directory = parent →
      (parent ≠ p.root ∨ name ≠ "CURRENT" ∨ p.selector.initialized = false) →
      PersistenceStep p { p with
        live := replaceBinding p.live parent name inode
        directories := p.directories.filter (fun w => w.directory != parent) ++
          [{ window with pending := window.pending ++
            [((replaceBinding p.live parent name inode).bindings.filter fun b => b.parent ==
              parent)] }] }
  | directoryBarrier {p : Persistence} {window : DirectoryWindow} : window ∈ p.directories →
      PersistenceStep p { p with
        files := stabilizedDirectories p window.directory
        directories := p.directories.filter (fun w => w.directory != window.directory) ++
          [⟨window.directory, p.live.bindings.filter (fun b => b.parent == window.directory), []⟩] }
  | directoryCreation {p : Persistence} {directory : Nat} :
      (∀ w ∈ p.directories, w.directory ≠ directory) →
      PersistenceStep p { p with directories := p.directories ++ [⟨directory, [], []⟩] }
  | replacement {p : Persistence} {selector : Selector} {temporary : String}
      {window : DirectoryWindow} :
      p.selector.initialized = true → p.selector.replacement = none →
      p.live.binding p.root temporary = some selector.inode → temporary ≠ "CURRENT" →
      window ∈ p.directories → window.directory = p.root →
      PersistenceStep p { p with
        live := replaceBinding (replaceBinding p.live p.root temporary none)
          p.root "CURRENT" (some selector.inode)
        directories := p.directories.filter (fun w => w.directory != p.root) ++
          [{ window with pending := window.pending ++
            [((replaceBinding (replaceBinding p.live p.root temporary none)
              p.root "CURRENT" (some selector.inode)).bindings.filter fun b => b.parent ==
                p.root)] }]
        selector := { p.selector with
          replacement := some selector
          renamed := true
          rootBarrier := false } }
  | rootBarrier {p : Persistence} :
      (∃ window ∈ p.directories, window.directory = p.root ∧ window.pending = []) →
      PersistenceStep p { p with selector := ⟨p.selector.initialized,
        p.selector.replacement.or p.selector.durable, none, false, true⟩ }
  | initialized {p : Persistence} {selected : Selector} :
      p.selector.initialized = false → p.live.binding p.root "CURRENT" = some selected.inode →
      (∃ window ∈ p.directories, window.directory = p.root ∧ window.pending = []) →
      (∃ window ∈ p.directories, window.directory = p.parent ∧ window.pending = []) →
      PersistenceStep p { p with selector := ⟨true, some selected, none, false, true⟩ }
  | adopted {p : Persistence} {selected : Selector} : p.selector.initialized = true →
      p.live.binding p.root "CURRENT" = some selected.inode →
      (∃ window ∈ p.directories, window.directory = p.root ∧ window.pending = []) →
      PersistenceStep p { p with selector := ⟨true, some selected, none, false, true⟩ }

inductive Syscall where
  | openRoot | openDirectory | mkdir | createFile | readFile | stat | read | write | syncFile
  | close | publishRename | publishLink | unlinkTemp | replaceCurrent | syncDirectory | lock |
    entropy
  deriving Repr, DecidableEq

def nativeSymbol : Syscall → String
  | .openRoot | .openDirectory | .createFile | .readFile => "openat"
  | .mkdir => "mkdirat" | .stat => "fstat" | .read => "read" | .write => "write"
  | .syncFile | .syncDirectory => "fsync" | .close => "close"
  | .publishRename => "renameat2" | .publishLink => "linkat" | .unlinkTemp => "unlinkat"
  | .replaceCurrent => "renameat" | .lock => "flock" | .entropy => "getrandom"

def eintrBudget : Syscall → Nat
  | .close | .mkdir | .publishRename | .publishLink | .unlinkTemp | .replaceCurrent => 0
  | _ => 64

inductive NamespaceBackend where
  | renameNoReplace | linkUnlink
  deriving Repr, DecidableEq

inductive WriterState where
  | healthy | poisoned | closing | closed
  deriving Repr, DecidableEq

inductive StorageStatus where
  | knownNotCommitted | indeterminate
  deriving Repr, DecidableEq

inductive DependencyKind where
  | newFile | equalOrphan | durableBase
  deriving Repr, DecidableEq

structure Dependency where
  object : ObjectRef
  description : Nat
  inode : Nat
  parent : Nat
  name : String
  ancestors : List Nat
  kind : DependencyKind
  deriving Repr, DecidableEq

structure Candidate where
  selector : Selector
  state : State
  dependencies : List Dependency
  generationDependency : Dependency
  currentDescription : Nat
  currentInode : Nat
  deriving Repr

inductive PolicyEvent where
  | written (description inode : Nat)
  | fileSynced (description inode : Nat)
  | closed (description inode : Nat)
  | reuseVerified (description inode parent : Nat) (name : String)
  | published (inode parent : Nat) (name : String)
  | directorySynced (directory : Nat)
  | generationPublished (root : RecordRef .generation)
  | currentReplaced (inode : Nat)
  | installed (root : RecordRef .generation)
  | completed (ticket generation : Nat)
  | transportClosed (ticket : Nat)
  | poisoned (status : StorageStatus)
  | openValidated
  | openAdopted
  | initAcknowledged
  deriving Repr, DecidableEq

def At (trace : List PolicyEvent) (index : Nat) (event : PolicyEvent) : Prop :=
  trace[index]? = some event

def AncestorBarriers (trace : List PolicyEvent) (afterIndex cutoff : Nat) : List Nat → Prop
  | [] => True
  | directory :: rest => ∃ index, afterIndex < index ∧ index < cutoff ∧
      At trace index (.directorySynced directory) ∧ AncestorBarriers trace index cutoff rest

/-- Reuse equality is not durability; orphan validation/sync/name/ancestor barriers are explicit.
The base set is the prior validated durable closure, never a caller-supplied Boolean. -/
def DependencyDurableBefore (base : List ObjectRef) (trace : List PolicyEvent)
    (dep : Dependency) (cutoff : Nat) : Prop :=
  match dep.kind with
  | .durableBase => dep.object ∈ base
  | .newFile => ∃ written synced closed published directory,
      written < synced ∧ synced < closed ∧ closed < published ∧ published < directory ∧
      directory < cutoff ∧ At trace written (.written dep.description dep.inode) ∧
      At trace synced (.fileSynced dep.description dep.inode) ∧
      At trace closed (.closed dep.description dep.inode) ∧
      At trace published (.published dep.inode dep.parent dep.name) ∧
      At trace directory (.directorySynced dep.parent) ∧
      AncestorBarriers trace directory cutoff dep.ancestors
  | .equalOrphan => ∃ validated synced closed directory,
      validated < synced ∧ synced < closed ∧ closed < directory ∧ directory < cutoff ∧
      At trace validated (.reuseVerified dep.description dep.inode dep.parent dep.name) ∧
      At trace synced (.fileSynced dep.description dep.inode) ∧
      At trace closed (.closed dep.description dep.inode) ∧
      At trace directory (.directorySynced dep.parent) ∧
      AncestorBarriers trace directory cutoff dep.ancestors

/-- One consistent indexed chain prevents an unrelated earlier directory sync masking a gap. -/
def CommitOrder (base : List ObjectRef) (rootDirectory : Nat)
    (candidate : Candidate) (trace : List PolicyEvent) : Prop :=
  ∃ generation written synced closed replaced root installed,
    generation < written ∧ written < synced ∧ synced < closed ∧ closed < replaced ∧
    replaced < root ∧ root < installed ∧
    At trace generation (.generationPublished candidate.selector.generation) ∧
    At trace written (.written candidate.currentDescription candidate.currentInode) ∧
    At trace synced (.fileSynced candidate.currentDescription candidate.currentInode) ∧
    At trace closed (.closed candidate.currentDescription candidate.currentInode) ∧
    At trace replaced (.currentReplaced candidate.currentInode) ∧
    At trace root (.directorySynced rootDirectory) ∧
    At trace installed (.installed candidate.selector.generation) ∧
    (∀ dep ∈ candidate.dependencies, DependencyDurableBefore base trace dep generation) ∧
    DependencyDurableBefore base trace candidate.generationDependency written ∧
    candidate.generationDependency.object = .record candidate.selector.generation.erase ∧
    (∀ index ticket, At trace index (.completed ticket candidate.selector.number) → installed <
      index)

/-- Terminal persistence failure never permits a later publication/installation/success. -/
def FailureExact (trace : List PolicyEvent) : Prop :=
  ∀ pre post status, trace = pre ++ .poisoned status :: post →
    ∀ event ∈ post, match event with
      | .published _ _ _ | .generationPublished _ | .currentReplaced _ | .installed _ |
        .completed _ _ => False
      | _ => True

structure Acknowledgments where
  initialized : Bool
  acknowledged : List State
  lastDurableBarrier : Option State
  inFlight : Option State
  deriving Repr

/-- The independent command oracle retains values, not only a generation counter. -/
def HistoryPrefix (old new : State) : Prop := old.store = new.store ∧
  old.generation ≤ new.generation ∧ old.authority <+: new.authority ∧
  old.entries <+: new.entries ∧ old.origins <+: new.origins ∧ old.revisions <+: new.revisions ∧
  old.audits <+: new.audits ∧ old.answers <+: new.answers ∧
  old.admissions <+: new.admissions ∧ old.deliveries <+: new.deliveries ∧
  old.descriptors <+: new.descriptors

/-- Partial completion release acknowledges its whole atomic batch; a completed root barrier
forces the complete successor even if no reply was emitted. -/
def AllowedRecoveredState (a : Acknowledgments) (state : State) : Prop :=
  ((a.acknowledged.getLast? = some state) ∨ a.inFlight = some state) ∧
  (∀ acknowledged ∈ a.acknowledged, HistoryPrefix acknowledged state) ∧
  (∀ durable ∈ a.lastDurableBarrier, durable.generation ≤ state.generation ∧
    HistoryPrefix durable state)

def Image.resolve (image : Image) : Nat → List String → Option Inode
  | start, [] => image.inode start
  | start, name :: rest =>
      match image.inode start with
      | none => none
      | some parent =>
          if parent.kind = .directory then
            (image.binding start name).bind fun childId =>
              (image.inode childId).bind fun child =>
                if child.device = parent.device then image.resolve childId rest else none
          else none

def objectComponents (ref : ObjectRef) : List String :=
  let hex := ref.digest.hex.toList
  [match ref with | .blob _ => "blobs" | .record _ => "records",
   String.ofList (hex.take 2), String.ofList (hex.drop 2)]

def WorldFromImage (root : Nat) (image : Image) (world : World) : Prop :=
  (∀ ref, ref.Valid → world.bytes ref =
    (image.resolve root (objectComponents ref)).bind (fun node =>
      if node.kind = .regular then some node.bytes else none)) ∧
  (∀ ref payload, world.records ref = some payload ↔ ∃ bytes,
    world.bytes (.record ref) = some bytes ∧ EnvelopeOutcome ref.kind bytes (.ok payload))

/-- Real selected bytes, not an oracle state returned without reading CURRENT. -/
def SelectedImageState (hash : Hash) (limits : Limits) (root : Nat)
    (image : Image) (state : State) : Prop :=
  (∀ name ∈ ["records", "blobs", "tmp"], ∃ node,
    image.resolve root [name] = some node ∧ node.kind = .directory) ∧
  (∃ lock, image.resolve root ["LOCK"] = some lock ∧ lock.kind = .regular) ∧
  ∃ current value generation address world,
    image.resolve root ["CURRENT"] = some current ∧ current.kind = .regular ∧
    CurrentEncoding value current.bytes ∧ field value "generation" = refValue generation.erase ∧
    numberAt value "number" = state.generation ∧ WorldFromImage root image world ∧
    Representation hash limits state address world generation

/-- Defect-free availability is positive: exact selected logical state + acknowledgment prefix. -/
def HealthyRecovery (hash : Hash) (limits : Limits) (openImage : Image → Except ReadError State)
    (a : Acknowledgments) (p : Persistence) : Prop :=
  a.initialized = true → ∀ image, CrashImage p image →
    ∃ state, openImage image = .ok state ∧ SelectedImageState hash limits p.root image state ∧
      CommittedState state ∧ AllowedRecoveredState a state

/-- Initialization has its own pre-ack case; an acknowledged empty genesis must reopen. -/
def GenesisRecovery (hash : Hash) (limits : Limits)
    (openImage : Image → Except ReadError State) (p : Persistence) : Prop :=
  p.selector.initialized = true → ∀ image, CrashImage p image →
    ∃ state, openImage image = .ok state ∧ SelectedImageState hash limits p.root image state ∧
      state.generation = 0 ∧ state.counters = {}

end FvapiSpec.Store
