import Fvapi.Store.ModelIO
import Fvapi.Store.Seal

namespace Fvapi.Store.ModelWriter

open ModelIO

private def calls (values : List Call) : List Instruction := values.map Instruction.before

private def namespaceDirectories : List Instruction := calls [
  .openDirectory "records" "records" "records", .stat "records" .directory,
  .openDirectory "blobs" "blobs" "blobs", .stat "blobs" .directory,
  .openDirectory "tmp" "tmp" "tmp", .stat "tmp" .directory]

/-- The objects `root`'s live seal added (`fresh`) minus its generation record (written last).
Store walks SW-K1: the frozen diff of two whole closures (`after.selected` ∖ `before.selected`)
read both closures per publication; `fresh` is that diff only when `root` is the live seal of
the publication's `before` (both call sites: `DevModel` publication, genesis initialization). -/
private def dependencies (mode : NamespaceMode) (root : SealedRoot) (initial : Bool := false) :
    List Instruction :=
  let generationKey := objectKey (.record root.reference)
  let needed := root.fresh.filter fun key => key != generationKey
  let objects := root.data.cacheFor needed
  -- Existing root→namespace bindings inherit the durable base; only init creates them.
  (objects.map fun item => .file ⟨objectPath item.key, item.bytes, "object_temp", mode,
    .immutable []⟩) ++ calls [.syncDirectory "records" "records", .syncDirectory "blobs" "blobs"] ++
    if initial then calls [.syncDirectory "$root" "root"] else []

private def generation (mode : NamespaceMode) (root : SealedRoot) : List Instruction :=
  let key := objectKey (.record root.reference)
  match root.data.observe key with
  | .bytes bytes => [.file ⟨objectPath key, bytes, "generation_temp", mode,
      .immutable ["generation.published"]⟩] ++
      calls [.syncDirectory "records" "records"] ++ [.phase "generation.durable"]
  | _ => [.abort (.object (.corrupt .graph))]

private def current (mode : NamespaceMode) (root : SealedRoot) (initial : Bool) : Instruction :=
  .file ⟨"CURRENT", root.current, "current_temp", mode,
    .current ⟨root.reference.digest, root.reference.bytes⟩ root.state.generation initial⟩

variable {σ : Type}

private def start (machine : MachineOf σ) (program : List Instruction) : MachineOf σ :=
  { machine with
    program := program
    stopped := none
    installed := false
    acquisition := none
    openedRoot := none
    currentAttempted := false
    unkeyedIndex := none
    allocating := none
    currentTemp := none
    activeJob := none
    primaryError := none
    secondaryError := none
    cleanupCompleted := false
    entropyActive := none
    entropyPurpose := none
    entropyOffset := 0
    collectingEntropy := false
    lastFact := none
    instanceId := none
    retries := 0 }

/-- Semantic allocation precedes the publication program but shares its operation lifetime. -/
def evaluation (machine : MachineOf σ) : MachineOf σ := start machine []

/-- File jobs allocate their temporaries only when their program point executes. -/
def initialization (machine : MachineOf σ) (mode : NamespaceMode) (root : SealedRoot) :
    MachineOf σ :=
  let program := calls [.openDirectory "$parent" "parent" "root_parent",
      .stat "parent" .directory, .mkdir "$root" "root" true] ++
    [.phase "init.root_created"] ++ calls [.openDirectory "$root" "root" "root",
      .stat "root" .directory, .create "LOCK" "lock" "lock", .stat "lock" .regular,
      .syncFile "lock", .lock] ++ [.phase "init.locked"] ++
    calls [.mkdir "records" "records" false, .mkdir "blobs" "blobs" false,
      .mkdir "tmp" "tmp" false] ++ namespaceDirectories ++ dependencies mode root true ++
    calls [.syncDirectory "$parent" "root_parent"] ++ [.phase "init.dependencies_durable"] ++
    generation mode root ++ [current mode root true]
  start machine program

def opening (machine : MachineOf σ) (limits : Limits) : MachineOf σ :=
  let program := calls [.openDirectory "$parent" "parent" "root_parent",
      .stat "parent" .directory, .openDirectory "$root" "root" "root",
      .stat "root" .directory, .openRead "LOCK" "lock" "lock", .stat "lock" .regular,
      .lock, .openRead "CURRENT" "current" "current",
      .stat "current" .regular, .read "current"] ++ [.captureCurrent] ++
      calls [.close "current"] ++ [.startupNext]
  { (start machine program) with acquisition := some { limits } }

def publication (machine : MachineOf σ) (mode : NamespaceMode) (before after : SealedRoot)
    (tickets : List String) (unkeyed : List Nat := []) : MachineOf σ :=
  let publication := if before.state.counters.operation = after.state.counters.operation then []
    else dependencies mode after ++ [.phase "dependencies.durable"] ++
      generation mode after ++ [current mode after false]
  let completed := tickets.flatMap fun ticket =>
    [.completion ticket after.state.generation, .phase "completion.released"]
  start machine (.phase "batch.staged" :: publication ++ completed ++
    unkeyed.map Instruction.unkeyedCompletion)

/-- E-A24b export start: each scoped regular file outside the validated selected cache is read
once through the modeled syscalls (fault script + cuts apply); slots `file`/`shard` ⇒
`ModelIO.cleanup` closes them after a failure while the instance's own descriptions stay. -/
def exportAcquisition (machine : MachineOf σ) (paths : List String) : MachineOf σ :=
  let program := paths.flatMap fun path =>
    let parts := path.splitOn "/"
    let name := parts.getLast?.getD path
    let role := if path = "LOCK" then "lock" else if path = "CURRENT" then "current"
      else if name.startsWith ".fvapi-tmp-" then "object_temp" else "object_final"
    let read := calls [.openRead path "file" role, .stat "file" .regular, .read "file"] ++
      [.captureExport path] ++ calls [.close "file"]
    if parts.length ≤ 1 then read else
      let shard := match parts.head? with
        | some "records" => "record_shard" | some "blobs" => "blob_shard" | _ => "tmp"
      calls [.openDirectory (String.intercalate "/" parts.dropLast) "shard" shard,
        .stat "shard" .directory] ++ read ++ calls [.close "shard"]
  start { machine with exported := [] } program

def closing (machine : MachineOf σ) : MachineOf σ :=
  let descriptions := machine.descriptions.filter fun item => !item.closed
  let ordinary := descriptions.filter fun item =>
    item.role ∉ ["lock", "root", "root_parent"]
  let roots := descriptions.filter fun item => item.role ∈ ["root", "root_parent"]
  let lock := descriptions.filter fun item => item.role == "lock"
  let close := (ordinary ++ roots ++ lock).map fun item => Instruction.before (.close item.slot)
  start machine (.phase "close.quiescent" :: close)

end Fvapi.Store.ModelWriter
