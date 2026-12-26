import Fvapi.Store.Dev
import FvapiSpec.StoreNative
import tests.store.native.Kernel

/-! The native test driver beside a witness: every libc call + its answer steps through the reviewed
kernel text (`StoreNative.after`), every call issued is one that text speaks about (`Legal`), after
every frame the directory = the live image the text allows, and no two files that still have a name
or a descriptor share a device + inode number. The driver's command line ⇒ any suite runs on it. A
disagreement: one line on stderr, rc 99. Environment:
`FVAPI_CONFORM_PLANT=N` tells the witness a wrong answer to call N: every suite must then end in 99;
`FVAPI_CONFORM_FAULT=FIRST:COUNT:CODE:PART` = `Fault`: calls that go wrong for driver + witness;
`FVAPI_CONFORM_LOG=FILE` gets one line per call: its number, the call, the answer. -/
namespace tests.store.native.Conform

open Fvapi.Sys Fvapi.Store.DevRuntime
open FvapiSpec.Store FvapiSpec.StoreNative

/-- An answer no kernel gives, close to `reply`. -/
def planted : Files.Reply → Files.Reply
  | .done => .bytes .empty
  | .opened file => .wrote file
  | .facts facts => .facts { facts with device := facts.device + 1 }
  | .wrote count => .wrote (count + 1)
  | .bytes bytes => .bytes (bytes.push 0)
  | .errno _ => .opened 0

structure Witness where
  /-- Where kernel + disk may stand. -/
  kernels : List Kernel
  /-- Device + inode number of the nodes seen so far, by the text's own number. -/
  known : List ((Nat × Nat) × Nat) := []
  calls : Nat := 0

/-- The node still has a name or a descriptor. -/
def reachable (k : Kernel) (inode : Nat) : Bool :=
  k.disk.live.bindings.any (·.inode == inode) || k.held.any (·.inode == inode) ||
    inode == k.disk.parent

def Witness.identified (w : Witness) (k : Kernel) (file : Nat) (facts : Files.Facts) : Bool :=
  match k.descriptor file with
  | none => false
  | some held =>
    let pair := (facts.device, facts.inode)
    w.known.all fun (other, inode) => !reachable k inode || (other == pair) == (inode == held.inode)

/-- Where a failed write leaves the kernel, the file `size` bytes long by now: one of the states
`after` lists (`NativeKernel.put_after`), which lists one for every byte. -/
def torn (k : Kernel) (file : Nat) (bytes : Bytes) (code size : Nat) : List Kernel :=
  match k.descriptor file, k.node file with
  | some held, some node =>
    if size = node.bytes.length then [k] else
    if size < node.bytes.length || held.position + bytes.length < size then [] else
    (put { k with honest := k.honest && code == 4 } file
      (bytes.take (size - held.position))).toList
  | _, _ => []

/-- `size` = the file's, after a write that failed. -/
def Witness.step (w : Witness) (plant size : Option Nat) (call : Files.Call) (reply : Files.Reply) :
    Except String Witness := do
  let number := w.calls + 1
  let reply := if plant = some number then planted reply else reply
  let told := callOf call
  let legal := w.kernels.filter fun k => Decidable.decide (Legal k told)
  if legal.isEmpty then throw s!"call {number} is outside the text: {shown told}"
  let next := (legal.flatMap fun k => match told, replyOf reply, size with
    | .write file bytes, .errno (code + 1), some size => torn k file bytes (code + 1) size
    | _, answer, _ => after k told answer).eraseDups
  if next.isEmpty then throw s!"call {number}: no kernel answers this: {shown told}"
  let (next, known) ← match call, reply with
    | .stat file, .facts facts =>
      let next := next.filter fun k => w.identified k file facts
      if next.isEmpty then throw s!"call {number}: not the descriptor's file: {shown told}"
      pure (next, ((next.head?.bind (·.descriptor file)).map fun held =>
        ((facts.device, facts.inode), held.inode)).toList ++ w.known)
    | _, _ => pure (next, w.known)
  return { kernels := next, known, calls := number }

/-! Calls that go wrong. -/

/-- `count` calls from call `first` on. `code` = the errno told, 0 = none; `part` = how much is done
all the same: bytes of a read, a write or a draw, of any other call all (1) or nothing (0). A close
always happens. The file's position moves with the bytes a failed write leaves ⇒ no `part` with
errno 4, after which the driver writes on. -/
structure Fault where
  first : Nat
  count : Nat
  code : Nat
  part : Nat

def Fault.ofString? (text : String) : Option Fault :=
  match (text.splitOn ":").mapM String.toNat? with
  | some [first, count, code, part] => some ⟨first, count, code, part⟩
  | _ => none

/-- What is done of a call. -/
def Fault.done (fault : Fault) : Files.Call → Option Files.Call
  | .close file => some (.close file)
  | call => if fault.part = 0 then none else some <| match call with
    | .write file bytes => .write file (bytes.extract 0 fault.part)
    | .read file count => .read file (min count fault.part)
    | .random count => .random (min count fault.part)
    | call => call

/-- What is told of it. -/
def Fault.told (fault : Fault) : Files.Call → Option Files.Reply → Files.Reply
  | call, reply => if fault.code ≠ 0 then .errno fault.code else match reply, call with
    | some reply, _ => reply
    | none, .write _ _ => .wrote 0
    | none, .read _ _ | none, .random _ => .bytes .empty
    | none, _ => .errno 5

/-! The directory as it is. -/

structure Found where
  path : List String
  facts : Files.Facts
  bytes : ByteArray

private def ask (table : IO.Ref Files.Table) (call : Files.Call) : IO Files.Reply := do
  let (reply, next) ← Files.perform (← table.get) call
  table.set next
  match reply with
  | some reply => return reply
  | none => throw (IO.userError "conform: broken boundary")

private partial def contents (table : IO.Ref Files.Table) (file : Nat) (read : ByteArray) :
    IO ByteArray := do
  match ← ask table (.read file 1048576) with
  | .bytes bytes => if bytes.isEmpty then return read else contents table file (read ++ bytes)
  | _ => throw (IO.userError "conform: read")

/-- Every node at or below `name` in the directory `parent`, a directory before its children. -/
private partial def scan (table : IO.Ref Files.Table) (parent device : Nat) (at_ : System.FilePath)
    (path : List String) (name : String) : IO (List Found) := do
  match ← ask table (.openAt parent name .read) with
  | .opened file =>
    let .facts facts ← ask table (.stat file) | throw (IO.userError "conform: stat")
    let found ← match facts.kind with
      | .regular => pure [⟨path, facts, ← contents table file .empty⟩]
      | .other => pure [⟨path, facts, .empty⟩]
      | .directory =>
        let names := ((← at_.readDir).map (·.fileName)).qsort (· < ·)
        let below ← names.toList.mapM fun (child : String) =>
          scan table file facts.device (at_ / child) (path ++ [child]) child
        pure (⟨path, facts, .empty⟩ :: below.flatten)
    let _ ← ask table (.close file)
    return found
  | .errno 2 => return []
  | .errno _ => return [⟨path, ⟨.other, device, 0, 0⟩, .empty⟩]
  | _ => throw (IO.userError "conform: open")

/-- The root's nodes (its own path = `[]`) + what `fstat` tells of its parent. -/
def tree (root : Files.RootPath) : IO (Files.Facts × List Found) := do
  let table ← IO.mkRef (∅ : Files.Table)
  let .opened parent ← ask table (.openParent root.parent) | throw (IO.userError "conform: parent")
  let .facts facts ← ask table (.stat parent) | throw (IO.userError "conform: parent")
  let found ← scan table parent facts.device (System.FilePath.mk root.parent / root.name) []
    root.name
  let _ ← ask table (.close parent)
  return (facts, found)

/-- Two names of one file (a process that died between `link` + `unlink`) = one number. -/
def begins (root : Files.RootPath) : IO Witness := do
  let (parent, found) ← tree root
  let numbered := (found.zipIdx 1).map fun (node, id) =>
    let first := if node.facts.inode = 0 then none else (found.zipIdx 1).find? fun (other, _) =>
      (other.facts.device, other.facts.inode) = (node.facts.device, node.facts.inode)
    (node, (first.map Prod.snd).getD id)
  let inode := fun path => (numbered.find? fun (node, _) => node.path == path).map Prod.snd
  let nodes : List Inode := (⟨0, parent.device, .directory, []⟩ :: numbered.map fun (node, id) =>
    ⟨id, node.facts.device, kindOf node.facts.kind, node.bytes.data.toList⟩).eraseDups
  let bindings := numbered.map fun (node, id) => match node.path.getLast? with
    | none => (⟨0, root.name, id⟩ : Binding)
    | some name => ⟨(inode node.path.dropLast).getD 0, name, id⟩
  return { kernels := [started 0 1 (found.length + 1) ⟨nodes, bindings⟩]
           known := ((parent.device, parent.inode), 0) ::
             (numbered.filter fun (node, _) => node.facts.inode != 0).map fun (node, id) =>
               ((node.facts.device, node.facts.inode), id) }

private def namesOf : Nat → Image → List String → Nat → List (List String × NodeKind × Bytes)
  | 0, _, _, _ => []
  | fuel + 1, image, path, inode => match image.inode inode with
    | none => []
    | some node => (path, node.kind, if node.kind = .regular then node.bytes else []) ::
      ((image.bindings.filter (·.parent == inode)).mergeSort fun a b => a.name ≤ b.name).flatMap
        fun binding => namesOf fuel image (path ++ [binding.name]) binding.inode

def Witness.agrees (w : Witness) (root : Files.RootPath) (found : List Found) :
    Except String Witness := do
  let real := found.map fun node => (node.path, kindOf node.facts.kind, node.bytes.data.toList)
  let kernels := w.kernels.filter fun k =>
    ((k.disk.live.binding k.disk.parent root.name).elim [] (namesOf 5 k.disk.live [])) == real
  if kernels.isEmpty then throw s!"after call {w.calls} the directory is no live image of the text"
  return { w with kernels }

def ends (problem : String) : IO Unit := do
  IO.eprintln s!"conform: {problem}"
  IO.Process.exit 99

/-- The driver's calls: performed, or as far as `fault` lets them happen. -/
def performed (perform : Native.Perform) (fault : Option Fault) (call : Files.Call) :
    IO (Option Files.Reply) := do
  let some fault := fault | perform call
  let reply ← match fault.done call with
    | none => pure none
    | some part => match ← perform part with
      | none => return none
      | reply => pure reply
  if let some (.opened file) := reply then
    if fault.code ≠ 0 then let _ ← perform (.close file)
  return some (fault.told call reply)

def run (root : Files.RootPath) : IO UInt32 := do
  let plant := (← IO.getEnv "FVAPI_CONFORM_PLANT").bind String.toNat?
  let fault := (← IO.getEnv "FVAPI_CONFORM_FAULT").bind Fault.ofString?
  let log ← (← IO.getEnv "FVAPI_CONFORM_LOG").mapM fun path => IO.FS.Handle.mk path .append
  let witness ← IO.mkRef (← begins root)
  let kernel ← Native.system
  let perform : Native.Perform := fun call => do
    let w ← witness.get
    let number := w.calls + 1
    let reply ← performed kernel (fault.filter fun fault =>
      fault.first ≤ number && number < fault.first + fault.count) call
    if let some reply := reply then
      let size ← match call, reply with
        | .write file _, .errno _ => match ← performed kernel none (.stat file) with
          | some (.facts facts) => pure (some facts.size)
          | _ => pure none
        | _, _ => pure none
      if let some log := log then
        log.putStrLn s!"{number} {shown (callOf call)} -> {shown (replyOf reply)}"
        log.flush
      match w.step plant size call reply with
      | .ok next => witness.set next
      | .error problem => ends problem
    return reply
  let some setting ← Native.Setting.read root | return 2
  letI := Native.host setting
  let serve := Native.serve root perform
  session (fun output state frame => do
    let result ← serve output state frame
    -- What an import makes, no call of the store's made: the text starts over from it.
    if Fvapi.Store.textAt frame.header "op" = "import" then
      witness.set { ← begins root with calls := (← witness.get).calls }
    match (← witness.get).agrees root (← tree root).2 with
    | .ok next => witness.set next
    | .error problem => ends problem
    return result) {}

end tests.store.native.Conform

def main (args : List String) : IO UInt32 := do
  match args with
  | ["dev", "store", "run", "--backend", "native", "--root", root] =>
    let some root := Fvapi.Sys.Files.RootPath.ofString? root | return 2
    tests.store.native.Conform.run root
  | "dev" :: "store" :: rest => Fvapi.Store.Dev.run rest
  | _ => return 2
