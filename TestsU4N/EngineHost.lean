import Fvapi.Store.Engine
import Std.Sync.Mutex

/-! JSON lines on stdin/stdout. All verdicts and stores come through the public engine.
The coordinator owns handles, not engine state. A gate stops one outside call without
holding the probe lock, so readers, submissions and close can race the stopped task. -/
namespace NativeProbe
open Fvapi.Store
open Fvapi.Sys.Files (Call Reply RootPath)
open Fvapi.Json (Value)

abbrev J := Value
abbrev obj := Value.object

def num (n : Nat) : J := .int n
def getV (v : J) (k : String) : J := (v.get? k).getD .null
def str (v : J) (k : String) : String := ((getV v k).asStr?).getD ""
def nat (v : J) (k : String) (d := 0) : Nat := ((getV v k).asInt?).map Int.toNat |>.getD d
def arr (v : J) (k : String) : List J := ((getV v k).asArr?).getD []
def bad (s : String) : IO J := throw (IO.userError ("host: " ++ s))
def err (v : J) : J := obj [("error", v)]
def status : Except RuntimeError J → J
  | .error e => err (DevRender.runtimeError e)
  | .ok v => v

def hex (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def unpack (text : String) : Option ByteArray := do
  let mut buf := ByteArray.empty
  let mut first := none
  for ch in text.toList do
    let x ← hex ch
    match first with
    | none => first := some x
    | some hi =>
      buf := buf.push (hi*16+x).toUInt8
      first := none
  guard first.isNone
  return buf

def source (v : J) : Option Session.Source := do
  let raw ← unpack (str v "hex")
  let k := str v "kind"
  if k == "blob" then return .blob raw
  return .record (← kindOfName k) raw

def readRef (v : J) : Option ObjectRef := do
  let digest : Digest := ⟨str v "sha256"⟩
  let size := nat v "bytes"
  if (v.get? "kind").isNone then return .blob ⟨digest, size⟩
  return .record ⟨← kindOfName (str v "kind"), digest, size⟩

def clockBytes (value width : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:width] do
    b := b.push (value >>> ((width-1-i)*8)).toUInt8
  return b

def callName : Call → String
  | .openParent .. => "parent"
  | .openAt .. => "open"
  | .createFile .. => "create"
  | .makeDirectory .. => "mkdir"
  | .stat .. => "stat"
  | .read .. => "read"
  | .write .. => "write"
  | .sync .. => "sync"
  | .close .. => "close"
  | .renameNew .. => "rename"
  | .link .. => "link"
  | .unlink .. => "unlink"
  | .replace .. => "replace"
  | .lock .. => "lock"
  | .random .. => "random"

structure Gate where
  name : String
  key : String
  pause : IO.Promise Unit
  skip : Nat
  errno : Nat
  reached : Bool := false

structure Feed where
  wall : Nat := 0
  mono : Nat := 0
  turns : List Gate := []
  tape : List Nat := []
  cursorTape : List Nat := []
  serial : Nat := 0
  cursorSerial : Nat := 0
  log : Array String := #[]
  tickets : List (String × Engine.Ticket) := []

abbrev Control := Std.Mutex Feed

def intercept (feed : Control) (name : String) : IO Nat := do
  let hit ← feed.atomically do
    let f ← get
    let turn := f.turns.find? fun g => !g.reached && g.name == name
    let active := turn.filter (·.skip == 0)
    let gates := match turn with
      | none => f.turns
      | some g => f.turns.map fun h => if h.key == g.key then
          { h with skip := h.skip - 1, reached := h.skip == 0 } else h
    set { f with log := f.log.push name, turns := gates }
    pure active
  if let some g := hit then
    let some _ ← IO.wait g.pause.result? | throw (IO.userError "lost gate")
    return g.errno
  return 0

def draw (feed : Control) (cursor : Bool) (width : Nat) : IO (Option Reply) := do
  let value ← feed.atomically do
    let f ← get
    if cursor then
      set { f with cursorSerial := f.cursorSerial+1, cursorTape := f.cursorTape.drop 1 }
      pure (f.cursorTape.head?.getD (900001+f.cursorSerial))
    else
      set { f with serial := f.serial+1, tape := f.tape.drop 1 }
      pure (f.tape.head?.getD (1+f.serial))
  return some (.bytes (clockBytes value width))

def outside (feed : Control) : IO Engine.Outside := do
  let os ← Engine.Outside.system
  return {
    perform := fun call => do
      let code ← intercept feed (callName call)
      if code != 0 then
        if let .close _ := call then discard (os.perform call)
        return some (.errno code)
      if let .random n := call then return ← draw feed false n
      os.perform call
    wall := do
      discard (intercept feed "wall")
      feed.atomically do pure (← get).wall
    monotonic := do
      discard (intercept feed "mono")
      feed.atomically do pure (← get).mono
    random := do
      let code ← intercept feed "cursor"
      if code != 0 then return some (.errno code)
      draw feed true 16
  }

def settings (root : RootPath) (v : J) : Engine.Settings :=
  let n := nat (getV v "limits")
  let limits : Limits := ⟨n "queue_commands", n "queue_retained_bytes", n "queue_reply_bytes",
    n "batch_commands", n "batch_retained_bytes", n "cursor_handles", n "cursor_bytes",
    n "pinned_bytes",
    n "reply_bytes", n "tail_operations", n "tail_bytes", n "cursor_lifetime_ms"⟩
  let mode :=
    if str v "profile" == "link-unlink" then NamespaceMode.linkUnlink else .renameNoReplace
  ⟨root, limits, mode, nat v "entries" 1024, nat v "bytes" 67108864⟩

def configure (feed : Control) (v : J) : IO J := do
  let nums := fun k => (arr v k).filterMap fun j => j.asInt?.map Int.toNat
  feed.atomically do
    let f ← get
    set { f with
      wall := nat v "wall" f.wall
      mono := nat v "mono" f.mono
      tape := if (v.get? "tape").isSome then nums "tape" else f.tape
      cursorTape := if (v.get? "cursors").isSome then nums "cursors" else f.cursorTape }
  return obj []

def controls (feed : Control) (v : J) : IO J := do
  let key := str v "key"
  match str v "op" with
  | "set" => configure feed v
  | "gate" =>
    let g : Gate := ⟨str v "name", key, ← IO.Promise.new, nat v "skip", nat v "errno", false⟩
    feed.atomically do modify fun f => { f with turns := f.turns ++ [g] }
    return obj []
  | "release" =>
    let some g ← feed.atomically (do pure ((← get).turns.find? (·.key == key))) | bad "gate"
    g.pause.resolve ()
    return obj []
  | "status" =>
    let f ← feed.atomically get
    return obj [("log", .arr (f.log.toList.map Value.str)), ("serial", num f.serial),
      ("cursor", num f.cursorSerial), ("hit", .arr (f.turns.filterMap fun g =>
        if g.reached then some (.str g.key) else none))]
  | _ => bad "control"

def submit (e : Engine) (f : Control) (v : J) : IO J := do
  let some src := (arr v "sources").mapM source | bad "source"
  let c := getV v "command"
  let charge := Engine.chargeOf src c
  if str v "op" == "charge" then return num charge
  let answer ← if str v "op" == "alone" then
      e.submitAlone (nat v "charge" charge) fun moment => do
        if let some fail := v.get? "fail" then throw fail
        if nat v "now" moment.now != moment.now ||
            nat v "generation" moment.root.state.generation != moment.root.state.generation ||
            ((v.get? "current").isSome && moment.root.current != (str v "current").toUTF8) then
          throw (.str "wrong preparation moment")
        return (src, c)
    else e.submit src c
  match answer with
  | .error x => return err (DevRender.runtimeError x)
  | .ok ticket =>
    f.atomically do
      modify fun state => { state with tickets := (str v "id", ticket) :: state.tickets }
    return obj [("entered", .bool true)]

def job (e : Engine) (feed : Control) (v : J) : IO J := do
  let op := str v "op"
  match op with
  | "health" =>
    let h ← e.health
    return obj [("generation", num h.generation), ("poisoned", .bool h.poisoned),
      ("closing", .bool h.closing),
      ("waiting", num h.waiting), ("readers", num h.readers), ("cursors", num h.cursors),
      ("objects", num h.objects), ("bytes", num h.bytes), ("held", num h.held)]
  | "now" => return num (← e.now)
  | "view" =>
    let ref := readRef (getV v "reference")
    return status (← e.withView fun pin =>
      let result := [("snapshot", DevRender.summary pin.root.state),
                     ("current", .str ((String.fromUTF8? pin.root.current).getD "invalid UTF-8"))]
      if (v.get? "reference").isSome then
        match ref with
        | none => .str "bad reference"
        | some r =>
          let value := (readSelectedObject sha256 pin r).map fun b =>
            obj [("sha256", .str (sha256 b).hex), ("bytes", num b.size)]
          obj (("object", status value) :: result)
      else obj result)
  | "page" | "continue" =>
    let query : Engine.Query := ⟨str v "caller", str v "collection", getV v "filter",
      nat v "limit" 1000, nat v "budget" 1048576⟩
    if op == "page" then return status (← e.page query (nat v "position"))
    return status (← e.continuePage (str v "cursor") query)
  | "charge" | "submit" | "alone" => submit e feed v
  | "answer" | "cancel" | "ready" =>
    let some ticket ← feed.atomically (do pure ((← get).tickets.lookup (str v "id"))) | bad "ticket"
    if op == "cancel" then return .bool (← ticket.cancel)
    if op == "ready" then return .bool (← IO.hasFinished ticket.answer)
    let some answer ← IO.wait ticket.answer | bad "lost ticket"
    return match answer with
      | .refused r => obj [("refused", r)]
      | .cancelled => obj [("cancelled", .bool true)]
      | .settled r n => obj [("settled", r), ("generation", num n)]
  | "close" => return (← e.close).map err |>.getD (obj [])
  | _ => bad ("unknown op: " ++ op)

abbrev Work := Task (Except IO.Error J)
structure Driver where
  feed : Control
  engine : Option Engine := none
  pending : List (String × Work) := []

def join (t : Work) : IO J := do
  match ← IO.wait t with
  | .ok x => return x
  | .error ex => throw ex

def command (d : Driver) (v : J) : IO (Driver × J) := do
  let op := str v "op"
  if ["set", "gate", "status", "release"].contains op then return (d, ← controls d.feed v)
  if op == "init" || op == "open" then
    let some root := RootPath.ofString? (str v "root") | throw (IO.userError "root")
    let sys ← outside d.feed
    let cfg := settings root v
    let x ← if op == "init" then Engine.init cfg (str v "store") (str v "founder") sys
      else Engine.open' cfg sys
    match x with
    | .error fault => return (d, err fault)
    | .ok e => return ({ d with engine := some e }, obj [])
  let some e := d.engine | throw (IO.userError "engine")
  let key := str v "key"
  if op == "fork" then
    let task ← IO.asTask (job e d.feed (getV v "job")) .dedicated
    return ({ d with pending := (key, task) :: d.pending }, obj [])
  if op == "join" || op == "done" then
    let some t := d.pending.lookup key | throw (IO.userError "job")
    if op == "done" then return (d, .bool (← IO.hasFinished t))
    return ({ d with pending := d.pending.filter (·.1 != key) }, ← join t)
  if op == "parallel" then
    let start ← IO.Promise.new (α := Unit)
    let tasks ← (arr v "jobs").mapM fun j => IO.asTask (do
      discard (IO.wait start.result?)
      job e d.feed j) .dedicated
    start.resolve ()
    return (d, .arr (← tasks.mapM join))
  return (d, ← job e d.feed v)

def loop : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut d : Driver := { feed := ← Std.Mutex.new {} }
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok v := Fvapi.Json.decode line.toUTF8 | throw (IO.userError "JSON command")
    let (d', reply) ← command d v
    d := d'
    output.write (Fvapi.Json.print reply)
    output.putStr "\n"
    output.flush
end NativeProbe

def main : IO Unit := do
  try NativeProbe.loop
  catch ex =>
    IO.eprintln (toString ex)
    IO.Process.exit 70
