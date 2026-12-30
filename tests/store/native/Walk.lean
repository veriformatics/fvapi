import Fvapi.Store.Engine
import FvapiRef.Store.ObserveReply
import tests.store.native.Commands
import tests.store.native.Kernel

/-! Random histories of a store on a machine that fails (contract `docs/contracts/U4B-native.md` §
5): the engine's own steps (`Fvapi/Store/Session.lean`) over the reviewed kernel text
(`FvapiSpec/StoreNative.lean`) in place of a kernel. Any call may answer what that text admits: an
error with or without its effect, less than it was asked for (half of the machines do so often, no
fault), signals in a row, several in one run. The process may die before any call, or behind the
last. The power may go (`CrashImage`): each name + each file as old as its last barrier, or newer,
or torn. Held all along: every call is one the text speaks about (`Legal`); CURRENT is read +
anything changed under the lock alone; what the store does not keep is closed; an answer rests on
the CURRENT that a barrier on the root holds, byte for byte; a crash leaves that one, or the one a
call has put there since; a healthy machine opens what is left.
  fvapi-store-native-walk [SEED [COUNT]]   the walks SEED ... SEED + COUNT - 1 (default 1, 120)
  fvapi-store-native-walk SEED log         one walk, call by call
rc 0 | 1 a walk failed: its seed, what was wrong, its last calls. -/
namespace tests.store.native.Walk

open Fvapi.Json Fvapi.Sys Fvapi.Store Fvapi.Store.DevRuntime
open FvapiSpec.StoreNative (Kernel)

/-! The machine. -/

inductive Stop where
  | wrong (what : String)
  /-- The process was killed. -/
  | dead

/-- What the walks went through: a walk without faults shows nothing. -/
structure Seen where
  calls : Nat := 0
  faults : Nat := 0
  commits : Nat := 0
  poisoned : Nat := 0
  deaths : Nat := 0
  losses : Nat := 0
  torn : Nat := 0
  opened : Nat := 0
  refused : Nat := 0
  /-- Opens at a root that no answer had told of. -/
  ahead : Nat := 0
  /-- Restarts of a process that died behind such a root's barrier: a power loss must leave it. -/
  silent : Nat := 0
  /-- Reads + writes that got part of what they could. -/
  short : Nat := 0

def Seen.all (seen : Seen) : List (String × Nat) := [("calls", seen.calls), ("faults", seen.faults),
  ("commits", seen.commits), ("poisoned", seen.poisoned), ("deaths", seen.deaths),
  ("losses", seen.losses), ("torn", seen.torn), ("opened", seen.opened),
  ("refused", seen.refused), ("ahead", seen.ahead), ("silent", seen.silent),
  ("short", seen.short)]

structure Walk where
  seed : UInt64
  kernel : Kernel
  /-- One call in `odds` goes wrong, 0 = none. -/
  odds : Nat := 0
  /-- One read or write in `scant` gets part of what it could, 0 = none. -/
  scant : Nat := 0
  /-- The next calls that a signal interrupts. -/
  signals : Nat := 0
  /-- The process dies before its call number `cut` from here. -/
  cut : Option Nat := none
  /-- It dies so many calls after CURRENT was replaced. -/
  late : Option Nat := none
  /-- CURRENT as the last barrier on the root holds it; `none` = there was none. -/
  firm : Option (List UInt8) := none
  /-- CURRENT as a call has put it since. -/
  loose : Option (List UInt8) := none
  seen : Seen := {}
  /-- The last calls, or every one. -/
  log : List String := []
  whole : Bool := false

abbrev M := ExceptT Stop (StateM Walk)

/-- splitmix64. -/
def draw : M Nat := do
  let walk ← get
  let seed := walk.seed + 0x9E3779B97F4A7C15
  set { walk with seed }
  let mixed := (seed ^^^ (seed >>> 30)) * 0xBF58476D1CE4E5B9
  let mixed := (mixed ^^^ (mixed >>> 27)) * 0x94D049BB133111EB
  return (mixed ^^^ (mixed >>> 31)).toNat

def below (bound : Nat) : M Nat := return (← draw) % bound

def one {α : Type} [Inhabited α] (items : List α) : M α := return items[← below items.length]!

def count (step : Seen → Seen) : M Unit := modify fun walk => { walk with seen := step walk.seen }

/-- The answer of a machine with working storage + room (`StoreNative.Healthy`). -/
def usual (k : Kernel) (call : Files.Call) : M Files.Reply := do
  let file := ((List.range (k.held.length + 1)).map (· + 3)).find? fun file =>
    (k.descriptor file).isNone
  let opened := Files.Reply.opened (file.getD 3)
  let named := fun directory name => (k.folder directory).bind fun folder =>
    k.disk.live.binding folder.id name
  match call with
  | .openParent _ => return opened
  | .openAt directory name mode => match (named directory name).bind k.disk.live.inode with
    | none => return .errno 2
    | some node => return match mode, node.kind with
      | _, .symlink => .errno 40
      | .directory, .directory | .read, _ | .lock, .regular => opened
      | .directory, .regular => .errno 20
      | .lock, .directory => .errno 21
  | .createFile directory name =>
    return if (named directory name).isSome then .errno 17 else opened
  | .makeDirectory directory name =>
    return if (named directory name).isSome then .errno 17 else .done
  | .renameNew directory source target | .link directory source target =>
    return if (named directory source).isNone then .errno 2
      else if (named directory target).isSome then .errno 17 else .done
  | .unlink directory name | .replace directory name _ =>
    return if (named directory name).isNone then .errno 2 else .done
  | .stat file => match k.node file with
    | none => return .errno 9
    | some node =>
      let kind := match node.kind with
        | .regular => Files.Kind.regular | .directory => .directory | .symlink => .other
      return .facts ⟨kind, node.device, node.id, node.bytes.length⟩
  | .read file count =>
    let held := (k.descriptor file).map (·.position)
    let bytes := ((k.node file).map (·.bytes)).getD []
    return .bytes ⟨((bytes.drop (held.getD 0)).take count).toArray⟩
  | .write _ bytes => return .wrote bytes.size
  | .random count =>
    let mut bytes := ByteArray.empty
    for _ in [0:count] do bytes := bytes.push (UInt8.ofNat (← draw))
    return .bytes bytes
  | .sync _ | .close _ | .lock _ => return .done

/-- A working machine, too, gives or takes less than it was asked for at times, never nothing. -/
def scanty (reply : Files.Reply) : M Files.Reply := do
  let scant := (← get).scant
  let size := match reply with
    | .bytes bytes => bytes.size
    | .wrote count => count
    | _ => 0
  if scant = 0 ∨ size < 2 then return reply
  if (← below scant) ≠ 0 then return reply
  count fun seen => { seen with short := seen.short + 1 }
  let less := 1 + (← below (size - 1))
  return match reply with
    | .bytes bytes => .bytes (bytes.extract 0 less)
    | _ => .wrote less

/-- EPERM, EIO, EAGAIN, ENOMEM, EACCES, EBUSY, EEXIST, ENOTDIR, ENFILE, EMFILE, ENOSPC, EROFS,
EUCLEAN, EDQUOT, ENOENT, EINVAL. -/
def codes : List Nat := [1, 5, 11, 12, 13, 16, 17, 20, 23, 24, 28, 30, 117, 122, 2, 22]

/-- A call that goes wrong: less than was asked for, a run of signals, an error. -/
def astray (reply : Files.Reply) : M Files.Reply := do
  count fun seen => { seen with faults := seen.faults + 1 }
  match ← below 5, reply with
  | 0, .bytes bytes => return .bytes (bytes.extract 0 (← below (bytes.size + 1)))
  | 0, .wrote count => return .wrote (← below (count + 1))
  | 1, _ =>
    let more ← one [0, 1, 62, 63, 64, 70]
    modify fun walk => { walk with signals := more }
    return .errno 4
  | _, _ => return .errno (← one codes)

/-- One of the states the text leaves kernel + disk in. A write's error lists one for every byte
(`NativeKernel.put_after`): the same choice, made before the states are built. -/
def follows (k : Kernel) (call : Files.Call) (reply : Files.Reply) : M (Option Kernel) := do
  match call, reply with
  | .write file bytes, .errno code =>
    let kept ← one [0, 1, bytes.size, ← below (bytes.size + 1)]
    if kept = 0 then return some k
    return FvapiSpec.StoreNative.put { k with honest := k.honest && code == 4 } file
      (bytes.extract 0 kept).data.toList
  | _, _ =>
    let next := FvapiSpec.StoreNative.after k (callOf call) (replyOf reply)
    if next.isEmpty then return none
    return next[← below next.length]?

/-- Only the holder of the lock reads CURRENT, or changes anything beside the root + LOCK. -/
def locked (k : Kernel) : Files.Call → Bool
  | .openAt _ name _ => name != "CURRENT" || k.locked.isSome
  | .createFile _ name => name == "LOCK" || k.locked.isSome
  | .makeDirectory directory _ =>
    k.locked.isSome || (k.folder directory).any (·.id == k.disk.parent)
  | .write _ _ | .renameNew _ _ _ | .link _ _ _ | .unlink _ _ | .replace _ _ _ => k.locked.isSome
  | _ => true

/-- CURRENT as the names + files stand. -/
def selector (k : Kernel) : Option (List UInt8) :=
  ((k.disk.live.binding k.disk.root "CURRENT").bind k.disk.live.inode).map (·.bytes)

/-- What the call does to the CURRENT a crash may leave. -/
def swapped (walk : Walk) (next : Kernel) : Files.Call → Files.Reply → Walk
  | .renameNew _ _ _, _ | .link _ _ _, _ | .replace _ _ _, _ | .unlink _ _, _ =>
    if selector next = selector walk.kernel then walk else { walk with loose := selector next }
  | .sync file, .done =>
    if (walk.kernel.folder file).any (·.id == walk.kernel.disk.root) then
      { walk with firm := walk.loose.orElse fun _ => walk.firm, loose := none }
    else walk
  | _, _ => walk

def perform (call : Files.Call) : M Files.Reply := do
  let walk ← get
  if walk.cut = some 0 then throw .dead
  let k := walk.kernel
  let told := callOf call
  if ¬ FvapiSpec.StoreNative.Legal k told then throw (.wrong s!"outside the text: {shown told}")
  if !locked k call then throw (.wrong s!"without the lock: {shown told}")
  let healthy ← scanty (← usual k call)
  let reply ← if walk.signals ≠ 0 then
      modify fun walk => { walk with signals := walk.signals - 1 }
      pure (Files.Reply.errno 4)
    else if walk.odds ≠ 0 ∧ (← below walk.odds) = 0 then astray healthy
    else pure healthy
  let (reply, next) ← match ← follows k call reply with
    | some next => pure (reply, next)
    | none => match ← follows k call healthy with
      | some next => pure (healthy, next)
      | none => throw (.wrong s!"no kernel answers {shown (replyOf healthy)}: {shown told}")
  modify fun walk =>
    let line := s!"{shown told} -> {shown (replyOf reply)}"
    let walk := { swapped walk next call reply with
      kernel := next
      cut := walk.cut.map (· - 1)
      seen := { walk.seen with calls := walk.seen.calls + 1 }
      log := line :: if walk.whole then walk.log else walk.log.take 24 }
    match call, walk.late with
    | .replace _ _ _, some late => { walk with cut := some late, late := none }
    | _, _ => walk
  return reply

/-! The store's steps, as `Engine` takes them. -/

def sound {α : Type} : Except Trap α → M α
  | .ok value => return value
  | .error (.capability name) => throw (.wrong s!"broken {name}")
  | .error .usage => throw (.wrong "broken usage")

section Steps

variable [ModelOps.Host Held] [Fixtures Held]

partial def completed (state : Native.State) (last : Option ObserveReply.Reply) :
    M (Native.State × Option ObserveReply.Reply) := do
  let some (state, stopped) ← sound (Native.waiting state) | return (state, last)
  let reply ← perform stopped.request
  let ⟨state, reply⟩ ← sound (Native.answered state stopped reply)
  completed state (some reply)

def performed (response : Except Trap Native.Response) : M (Native.State × Option Value) := do
  let response ← sound response
  let (state, reply) ← completed response.state none
  -- The process may die behind its last call: no answer has left it.
  if (← get).cut = some 0 then throw .dead
  return (state, member (reply.getD response.reply).denote.1 "error")

/-- `init` or `open`. -/
def started (settings : Engine.Settings) (operation : String) (fields : List (String × Value))
    (limits : Limits) (wall : Nat) : M (Except Value (Session.SessionOf Held)) := do
  let session : Session.SessionOf Held :=
    { state := { config := some (Engine.config settings limits wall) } }
  let (state, error) ← performed (session.begin (.native settings.root) operation fields)
  if let some error := error then
    unless (← get).kernel.held.isEmpty do throw (.wrong "a descriptor outlives a failed start")
    return .error error
  return .ok { session with state := { state with
    config := some (Engine.config settings settings.limits wall) } }.rest

def submitted (settings : Engine.Settings) (session : Session.SessionOf Held)
    (submission : Submission) : M (Except Value (Session.SessionOf Held)) :=
  sound (session.submit (.native settings.root) submission.sources submission.command)

/-- A run of what waits; its answers are empty after a run that did not get to its end. -/
def ran (settings : Engine.Settings) (session : Session.SessionOf Held) (wall now : Nat) :
    M Native.State := do
  let session ← sound (session.clock (.native settings.root) wall now)
  return (← performed (session.run (.native settings.root))).1

def closed (settings : Engine.Settings) (session : Session.SessionOf Held) : M Unit := do
  let _ ← performed (session.close (.native settings.root))

end Steps

/-- `none` = the process died in it. -/
def dying {α : Type} (act : M α) : M (Option α) :=
  tryCatch (some <$> act) fun
    | .dead => do
      count fun seen => { seen with deaths := seen.deaths + 1 }
      return none
    | stop => throw stop

/-- The CURRENT that the answers so far rest on; `none` = no init has answered. -/
abbrev Told := Option (List UInt8)

/-- The store stands at the CURRENT the root's barrier holds, byte for byte. -/
def standing (session : Session.SessionOf Held) : M Told := do
  let some root := session.state.root | throw (.wrong "no root")
  let current := some root.current.data.toList
  let walk ← get
  unless walk.firm = current ∧ walk.loose = none ∧ selector walk.kernel = current do
    throw (.wrong s!"generation {root.state.generation} is not the one a barrier holds")
  return current

def safely : M Unit :=
  modify fun walk => { walk with odds := 0, signals := 0, cut := none, late := none }

/-- From here on calls go wrong, or the process is to die. -/
def risk : M Unit := do
  let odds ← one [0, 0, 0, 2000, 500, 200, 60, 15]
  let (cut, late) ← match ← below 3 with
    | 0 => pure (some (← below 260), none)
    | 1 => pure (none, some (← below 6))
    | _ => pure (none, none)
  modify fun walk => { walk with odds, signals := 0, cut, late }

def wrote (value : Value) : String := String.fromUTF8! (Fvapi.Json.print value)

def files : M (List Nat) := return (← get).kernel.held.map (·.file)

/-- Some rounds of commands, then the end: closed, or left as it stands. -/
def lived [ModelOps.Host Held] [Fixtures Held] (settings : Engine.Settings) (life : Nat)
    (first : Session.SessionOf Held) (known : Told) : M Told := do
  let mine ← files
  let mut session := first
  let mut told := known
  for round in [0:1 + (← below 3)] do
    for command in [0:1 + (← below 3)] do
      let some root := session.state.root | throw (.wrong "no root")
      let tag := s!"credential-{life}-{round}-{command}"
      let submission ← match ← below 5 with
        | 0 => pure (miss tag s!"org.unknown.{life}.{round}.{command}" root.state)
        | 1 => pure (failure tag)
        | _ => pure (small tag)
      match ← submitted settings session submission with
      | .ok next => session := next
      | .error error => throw (.wrong s!"refused: {wrote error}")
    risk
    let some state ← dying (ran settings session (2000 + 100 * life + round) round) | return told
    safely
    let (next, answers) ← sound { session with state }.publish
    if answers.isEmpty then throw (.wrong "a run without an answer")
    session := next
    if session.state.poisoned then
      count fun seen => { seen with poisoned := seen.poisoned + 1 }
      unless (← files).all mine.contains do throw (.wrong "a failed run left a descriptor open")
      let later := small s!"credential-{life}-late"
      if let .ok _ ← submitted settings session later then
        throw (.wrong "a poisoned store took a command")
      break
    unless (← files) == mine do throw (.wrong "a run left a descriptor open, or closed the store's")
    told ← standing session
    count fun seen => { seen with commits := seen.commits + 1 }
  if (← below 2) = 0 then
    risk
    if let some _ ← dying (closed settings session) then
      unless (← files).isEmpty do throw (.wrong "a descriptor outlives the store")
    safely
  return told

/-! What is left when the power goes. -/

/-- One disk of those `CrashImage` admits: all as old as its last barrier, all as new as it was
written, or each name + each file on its own. -/
def lost (k : Kernel) : M Kernel := do
  let style ← below 4
  let mut nodes := []
  for window in k.disk.files do
    let choice ← if window.pending.isEmpty then pure 0 else match style with
      | 0 => pure 0
      | 1 => pure 1
      | _ => below 4
    let node ← match choice with
      | 0 => pure window.stable
      | 1 => pure window.pending.getLast?
      | 2 => pure window.Values[← below window.Values.length]?
      | _ => match window.pending.getLast? with
        | none => pure none
        | some shape =>
          let kept ← below (shape.bytes.length + 1)
          let size := kept + (← below (shape.bytes.length - kept + 1))
          count fun seen => { seen with torn := seen.torn + 1 }
          let bytes := shape.bytes.take kept ++ List.replicate (size - kept) 0
          pure (some { shape with bytes })
    nodes := node.toList ++ nodes
  let mut bindings := []
  for window in k.disk.directories do
    let versions := window.stable :: window.pending
    for name in (versions.flatMap fun version => version.map (·.name)).eraseDups do
      let version ← match style with
        | 0 => pure window.stable
        | 1 => pure (versions.getLast?.getD [])
        | _ => one versions
      bindings := (version.find? (·.name == name)).toList ++ bindings
  count fun seen => { seen with losses := seen.losses + 1 }
  return { FvapiSpec.StoreNative.started k.disk.parent k.disk.root k.next ⟨nodes, bindings⟩ with
    honest := k.honest }

/-- The next process: on the same machine, or after a power loss. A machine whose barrier has failed
owes nothing after that (S08). -/
def restarted (told : Told) : M Unit := do
  let walk ← get
  if told.isSome ∧ walk.loose = none ∧ walk.firm ≠ told then
    count fun seen => { seen with silent := seen.silent + 1 }
  if walk.kernel.honest ∧ (← below 4) ≠ 0 then
    let kernel ← lost walk.kernel
    let left := selector kernel
    unless left = walk.firm ∨ (walk.loose.isSome ∧ left = walk.loose) do
      throw (.wrong "the power loss left a CURRENT that no call has put there")
    modify fun walk => { walk with kernel, firm := left, loose := none }
  else
    modify fun walk => { walk with kernel := FvapiSpec.StoreNative.ended walk.kernel }

def opened [ModelOps.Host Held] [Fixtures Held] (settings : Engine.Settings) (told : Told)
    (wall : Nat) : M (Except Value (Session.SessionOf Held × Told)) := do
  let limits := { settings.limits with tailOperations := maxNumber, tailBytes := maxNumber }
  match ← started settings "open" [] limits wall with
  | .error error =>
    count fun seen => { seen with refused := seen.refused + 1 }
    return .error error
  | .ok session =>
    let now ← standing session
    count fun seen => { seen with
      opened := seen.opened + 1
      ahead := seen.ahead + if told.isSome ∧ now ≠ told then 1 else 0 }
    return .ok (session, now)

def settings (tail : Nat) (filesystem : NamespaceMode) : Engine.Settings := {
  root := ⟨"/machine", "store"⟩
  limits := {
    queueCommands := 16, queueRetainedBytes := 268435456, queueReplyBytes := 268435456
    batchCommands := 8, batchRetainedBytes := 67108864
    cursorHandles := 4, cursorBytes := 268435456, pinnedBytes := maxNumber
    replyBytes := 268435456, tailOperations := tail, tailBytes := 16777216
    cursorLifetime := 60000 }
  filesystem
  inboxEntries := 1
  inboxBytes := 1 }

def lives [ModelOps.Host Held] [Fixtures Held] (settings : Engine.Settings) : M Unit := do
  let mut told : Told := none
  if (← below 3) = 0 then risk
  let init := started settings "init" [("store_id", .str storeId), ("founder", .str founder)]
    settings.limits 1000
  if let some (.ok session) ← dying init then
    safely
    told ← lived settings 0 session (← standing session)
  for life in [1:5] do
    safely
    restarted told
    -- A failing machine first, now and then more than once.
    while (← below 3) = 0 do
      risk
      match ← dying (opened settings told (2000 + 100 * life)) with
      | none => pure ()
      | some (.error _) => pure ()
      | some (.ok (_, now)) => told := now
      safely
      restarted told
    match ← opened settings told (2000 + 100 * life) with
    | .error error =>
      if told.isSome then throw (.wrong s!"a healthy machine refuses: {wrote error}")
      return
    | .ok (session, now) => told ← lived settings life session now

def walk : M Unit := do
  let tail ← one [1, 3, 1024]
  let scant ← one [0, 0, 2, 20]
  modify fun walk => { walk with scant }
  let settings := settings tail (if (← below 2) = 0 then .renameNoReplace else .linkUnlink)
  letI := Engine.host settings
  letI := Engine.fixtures
  lives settings

/-- A machine with the trusted parent alone. -/
def bare : Kernel := FvapiSpec.StoreNative.started 0 1 1 ⟨[⟨0, 1, .directory, []⟩], []⟩

def walked (seed : Nat) (whole : Bool) : Except String Unit × Walk :=
  match (walk.run { seed := UInt64.ofNat (seed * 0x9E3779B1), kernel := bare, whole }) with
  | (.ok _, walk) => (.ok (), walk)
  | (.error .dead, walk) => (.error "died outside a run", walk)
  | (.error (.wrong what), walk) => (.error what, walk)

def Seen.plus (a b : Seen) : Seen := {
  calls := a.calls + b.calls, faults := a.faults + b.faults, commits := a.commits + b.commits
  poisoned := a.poisoned + b.poisoned, deaths := a.deaths + b.deaths, losses := a.losses + b.losses
  torn := a.torn + b.torn, opened := a.opened + b.opened, refused := a.refused + b.refused
  ahead := a.ahead + b.ahead, silent := a.silent + b.silent, short := a.short + b.short }

def run (first count : Nat) (whole : Bool) : IO UInt32 := do
  let mut seen : Seen := {}
  let mut failed := 0
  -- Some at a time: a walk that has ended keeps its machine + its log until it is read.
  for start in [0:count:256] do
    let walks := (List.range (min 256 (count - start))).map fun n =>
      (first + start + n, Task.spawn fun _ => walked (first + start + n) whole)
    for (seed, walk) in walks do
      let (result, walk) := walk.get
      seen := seen.plus walk.seen
      if whole then walk.log.reverse.forM IO.println
      if let .error what := result then
        failed := failed + 1
        IO.println s!"FAIL seed {seed}: {what}"
        unless whole do walk.log.reverse.forM fun line => IO.println s!"  {line}"
  -- So many walks go through everything: a count of 0 then says that the machine never failed so.
  let idle := (seen.all.filter fun item => count ≥ 100 && item.2 = 0).map Prod.fst
  unless idle.isEmpty do IO.println s!"FAIL nothing seen of {idle}"
  let counts := String.intercalate " " (seen.all.map fun (name, n) => s!"{name}={n}")
  IO.println s!"native-walk: seeds={first}..{first + count - 1} {counts} failed={failed}"
  return if failed = 0 ∧ idle.isEmpty then 0 else 1

end tests.store.native.Walk

open tests.store.native.Walk in
def main (args : List String) : IO UInt32 := do
  match args with
  | [seed, "log"] => match seed.toNat? with
    | some seed => run seed 1 true
    | none => return 2
  | _ => match args.mapM String.toNat? with
    | some [] => run 1 120 false
    | some [first] => run first 120 false
    | some [first, count] => run first count false
    | _ => return 2
