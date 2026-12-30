import Fvapi.Store.ActiveWork
import Fvapi.Store.Native
import Fvapi.Store.Session
import FvapiRef.Store.History

/-! E-A40 probe (contract `docs/contracts/U4A-ea40.md` § 7 T1, T3): the shipped step of the driver's
loop, started like the driver (`dev store run --backend pure|model|native --root PATH`). Before each
writer frame it prints one `active` line on stderr with the envelope's parts, values alone (nothing
of the analysis stays alive while the step runs). With FVAPI_PROBE_MADE=1 a batch or drain is
followed by a `made` line with what the writer produced (after its reply is out); that keeps the
state before the frame alive, so no peak is measured there. Without it every frame of the model
backend is followed by a `medium` line: the bytes its simulated files hold. With
FVAPI_PROBE_BARE=1 it prints nothing: the shipped loop, `refill` + `rest` alone, for
`tests/store/cost/{grade,guard}.py`. `directory N..` holds the envelope's directory shapes against
the production builder instead. -/

open Fvapi.Store Fvapi.Json

namespace ActiveProbe

variable {σ : Type}

/-- One frame's analysis: the commands it runs, their load, its envelope, its input charge A | F
(a drain: the sum its tickets hold). A drain besides: the load of its commands analyzed over the
current state, the head ticket's own envelope there, the selection a linear search makes. -/
structure Frame where
  commands : List Value
  load : ActiveWork.Load
  terms : ActiveWork.Terms
  charge : Option Nat
  /-- What the queue charges for an enqueued ticket beside its input + its command. -/
  cells : Option Nat := none
  now : Option ActiveWork.Load := none
  head : Option ActiveWork.Terms := none
  linear : Option Nat := none

/-- The largest prefix that fits, every count tried. -/
def linear (limits : Limits) (root : SealedRoot) (staged : Nat) (tickets : List PendingTicket) :
    Option Nat :=
  if 64 < tickets.length then none else
  some ((List.range tickets.length).foldl (fun best index =>
    if ActiveWork.fits limits root staged (QueueState.mk (tickets.take (index + 1)) []).load then
      index + 1 else best) (min 1 tickets.length))

/-- The tickets a drain runs. -/
def selection [DevRuntime.ModelOps.Host σ] (state : DevRuntime.StateOf σ)
    (config : DevConfig.Config) (root : SealedRoot) : List PendingTicket :=
  DevRuntime.ModelOps.Host.fitting state config
    (drainSelection config.limits root state.staged.objectCount state.queue)

/-- The driver's analysis of a writer frame with the active bound lifted (the selection apart), so a
refused frame prints its envelope too. -/
def analyze [DevRuntime.ModelOps.Host σ] (state : DevRuntime.StateOf σ) (config : DevConfig.Config)
    (root : SealedRoot) (header : Value) : Option Frame := do
  let limits := { config.limits with batchRetainedBytes := maxNumber }
  let room := maxNumber - ActiveWork.perFrame
  let staged := state.staged.objectCount
  let now := ActiveWork.terms ⟨root, limits, staged, none⟩
  let explicit (commands : List Value) : Option Frame := do
    let view := ActiveWork.auditView sha256 state.staged commands
    let load ← ActiveWork.loadsOf room root view commands
    let charge := DevBudget.chargedBytesCut sha256 maxNumber root.live.contains view
      ⟨header, []⟩ commands
    return { commands, load, terms := ← now load, charge }
  let queued (tickets : List PendingTicket) (linear : Option Nat) : Option Frame := do
    let load := (QueueState.mk tickets []).load
    let commands := tickets.map PendingTicket.command
    return { commands, load, terms := ← now load
             charge := some (tickets.map PendingTicket.retained).sum
             now := ActiveWork.loadsOf room root (ActiveWork.auditView sha256 state.staged commands)
               commands
             head := tickets.head?.bind (now ·.load), linear }
  match textAt header "op" with
  | "apply" => explicit [field header "command"]
  | "batch" => explicit (arrayAt header "commands")
  | "enqueue" =>
    let command := field header "command"
    let waiting := state.queue.waiting
    let resident := DevBudget.admissionResidentBy (!waiting.isEmpty) root.live.contains
    let view := ActiveWork.auditView sha256 state.staged
      (waiting.map PendingTicket.command ++ [command])
    let load ← ActiveWork.loadOf room state.queue.load.audit root resident view true
      state.queue.load command
    let terms ← ActiveWork.terms
      ⟨root, limits, staged, some (state.queue.load, waiting.length)⟩ load
    let charge := DevBudget.admissionBytesCut sha256 maxNumber resident view ⟨header, []⟩ command
    let ticket := PendingTicket.mk "" command 0 0 false load
    return { commands := [command], load, terms, charge
             cells := some (ticket.held - DevBudget.heldValue command) }
  | "drain" =>
    let longest := linear config.limits root staged (drainPrefix config.limits state.queue)
    queued (selection state config root) longest
  -- Every pass of a close at once: a bound of their sum.
  | "close" => queued state.queue.waiting none
  | _ => none

def member (name : String) (value : Nat) : String := s!",\"{name}\":{value}"

def list (terms : ActiveWork.Terms) : String :=
  toString [terms.load, terms.nodes, terms.due, terms.widest, terms.paths, terms.live,
    terms.rebuilt, terms.objects, terms.items]

def parts (load : ActiveWork.Load) : String :=
  toString [load.held, load.peak, load.written, load.inserts, load.rebuilds, load.objects,
    load.links, load.events, load.requests, load.answers, load.changes, load.open_, load.keyed,
    load.entries, load.postings, load.itemBytes, load.unmet, load.audit]

/-- What a byte array of `size` bytes asks for: its 24 bytes of header, whole words. Laid down here,
not read from `ActiveWork`: the envelope under test must not price what it is held against. -/
def packed (size : Nat) : Nat := (24 + size + 7) / 8 * 8

/-- What the staged objects hold that the commands' closures name + no installed object backs. -/
def owned (state : DevRuntime.StateOf σ) (root : SealedRoot) (commands : List Value) : Nat :=
  (commands.filterMap fun command =>
    (ActiveWork.reachOf ActiveWork.Reach.cost maxNumber false root.live.contains
      state.staged.observe (references command)).map fun reach =>
        packed reach.owned + packed 0 * reach.keys).sum

def writers : List String := ["apply", "batch", "enqueue", "drain", "close"]

/-- `input` = the bytes the frame's commands + the staged sources they own hold before it runs. -/
@[noinline] def measure [DevRuntime.ModelOps.Host σ] (state : DevRuntime.StateOf σ)
    (header : Value) : IO String := do
  let operation := textAt header "op"
  unless writers.contains operation do return ""
  let some config := state.config | return ""
  let some root := state.root | return ""
  let op := s!"\{\"op\":\"{operation}\""
  match analyze state config root header with
  | none => return op ++ ",\"bound\":null}"
  | some ⟨commands, load, terms, charge, cells, now, head, linear⟩ =>
    let input := (commands.map DevBudget.heldValue).sum +
      owned state root commands
    let next := (config.ids.take 2).filterMap fun
      | .candidate id => some s!"\"{id}\""
      | _ => none
    return op ++ member "k" commands.length ++ member "waiting" state.queue.waiting.length ++
      member "bound" terms.total ++ s!",\"terms\":{list terms}" ++
      ((now.map fun now => s!",\"kept\":{parts load},\"now\":{parts now}").getD "") ++
      ((head.map fun head => s!",\"head\":{list head}").getD "") ++
      s!",\"next\":{next}" ++
      ((linear.map (member "linear")).getD "") ++ member "input" input ++
      ((charge.map (member "charge")).getD "") ++ ((cells.map (member "cells")).getD "") ++
      member "written" load.written ++
      member "work" load.peak ++
      member "grown" load.objects ++ member "keys" load.reach.keys ++
      member "edges" load.reach.edges ++ member "met" load.met ++
      member "links" load.links ++ member "record" load.reach.record ++
      member "blob" load.reach.blob ++ member "attempts" load.row.attempts ++
      member "row" load.row.bytes ++ member "blocks" root.layout.authority.blocks ++
      member "staged" state.staged.objectCount ++ member "live" root.live.objects ++ "}"

/-- What the model backend's simulated files hold: the device, not the store. -/
@[noinline] def medium (state : DevRuntime.State) : IO Unit := do
  let some machine := state.model | return
  let bytes := machine.persistence.project.live.inodes.foldl (fun total node =>
    total + packed node.bytes.size) 0
  IO.eprintln s!"medium {bytes}"

/-- The commands a batch or drain runs. -/
def framed [DevRuntime.ModelOps.Host σ] (state : DevRuntime.StateOf σ) (header : Value) :
    List Value :=
  if textAt header "op" = "batch" then arrayAt header "commands" else
  match state.config, state.root with
  | some config, some root => (selection state config root).map PendingTicket.command
  | _, _ => []

/-- What the guard behind the writer walks: each command's closure over all the frame left. Keys +
edges of all of them, the largest cost of one. -/
def reached (after : DevRuntime.StateOf σ) (commands : List Value) : List Nat :=
  let reaches := commands.filterMap fun command =>
    ActiveWork.reachOf ActiveWork.Reach.cost maxNumber false (fun _ => true) after.staged.observe
      (references command)
  [(reaches.map (·.keys)).sum, (reaches.map (·.edges)).sum,
    (reaches.map ActiveWork.Reach.cost).foldl max 0]

/-- The load of a batch or drain. -/
def ran [DevRuntime.ModelOps.Host σ] (state : DevRuntime.StateOf σ) (header : Value) :
    ActiveWork.Load :=
  match state.config, state.root with
  | some config, some root =>
    if textAt header "op" = "drain" then (QueueState.mk (selection state config root) []).load
    else
      let commands := arrayAt header "commands"
      (ActiveWork.loadsOf maxNumber root (ActiveWork.auditView sha256 state.staged commands)
        commands).getD {}
  | _, _ => {}

/-- A checkpoint of each index by a command that edits it `edits` times, certified behind this
frame, beside the same one priced after it: the closest pair of costs. -/
def later [DevRuntime.ModelOps.Host σ] (before after : DevRuntime.StateOf σ) (header : Value) :
    Option (Nat × Nat) := do
  let config ← before.config
  let old ← before.root
  let new ← after.root
  guard (config.limits.tailOperations ≤ 4096)
  let load := ran before header
  let own (kind : IndexKind) (edits : Nat) : ActiveWork.Load :=
    let events := config.limits.tailOperations + 1
    match kind with
    | .entries | .entryHeads | .subject => { events, entries := edits }
    | .spec | .digest => { events, postings := edits }
    | .rows => { events, changes := edits }
    | .openMiss => { events, open_ := edits }
    | .idempotency => { events, keyed := edits }
  let price (root : SealedRoot) (ahead : Option (ActiveWork.Load × Nat)) (own : ActiveWork.Load)
      (kind : IndexKind) : Nat :=
    ((ActiveWork.dueOf ⟨root, config.limits, 0, ahead⟩ maxNumber own kind).map (·.cost)).getD 0
  let pairs := indexKinds.flatMap fun kind => [1, 3].map fun edits =>
    (price old (some (load, 1)) (own kind edits) kind +
        ActiveWork.partCost load.itemBytes, price new none (own kind edits) kind)
  pairs.foldl (fun (closest : Option (Nat × Nat)) pair => match closest with
    | none => some pair
    | some held => if pair.1 + held.2 < held.1 + pair.2 then some pair else some held) none

/-- Per kind of the records a frame added to the live set (a directory node by its stream): their
number, bytes, longest one, references. -/
@[noinline] def produced [DevRuntime.ModelOps.Host σ] (before after : DevRuntime.StateOf σ)
    (header : Value) : IO String := do
  let operation := textAt header "op"
  let commands := framed before header
  let reach := if 64 < commands.length then "" else s!",\"reached\":{reached after commands}"
  let head := s!"\{\"op\":\"{operation}\"" ++ reach
  let some old := before.root | return head ++ "}"
  let some new := after.root | return head ++ "}"
  if new.reference = old.reference then return head ++ "}"
  let mut made : List (String × Nat × Nat × Nat × Nat) := []
  for key in new.fresh do
    if before.staged.holds key then continue
    let .bytes bytes := after.staged.observe key | continue
    let .ok value := Fvapi.Json.decode bytes | continue
    let payload := field value "payload"
    let kind := textAt value "kind"
    let name := if kind = "history-node" then
      kind ++ "/" ++ textAt (field payload "stream") "name" else kind
    let edges := match kindOfName kind with
      | some kind => (payloadEdges kind payload).length
      | none => 0
    let (count, total, longest, links) := (made.lookup name).getD (0, 0, 0, 0)
    made := (name, count + 1, total + bytes.size, max longest bytes.size, links + edges) ::
      made.filter (·.1 != name)
  let kinds := made.map fun (name, count, total, longest, links) =>
    s!"\"{name}\":{[count, total, longest, links]}"
  let head := head ++ ((later before after header).map fun (kept, now) =>
    s!",\"later\":{[kept, now]}").getD ""
  return head ++ member "live" (new.live.objects - old.live.objects) ++
    member "staged" (after.staged.objectCount - before.staged.objectCount) ++
    ",\"made\":{" ++ ",".intercalate kinds ++ "}}"

/-- (nodes, children) of the nodes of `tree` that `old` does not name. -/
partial def rewritten (old : Std.HashSet String) (tree : Directory) : Nat × Nat :=
  if old.contains tree.ref.digest.hex then (0, 0) else match tree with
  | .leaf _ _ _ blocks => (1, blocks.length)
  | .branch _ _ _ _ _ children => children.foldl (fun (nodes, links) child =>
      let (more, below) := rewritten old child
      (nodes + more, links + below)) (1, children.length)

/-- The chunk directory over `blocks` chunks as the production builder makes it, then with one more
chunk, beside the shapes the envelope prices: a store has over 128 chunks of a kind only past 65,000
items. -/
def directory (blocks : Nat) : IO Bool := do
  let stream := Stream.checkpoint .rows
  let chunk (index : Nat) : Block :=
    ⟨stream, ⟨index, index, 1⟩, ⟨.indexChunk, ⟨"".pushn 'a' 64⟩, 1⟩⟩
  let .ok built := buildDirectory "founder" sha256 stream
    ((List.range blocks).map fun i => chunk (i + 1))
    | return false
  let .ok grown := appendDirectory "founder" sha256 built [chunk (blocks + 1)] | return false
  let (some old, some new) := (built.root, grown.root) | return false
  let names := (directoryObjects 0 old).foldl (fun names (_, _, ref) =>
    names.insert ref.digest.hex) ({} : Std.HashSet String)
  let made := rewritten {} old
  let again := rewritten names new
  let spine := ActiveWork.spine (blocks % 128 + 1) (blocks + 1)
  let good := made == ActiveWork.tree blocks && again.1 ≤ spine.length && again.2 ≤ spine.sum
  IO.println s!"directory {blocks}: built={made} tree={ActiveWork.tree blocks} appended={again} \
    spine={(spine.length, spine.sum)}{if good then "" else " FAIL"}"
  return good

def finish (result : Except (DevRuntime.Trap × DevRuntime.StateOf σ) (DevRuntime.StateOf σ)) :
    IO (DevRuntime.StateOf σ) := do
  match result with
  | .error (trap, _) =>
    IO.eprintln <| "probe: trap " ++ match trap with
      | .usage => "usage"
      | .capability name => name
    IO.Process.exit 70
  | .ok next => return next

/-- `last` = what is printed after a frame's reply. -/
partial def loop [DevRuntime.ModelOps.Host σ] (step : DevRuntime.Step σ)
    (last : DevRuntime.StateOf σ → IO Unit) (made bare : Bool) (input output : IO.FS.Stream)
    (state : DevRuntime.StateOf σ) : IO UInt32 := do
  match ← DevProtocol.readFrame input with
  | .error _ => IO.eprintln "probe: invalid_frame"; IO.Process.exit 2
  | .ok none => IO.Process.exit 0
  | .ok (some frame) =>
    let operation := textAt frame.header "op"
    -- The probe's own frames, unanswered: a pure history outlives one configured id tape; between
    -- two turns the engine holds the live closure alone, the driver every object it ever stored.
    if operation = "rest" then
      return ← loop step last made bare input output ({ state } : Session.SessionOf σ).rest.state
    if operation = "refill" then
      let tape (name : String) :=
        (arrayAt frame.header name).filterMap (·.asStr?.map Entropy.candidate)
      let cursors := tape "cursors"
      let config := state.config.map fun config => { config with
        ids := tape "ids", cursors := if cursors.isEmpty then config.cursors else cursors }
      return ← loop step last made bare input output { state with config }
    if bare then
      return ← loop step last made bare input output (← finish (← step output state frame))
    let line ← measure state frame.header
    unless line.isEmpty do IO.eprintln s!"active {line}"
    if made && ["batch", "drain"].contains operation then
      let next ← finish (← step output state frame)
      IO.eprintln s!"made {← produced state next frame.header}"
      loop step last made bare input output next
    else
      let next ← finish (← step output state frame)
      unless made do last next
      loop step last made bare input output next

end ActiveProbe

def main (args : List String) : IO UInt32 := do
  if let "directory" :: sizes := args then
    let results ← sizes.mapM fun size => ActiveProbe.directory (size.toNat?.getD 0)
    return if !results.isEmpty && results.all id then 0 else 1
  let backend : Option DevRuntime.Backend := match args with
    | ["dev", "store", "run", "--backend", "pure"] => some .pure
    | ["dev", "store", "run", "--backend", "model"] => some .model
    | ["dev", "store", "run", "--backend", "native", "--root", root] =>
      (Fvapi.Sys.Files.RootPath.ofString? root).map .native
    | _ => none
  let some backend := backend | do
    IO.eprintln "usage: fvapi-store-active-probe dev store run --backend pure|model|native --root \
      PATH | directory N.."
    return 2
  let made := (← IO.getEnv "FVAPI_PROBE_MADE") == some "1"
  let bare := (← IO.getEnv "FVAPI_PROBE_BARE") == some "1"
  let (input, output) := (← IO.getStdin, ← IO.getStdout)
  match backend with
  | .native root =>
    let some setting ← DevRuntime.Native.Setting.read root | return 2
    letI := DevRuntime.Native.host setting
    ActiveProbe.loop (DevRuntime.Native.serve root (← DevRuntime.Native.system)) (fun _ => pure ())
      made bare input output {}
  | backend =>
    ActiveProbe.loop (DevRuntime.serve backend DevTransfer.pageItems) ActiveProbe.medium made bare
      input output ({} : DevRuntime.State)
