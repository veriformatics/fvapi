import Fvapi.Json.Emit
import Fvapi.Store.DevRender
import Fvapi.Store.ObserveBuild
import Fvapi.Store.ObserveEmit
import Fvapi.Store.ObservePages
import Std.Data.TreeMap.Iterator
import Std.Data.Iterators.Producers.Array

/-! The inline observation replies (observe, stopped), written from the frozen machine: no
observation value, no print of one, no attachment copy. `Inline.frame` = the reply's bytes on
demand, those of `Inline.denote`'s frame (`FvapiProof.Store.N26Inline`: `frame_size`,
`inlineBytes_eq`, `write_inline`). Held beside the machine: one index entry + one digest per
distinct body (at most 1,024, `ObserveSize.fitsOf`) and the iterators' cursors. -/

namespace Fvapi.Store.ObserveReply

open Fvapi.Json ModelIO

/-- A keyed table's entries, in key order, then each key's own order. -/
def rows {κ β : Type} {cmp : κ → κ → Ordering} (f : κ → β → Items)
    (m : Std.TreeMap κ (List (β × Nat)) cmp) : Items :=
  .iter (fun kv => .list (fun e => f kv.1 e.1) kv.2) m.iter

/-- Elements `[1024 i, 1024 (i + 1))` of a history, oldest first. -/
def batch {α : Type} (h : Hist α) (i : Nat) : List α :=
  ObservePages.histSlice h (min (i * 1024) h.size) (min ((i + 1) * 1024) h.size)

/-- The numbers of a history's batches. -/
def batches {α : Type} (h : Hist α) : List Nat := List.range (h.size / 1024 + 1)

/-- A history oldest first. Its spine runs newest first, so each batch is a fresh walk: a reversed
copy of the whole would grow with the reply. -/
def history {α : Type} (f : α → Items) (h : Hist α) : Items :=
  .list (fun i => .list f (batch h i)) (batches h)

/-- The distinct bodies in first-use order, borrowed, each with its `blobs` entry (one digest per
body) + the exact-byte index body → id. -/
structure Bodies where
  list : Array (ObserveEmit.Sourced × Value) := #[]
  index : Std.HashMap Bytes String := {}

namespace Bodies

def add (b : Bodies) (inode : Inode) : Bodies :=
  if b.index.contains inode.bytes then b
  else
    let body : ObserveEmit.Sourced := ⟨b.list.size + 1, ⟨inode.bytes, 0⟩, inode.bytes.size⟩
    ⟨b.list.push (body, ObserveEmit.metaOf body), b.index.insert inode.bytes body.id⟩

/-- A file window's bodies: its stable image, then its pending images oldest first. -/
def slot (b : Bodies) (slot : ModelTables.FileSlot) : Bodies :=
  (batches slot.pending).foldl (fun b i => (batch slot.pending i).foldl add b)
    (match slot.stable with
    | none => b
    | some inode => b.add inode)

/-- The bodies in `ObserveBuild`'s order: the live inodes, then the file windows. -/
def of (t : ModelTables.Core) : Bodies :=
  t.files.foldl (fun b _ slots => slots.foldl (fun b e => b.slot e.1) b)
    (t.inodes.foldl (fun b _ entries => entries.foldl (fun b e => b.add e.1) b) {})

def image (b : Bodies) (inode : Inode) : Value :=
  .object [("inode", .int inode.id), ("device", .int inode.device),
    ("type", .str (ModelObserve.kindName inode.kind)),
    ("data", .str (b.index.getD inode.bytes ""))]

/-- The `blobs` list (also the observation's `attachments`). -/
def entries (b : Bodies) : Emit := .array (.iter (fun e => .one (.val e.2)) b.list.iter)

end Bodies

def bindings (parent : Nat) (names : ModelTables.NameMap) : Items :=
  rows (fun name inode => .one (.val (ModelObserve.bindingValue ⟨parent, name, inode⟩))) names

def fileWindow (b : Bodies) (inode : Nat) (slot : ModelTables.FileSlot) : Emit :=
  .object ([("inode", .val (.int inode)),
      ("pending", .array (history (fun i => .one (.val (b.image i))) slot.pending))] ++
    match slot.stable with
    | none => []
    | some i => [("stable", .val (b.image i))])

def directoryWindow (directory : Nat) (slot : ModelTables.DirSlot) : Emit :=
  .object [("directory", .val (.int directory)),
    ("stable", .array (bindings directory slot.stable)),
    ("pending", .array (history (fun names => .one (.array (bindings directory names)))
      slot.pending))]

/-- The observation (`ObserveBuild.build`'s value). -/
def observation (machine : Machine) (b : Bodies) : Emit :=
  let t := machine.persistence.core
  .object [("sequence", .val (.int machine.sequence)),
    ("counts", .val (.arr ((ModelObserve.sortCounts machine.counts).map ModelObserve.countValue))),
    ("events", .array (.iter (fun event => .one (.val event)) machine.events.iter)),
    ("model", .object [("root", .val (.int t.root)), ("parent", .val (.int t.parent)),
      ("lock", .val (.int t.lock)),
      ("live", .object [
        ("inodes", .array (rows (fun _ inode => .one (.val (b.image inode))) t.inodes)),
        ("bindings", .array (.iter (fun kv => bindings kv.1 kv.2) t.names.iter))]),
      ("files", .array (rows (fun inode slot => .one (fileWindow b inode slot)) t.files)),
      ("directories", .array (rows (fun directory slot => .one (directoryWindow directory slot))
        t.directories)),
      ("selector", .val (ObserveBuild.selector t))]),
    ("attachments", b.entries)]

/-- A paused operation's `pending` object: its first member, its accepted tickets, its others. -/
def pendingObject (core : List (String × Value)) (accepted : List String) : Value :=
  match core with
  | op :: rest => .object (op :: ("accepted", .arr (accepted.map Value.str)) :: rest)
  | [] => .object []

/-- The stopped metadata object around its pending value. -/
def stoppedValue (stopId : Nat) (point : PausePoint) (metadata : Value) : Value :=
  Value.object [("stop_id", .int stopId), ("hook", .str point.hook), ("role", .str point.role),
    ("occurrence", .int point.occurrence), ("pending", metadata)]

/-- What a stopped reply says beside the observation: members of bounded size + the borrowed
accepted tickets. -/
structure Stop where
  op : String
  id : Nat
  point : PausePoint
  core : List (String × Value)
  accepted : List String

/-- The stopped reply's header around its observation. -/
def Stop.header (stop : Stop) (acknowledged : Hist Acknowledgment) (observation : Value) : Value :=
  Value.object [("op", .str stop.op), ("decision", .str "pending"),
    ("stopped", stoppedValue stop.id stop.point (pendingObject stop.core stop.accepted)),
    ("observation", observation),
    ("acknowledged", .arr (acknowledged.map fun ack => .str ack.ticket))]

def tickets (values : List String) : Items := .list (fun id => .one (.val (.str id))) values

def Stop.pending (stop : Stop) : Emit :=
  match stop.core with
  | op :: rest => .object ((op.1, .val op.2) :: ("accepted", .array (tickets stop.accepted)) ::
      rest.map fun m => (m.1, .val m.2))
  | [] => .object []

/-- An inline observation reply: a machine whose observation fits + the stop it reports, if any. -/
structure Inline where
  machine : Machine
  fits : ObserveSize.fitsCut machine = true
  stop : Option Stop

/-- The frozen reply it stands for: header + attachments. -/
def Inline.denote (r : Inline) : Value × List DevProtocol.Attachment :=
  match ObserveBuild.build r.machine with
  | .error _ => (.null, [])
  | .ok (observation, attachments) =>
    (match r.stop with
    | none => DevRender.ok "observe" observation
    | some stop => stop.header r.machine.acknowledged observation, attachments)

/-- The completed header: the reply's members + `blobs`. -/
def Inline.header (r : Inline) (b : Bodies) : Emit :=
  .object (("blobs", b.entries) :: match r.stop with
    | none => [("op", .val (.str "observe")), ("decision", .val (.str "ok")),
        ("result", observation r.machine b)]
    | some stop => [("op", .val (.str stop.op)), ("decision", .val (.str "pending")),
        ("stopped", .object [("stop_id", .val (.int stop.id)),
          ("hook", .val (.str stop.point.hook)), ("role", .val (.str stop.point.role)),
          ("occurrence", .val (.int stop.point.occurrence)), ("pending", stop.pending)]),
        ("observation", observation r.machine b),
        ("acknowledged", .array (history (fun ack => .one (.val (.str ack.ticket)))
          r.machine.acknowledged))])

/-- Each attachment's line, then its bytes from the borrowed list. -/
def attachments : List (ObserveEmit.Sourced × Value) → Blocks
  | [] => .done
  | (body, _) :: rest => .bytes (ObserveEmit.line body) fun _ =>
      .slice body.bytes.source body.bytes.start body.length fun _ => attachments rest

/-- The reply's frame: its header's size (counted by a first pass over the same producer) + its
bytes. -/
def Inline.frame (r : Inline) : Nat × Blocks :=
  let b := Bodies.of r.machine.persistence.core
  let size := (r.header b fun _ => .done).size 0
  (size, .bytes (s!"{size}\n").toUTF8 fun _ => r.header b fun _ =>
    .bytes (s!"{b.list.size}\n").toUTF8 fun _ => attachments b.list.toList)

/-- The answer to a request: a built header + attachments, or an inline observation. -/
inductive Reply where
  | value (header : Value) (attachments : List DevProtocol.Attachment)
  | inline (reply : Inline)

def Reply.denote : Reply → Value × List DevProtocol.Attachment
  | .value header attachments => (header, attachments)
  | .inline reply => reply.denote

def Reply.write (output : IO.FS.Stream) : Reply → IO Unit
  | .value header attachments => DevProtocol.writeFrameStreamed output header attachments
  | .inline reply => do
    let (size, blocks) := reply.frame
    if 16777216 < size then throw (IO.userError "store: response_header_limit")
    blocks.write output DevProtocol.blockBytes (ByteArray.emptyWithCapacity DevProtocol.blockBytes)
    output.flush

/-- The complete inline observe header's printed size, from the observation's tally. -/
def observeSize (tally : Nat × ObserveSize.Count) : Nat :=
  ObserveSize.objSize (ObserveSize.memberSize "op" (strSize "observe") +
    ObserveSize.memberSize "decision" (strSize "ok") + ObserveSize.memberSize "result" tally.1 +
    ObserveSize.memberSize "blobs" (ObserveSize.arrSize tally.2.metadata tally.2.distinct)) 4

/-- The inline observe reply; `none` = the paged alternative: the observation passes its selection
limits, or its complete header the frame's 16 MiB (E-A57 §1: an oversized header is never
emitted). -/
def observe (machine : Machine) : Option Inline :=
  let tally := ObserveSize.tallyCut machine
  if fits : ObserveSize.fitsOf machine.byteLimit tally = true then
    if observeSize tally ≤ DevTransfer.pageBytes then some ⟨machine, fits, none⟩ else none
  else none

end Fvapi.Store.ObserveReply
