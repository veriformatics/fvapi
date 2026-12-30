import Fvapi.Json.Size
import Fvapi.Store.A3Overlay
import Fvapi.Store.DevBudget
import Fvapi.Store.DevCommand
import Std.Data.HashMap

/-! E-A40 active-work envelope (contract `docs/contracts/U4A-ea40.md`): an upper bound on the
native bytes one writer frame allocates, computed before the writer runs. Unit = requested bytes in
the 64-bit Lean 4.35.0 layout (a list cell or pair 24, a map node 48, a stored byte 1). No
coefficient reads a limit. The bound follows the writer's own work: per command its input,
its new records, map paths, index edits and closure walk; per frame the rewritten directory nodes,
the generation, the live set's copied paths and the index checkpoints that become due. Every
`none` = parts of the bound already exceed what is left of the limit, or a ticket names a record
that has no bytes. -/
namespace Fvapi.Store.Cost

/-- Height bound of a balanced tree of `n` nodes (δ = 3: `4^(h−1) ≤ 3^(h−1)·n`,
`FvapiProof/Store/TreeHeight.lean`). -/
def heightBound (n : Nat) : Nat := 5 * (Nat.log2 n / 2 + 1)

end Fvapi.Store.Cost

namespace Fvapi.Store.ActiveWork

open Fvapi.Json

/-! ## Coefficients -/

/-- One byte of a stored, written or staged object: packed, in an array of its own size. -/
def perByte : Nat := 1
/-- One byte of the longest text while the program builds it: the value that it prints (a list cell
and a number over two bytes at the most), its buffer (three times the text while it grows). -/
def perBuilt : Nat := 24
/-- One list cell: an index item; a character of a text that a check takes apart. -/
def perCell : Nat := 24
/-- One map node. -/
def perNode : Nat := 48
/-- One written object besides its text: array, address, cache entry, live entry, file job, path. -/
def perObject : Nat := 2048
/-- One reference in a written directory node: decoded, listed as a live edge, counted again. -/
def perReference : Nat := 384
/-- One key of a closure: once while the walks run (key, cache entry, shade, read lists), once to
the end of the frame (the guard's key lists, the live set's entry). -/
def perKey : Nat := 512
/-- One reference occurrence in a closure, likewise (decoded reference, task; ownership witness,
live edge). -/
def perEdge : Nat := 256
/-- Printed bytes of the shortest canonical reference: bounds the references of a record that does
not decode. -/
def shortestReference : Nat := 84
/-- One byte of the largest record or document handled at once: decoded (a number, a list cell and a
slot of a growing array over two bytes; members out of order: sorted), printed again to compare. -/
def perScratch : Nat := 48
/-- One byte of an object whose text is mostly long strings (a reply, a decoded payload). -/
def perPlainByte : Nat := 16
/-- One byte of the largest blob: a file found in its place is read, the blob's rest kept. -/
def perBlobByte : Nat := 2
/-- The longest text field, in bytes: a field's check takes it apart, one list cell a character. -/
def longestText : Nat := 65536
/-- One command besides its counted work: decision, outcome, state suffix cells. -/
def perCommand : Nat := 8192
/-- One frame: dispatch, configuration, summary, publication scalars, one own audit of 8,192 bytes
while it is built (the analysis may do so before any closure is charged). -/
def perFrame : Nat := 16384 + 8192 * perBuilt
/-- Map insertions of one command: objects + logical bindings, generations, rows, positions,
points, basis, in both overlays and the seal. -/
def commandInserts : Nat := 64
/-- The maps a frame copies paths in, twice each. -/
def frameMaps : Nat := 24
/-- Directory nodes one operation can add for good: one a level of each of the four streams. -/
def newNodes : Nat := 4 * 8
/-- Printed bytes, at full number widths, of a record without its caller's text; an answer's whole
basis lies here: its command may leave its position to the store (E-A80b). -/
def skeleton : Nat := 640
/-- Printed bytes of the longest authority event: a 128-byte caller, an admission's four references,
every number at full width. -/
def eventBytes : Nat := 832
/-- No 47-bit address space holds more nodes of `perNode` bytes: a map's size at any later time. -/
def mostObjects : Nat := 2 ^ 42 - 1

/-! ## Reach: the closure walk (R1's arena) -/

/-- What a walk over present objects reads. `edges` = reference occurrences + one per record; a
record that fails has at most one per `shortestReference` bytes. `record` / `blob` = the longest
one, `document` = the
largest sum of a profile's three decoded blobs, `owned` = bytes no installed object backs,
`absent` = a reference to a record without bytes was met. -/
structure Reach where
  keys : Nat := 0
  edges : Nat := 0
  record : Nat := 0
  blob : Nat := 0
  document : Nat := 0
  owned : Nat := 0
  absent : Bool := false
  deriving Repr, Inhabited

def Reach.add (a b : Reach) : Reach :=
  ⟨a.keys + b.keys, a.edges + b.edges, max a.record b.record, max a.blob b.blob,
    max a.document b.document, a.owned + b.owned, a.absent || b.absent⟩

def Reach.max (a b : Reach) : Reach :=
  ⟨Nat.max a.keys b.keys, Nat.max a.edges b.edges, Nat.max a.record b.record,
    Nat.max a.blob b.blob, Nat.max a.document b.document, Nat.max a.owned b.owned,
    a.absent || b.absent⟩

/-- Charged while one command runs: the walks' own state + their largest objects. The check of a
document splits a text at its colons: a cell + an empty string of 33 bytes for each. -/
def Reach.cost (r : Reach) : Nat :=
  perKey * r.keys + perEdge * r.edges + perScratch * (r.record + r.document) +
    perCell * Nat.min r.document longestText + perBlobByte * r.blob

/-- Charged to the end of the frame for a command's own closure: its input bytes, keys, edges. -/
def Reach.kept (r : Reach) : Nat := perByte * r.owned + perKey * r.keys + perEdge * r.edges

/-- The three blobs a profile's identity check decodes at once. -/
def documentBytes (kind : Kind) (payload : Value) : Nat :=
  if kind = .verificationProfile then
    let bytes (typed : Value) := numberAt (field typed "blob") "bytes"
    bytes (field payload "profile") + bytes (field payload "execution") +
      bytes (field (field payload "comparator") "targets")
  else 0

/-- Each key's charged length; 0 = counted without a usable object (a later reference to it may
find one). -/
abbrev Seen := Std.HashMap ObjectKey Nat

/-- A key met, nothing charged for it yet. Asked only where the walk goes on with it: made beside a
`seen` that is still in use, it copies the whole table. -/
def Seen.met (seen : Seen) (key : ObjectKey) (charged : Option Nat) : Seen :=
  if charged.isSome then seen else seen.insert key 0

/-- One root's closure, every key once. An absent object does not end the root: another command of
the batch can supply it, whatever kind the reference claims. `future` = a later stage can as well: a
blob then costs its asserted length, a record has no bound (E-A54 (3)). A mismatched or malformed
object ends the root, as it ends the writer's walk; its key counts all the same, and a record's
stored bytes + the references they can hold: the guards decode whatever a key holds. `cost` is held
to `room` before each decode. -/
def walk (cost : Reach → Nat) (room : Nat) (future : Bool) (resident : ObjectKey → Bool)
    (view : ObjectObservations) (fuel : Nat) (tasks : List ObjectRef) (seen : Seen)
    (reach : Reach) : Option (Seen × Reach) :=
  match tasks with
  | [] => some (seen, reach)
  | reference :: rest =>
    if ¬ reference.Valid then some (seen, reach)
    else
      let key := objectKey reference
      let size := reference.bytes
      let charged := seen[key]?
      if charged.any (size ≤ ·) then walk cost room future resident view fuel rest seen reach
      else match fuel with
      | 0 => none
      | fuel + 1 =>
        let reach := if charged.isSome then reach else { reach with keys := reach.keys + 1 }
        let owned (length : Nat) := if resident key then 0 else length - charged.getD 0
        match reference with
        | .blob _ =>
          let length : Option Nat := match view key with
            | .bytes bytes => if bytes.size = size then some size else none
            | .missing => some (if future then size else 0)
            | _ => none
          match length with
          | none => some (seen.met key charged, reach)
          | some length =>
            let reach := { reach with
              blob := Nat.max reach.blob length
              owned := reach.owned + owned length }
            if room < cost reach then none
            else walk cost room future resident view fuel rest (seen.insert key length) reach
        | .record record =>
          match view key with
          | .missing =>
            if future then none
            else walk cost room future resident view fuel rest (seen.met key charged)
              { reach with absent := true }
          | .bytes bytes =>
            let length := bytes.size
            let reach := { reach with
              record := Nat.max reach.record length
              owned := reach.owned + owned length }
            let ended := { reach with edges := reach.edges + length / shortestReference + 1 }
            if room < cost reach then none
            else if length ≠ size then some (seen.met key charged, ended)
            else match decodeRecord record.kind bytes with
            | .error _ => some (seen.met key charged, ended)
            | .ok payload =>
              let edges := payloadEdges record.kind payload
              let reach := { reach with
                edges := reach.edges + edges.length + 1
                document := Nat.max reach.document (documentBytes record.kind payload) }
              if room < cost reach then none
              else walk cost room future resident view fuel (edges ++ rest) (seen.insert key size)
                reach
          | _ => some (seen.met key charged, reach)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- Every root in turn over one set of seen keys. -/
def reachOf (cost : Reach → Nat) (room : Nat) (future : Bool) (resident : ObjectKey → Bool)
    (view : ObjectObservations) (roots : List ObjectRef) : Option Reach :=
  (roots.foldlM (fun (seen, reach) root =>
    walk cost room future resident view addressKeyBudget [root] seen reach)
      (({} : Seen), ({} : Reach))).map Prod.snd

/-! ## Loads -/

/-- What a command can read and extend of one row: attempt events, the revision's bytes at full
number widths, those of its resolved statement (an update keeps it and replaces the other text),
its closure. -/
structure RowFacts where
  attempts : Nat := 0
  bytes : Nat := 0
  statement : Nat := 0
  reach : Reach := {}
  deriving Repr, Inhabited

def RowFacts.max (a b : RowFacts) : RowFacts :=
  ⟨Nat.max a.attempts b.attempts, Nat.max a.bytes b.bytes, Nat.max a.statement b.statement,
    a.reach.max b.reach⟩

/-- One command's work, or the sum over a run of commands. -/
structure Load where
  /-- Bytes that stay to the end of the frame, its new records apart. -/
  held : Nat := 0
  /-- Bytes that live while one command runs. -/
  peak : Nat := 0
  /-- Printed bytes of the records it adds, attempt directories included (they stay too). -/
  written : Nat := 0
  /-- Insertions into the store's maps; index-part rebuilds (an overlay and the seal rebuild
  separately). -/
  inserts : Nat := 0
  rebuilds : Nat := 0
  /-- Objects the store's maps and the live set can grow by; live entries added or counted. -/
  objects : Nat := 0
  links : Nat := 0
  /-- New items of the four layout streams (a `changes` item = one row edit). -/
  events : Nat := 0
  requests : Nat := 0
  answers : Nat := 0
  changes : Nat := 0
  /-- Index edits by kind: open misses, idempotency keys, entries, target postings; the printed
  bytes of every edited item. -/
  open_ : Nat := 0
  keyed : Nat := 0
  entries : Nat := 0
  postings : Nat := 0
  itemBytes : Nat := 0
  /-- What a record they add can reach once they have run: their closures, records and rows. -/
  reach : Reach := {}
  /-- Commands with a reference another command of the batch may supply. -/
  unmet : Nat := 0
  /-- The largest own audit one of them names: encoded whenever a walk looks its key up. -/
  audit : Nat := 0
  /-- The row a later command can find instead of the stored one. -/
  row : RowFacts := {}
  deriving Repr, Inhabited

def Load.add (a b : Load) : Load where
  held := a.held + b.held
  peak := Nat.max a.peak b.peak
  written := a.written + b.written
  inserts := a.inserts + b.inserts
  rebuilds := a.rebuilds + b.rebuilds
  objects := a.objects + b.objects
  links := a.links + b.links
  events := a.events + b.events
  requests := a.requests + b.requests
  answers := a.answers + b.answers
  changes := a.changes + b.changes
  open_ := a.open_ + b.open_
  keyed := a.keyed + b.keyed
  entries := a.entries + b.entries
  postings := a.postings + b.postings
  itemBytes := a.itemBytes + b.itemBytes
  reach := a.reach.add b.reach
  unmet := a.unmet + b.unmet
  audit := Nat.max a.audit b.audit
  row := a.row.max b.row

/-- What references without bytes yet add. The guard behind the writer walks every command again
over all that the batch left, in any order, and holds their key lists at once. -/
def Load.met (load : Load) : Nat :=
  if load.unmet = 0 then 0 else load.unmet * load.reach.kept + load.reach.cost

/-- What stays of a load to the end of the frame. -/
def Load.kept (load : Load) : Nat := load.held + perByte * load.written + load.met

/-- The edits a load makes to one index. -/
def Load.edits (load : Load) : IndexKind → Nat
  | .entries | .entryHeads | .subject => load.entries
  | .spec | .digest => load.postings
  | .rows => load.changes
  | .openMiss => load.open_
  | .idempotency => load.keyed

/-- Printed bytes of one directory child whose counters have `digits` digits. -/
def childBytes (digits : Nat) : Nat := 168 + 4 * digits

/-- `children` directory children in `nodes` written nodes. -/
def nodeCost (nodes children digits : Nat) : Nat :=
  children * (perByte * childBytes digits + perReference) +
    nodes * (perByte * skeleton + perObject)

/-- The children counts of the nodes one append rewrites: `leaf` in the last leaf, above it at most
every node of the level below. -/
def spine (leaf blocks : Nat) : List Nat := leaf :: above 7 ((blocks + 127) / 128)
where
  above : Nat → Nat → List Nat
    | 0, _ => []
    | fuel + 1, nodes => if nodes ≤ 1 then [] else
        Nat.min 128 nodes :: above fuel ((nodes + 127) / 128)

/-- A whole directory over `blocks` blocks: its nodes, their children. -/
def tree (blocks : Nat) : Nat × Nat := go 8 blocks
where
  go : Nat → Nat → Nat × Nat
    | 0, _ => (0, 0)
    | fuel + 1, children =>
      let nodes := (children + 127) / 128
      if nodes ≤ 1 then (nodes, children) else
        let (upper, links) := go fuel nodes
        (nodes + upper, children + links)

/-- A stored row's facts now; a replay reads the revision alone. -/
def rowNow (room : Nat) (root : SealedRoot) (view : ObjectObservations) (closure : Bool)
    (row : Row) : Option RowFacts :=
  let reference := root.data.address (.row row.caller row.id row.revision)
  let bytes := reference.bytes + 192
  if closure then
    (reachOf Reach.cost room false (fun _ => true) view [.record reference]).map fun reach =>
      { attempts := row.attempts.length, bytes, reach
        statement := (row.resolved.map fun resolved => printSize (.str resolved.statement)).getD 0 }
  else some { bytes }

/-- The row a command reads: named by an update or an admission, coalesced by a miss, replayed by a
keyed request. -/
def rowRead (root : SealedRoot) (command : Value) : Option Row :=
  let overlay := A3Overlay.ofRoot root
  let caller := textAt (field (field command "context") "actor") "caller_id"
  match textAt command "type" with
  | "lookup-miss" => coalescingRowA3 overlay caller (DevCommand.keys (field command "keys"))
  | "row-update" => latestRowA3 overlay caller (textAt command "row")
  | "admit" => latestRowA3 overlay caller (textAt (field command "row") "id")
  | "request" =>
    ((DevCommand.optionalString command "idempotency_key").bind
      (idempotentOriginA2 overlay caller)).bind fun origin => latestRowA3 overlay caller origin.id
  | _ => none

/-- How a command type uses rows; a keyed request whose origin exists replays it for good. -/
inductive RowUse where
  | none | creates | keyed | replays | coalesces | revises
  deriving BEq

def rowUse (command : Value) (row : Option Row) : RowUse :=
  match textAt command "type" with
  | "request" => if ¬ present command "idempotency_key" then .creates else
      if row.isSome then .replays else .keyed
  | "lookup-miss" => .coalesces
  | "row-update" => .revises
  | "admit" => if present command "row" then .revises else .none
  | _ => .none

/-- What encoding the audit a command names as its own takes. -/
def auditCost (command : Value) : Nat :=
  if (DevCommand.claimedAudit command).isNone then 0 else
    perBuilt * (skeleton + printSize (field (field command "context") "actor"))

/-- One command's load over the state it is analyzed at; `ahead` = the sum of the commands before it
in its batch or queue, `future` = more objects can be staged before it runs, `room` = the bytes
left for it. A walk can meet the key of any audit the commands of `view` name and has it encoded
then ⇒ room for the largest (`audits`) is set aside first; the command's own lies in its base. -/
def loadOf (room audits : Nat) (root : SealedRoot) (resident : ObjectKey → Bool)
    (view : ObjectObservations) (future : Bool) (ahead : Load) (command : Value) :
    Option Load := do
  let kind := textAt command "type"
  let input := 2 * DevBudget.heldValue command
  if kind = "noop" then return { held := input + 1024 }
  let flag (test : Bool) : Nat := if test then 1 else 0
  let text := printSize command
  let actor := printSize (field (field command "context") "actor")
  let plain := skeleton + actor
  -- Audit, event, stream items, origin + first revision or answer; a new miss has all of them.
  let records := 4 * skeleton + 2 * actor + text + if kind = "lookup-miss" then plain + text else 0
  -- The outcome repeats a request's text through its row alone.
  let answered := 2 * skeleton + if kind = "request" then 0 else text
  let fixed := input + perCommand + perPlainByte * answered
  let base := fixed + perByte * records
  let reserved := Nat.max base audits
  guard (reserved ≤ room)
  let roots := references command
  let own ← reachOf (fun reach => reach.kept + reach.cost) (room - reserved) future resident view
    roots
  -- The payloads the parsed command holds.
  let loaded := (roots.map fun
    | .record reference => Nat.min reference.bytes own.record
    | .blob _ => 0).sum
  let found := rowRead root command
  let use := rowUse command found
  let revises := use == .coalesces || use == .revises
  let creates := use == .creates || use == .keyed || use == .coalesces
  -- Its closure adds its keys + edges to the command's own; the longest objects count once.
  let left := room - (reserved + own.kept + perKey * own.keys + perEdge * own.edges)
  let now ← match found with
    | none => pure ({} : RowFacts)
    | some row => rowNow left root view revises row
  let row : RowFacts := match use with
    | .none | .creates => {}
    -- A new row's bytes at least: equal requests in a queue get equal bounds.
    | .keyed | .replays => { bytes := Nat.max plain (Nat.max now.bytes ahead.row.bytes) }
    | _ => now.max ahead.row
  let resolves := present command "resolved"
  let statement := if resolves then Nat.max row.statement text else row.statement
  let revised := match use with
    | .coalesces => row.bytes | .revises => statement + text + plain + skeleton | _ => 0
  let attempt := flag (present command "attempt")
  let children := attempt * (row.attempts + 1)
  let leaf := Nat.min 128 children
  -- An attempt event's fact, segment and directory nodes.
  let trail := 3 * attempt + children / 125
  let nodes := if attempt = 0 then [] else spine leaf children
  let created : Reach := {
    keys := 8 + trail
    edges := 32 + leaf
    record := plain + Nat.max text (Nat.max revised (leaf * childBytes 16)) }
  let targets := if kind = "admit" then
      Nat.min 256 (numberAt (field command "entry") "bytes" / 128 + 1) else 0
  let admits := flag (kind == "admit")
  let changes := flag (revises || creates)
  let opened := flag revises
  let keyed := flag (use == .keyed)
  let edits := changes + opened + keyed + 3 * admits + 2 * targets
  let born : RowFacts := { bytes := plain, reach := own.add created }
  return {
    held := fixed + own.kept + created.kept + perPlainByte * (loaded + row.bytes) +
      perReference * nodes.sum
    written := records + revised + 2 * attempt * plain + childBytes 16 * nodes.sum +
      skeleton * nodes.length
    peak :=
      -- The new records' text is written, then decoded + checked.
      ((own.add row.reach).add { created with record := plain }).cost +
        perPlainByte * (text + revised + leaf * childBytes 16) +
        perCell * Nat.min (text + revised) longestText
    inserts := commandInserts + trail
    -- The seal applies every edit once; the two overlays the open-miss, key and entry-head ones.
    rebuilds := edits + 2 * (opened + keyed + admits)
    objects := own.keys + created.keys
    links := 3 * own.keys + 2 * created.keys + created.edges
    events := 1
    requests := flag (kind != "issue-reference" && kind != "provision")
    answers := flag (kind == "lookup-hit" || kind == "lookup-miss" || kind == "check-answer")
    changes
    open_ := opened
    keyed
    entries := admits
    postings := targets
    itemBytes := (changes + opened + keyed) * (plain + Nat.min text 1400) +
      (3 * admits + 2 * targets) * skeleton
    -- Without `ahead`'s: the sum over the commands holds each contribution once.
    reach := { own.add (created.add now.reach) with owned := 0, absent := false }
    unmet := flag own.absent
    audit := auditCost command
    row := match use with
      | .none | .replays => {}
      | .creates | .keyed => born
      | .coalesces => row.max born
      | .revises => { attempts := row.attempts + attempt, bytes := revised, statement
                      reach := row.reach.add
                        (if resolves then own.add created
                          else { created with keys := 2 + trail, edges := 8 }) } }

/-! ## Envelope -/

/-- `ahead = none`: the exact current state (an explicit batch, a drain's prefix). `some (load,
waiting)`: any state the `waiting` predecessors can leave (E-A34), rounded up so equal tickets get
equal bounds. `staged` = the staged objects now: they bound the maps' heights, and later stage
operations may add any number, so a certificate takes the height of any map that fits in memory. -/
structure Basis where
  root : SealedRoot
  limits : Limits
  staged : Nat
  ahead : Option (Load × Nat) := none

/-- What the commands before a certified ticket can add; an exact basis has none. -/
def Basis.before (basis : Basis) : Load := (basis.ahead.map Prod.fst).getD {}

private def digitsOf (n : Nat) : Nat := (Nat.toDigits 10 n).length

/-- A power of two ≥ `n`, at least 32,768: a queue twice as large as the first ticket's own bound
stays below it ⇒ equal tickets in it are refused by the queue's bound (C20), never by this. -/
def ceiling (n : Nat) : Nat := if n ≤ 32768 then 32768 else 2 ^ (Nat.log2 (n - 1) + 1)

/-- One stream's rewritten nodes + its segment: (cost, largest node's bytes, references). A stream
not written in this lineage is encoded whole, one node at a time. -/
def streamCost (basis : Basis) (head : Head) (cold : Bool) (before own : Nat) :
    Nat × Nat × Nat :=
  if own = 0 then (0, 0, 0) else
  let blocks := head.blocks + before + 1
  let count := head.count + before + own
  let digits := match basis.ahead with
    | none => digitsOf count
    | some _ => Nat.max 8 (digitsOf count + 1)
  let leaf := match basis.ahead with
    | none => if cold ∧ 128 < blocks then 128 else (blocks - 1) % 128 + 1
    | some _ => 128
  let nodes := spine leaf blocks
  (nodeCost nodes.length nodes.sum digits + perByte * skeleton + perObject,
    nodes.foldl Nat.max 0 * childBytes digits + skeleton, nodes.sum)

/-- `bytes` printed bytes of index items in written chunks: their text + the references in it. -/
def partCost (bytes : Nat) : Nat := perByte * bytes + perReference * (bytes / shortestReference)

/-- One kind's stored parts as printed chunks: bytes of the changed ones, of the unchanged ones, the
longest unchanged one, the longest of all, their number. -/
structure Parts where
  dirty : Nat := 0
  clean : Nat := 0
  wideClean : Nat := 0
  wide : Nat := 0
  count : Nat := 0

/-- `none` = the changed parts alone exceed `room`. -/
def partsOf (room header : Nat) (address : AddressMap) (chunks : IndexChunks) : Option Parts :=
  chunks.parts.foldlM (fun parts _ part =>
    match part.ref with
    | some reference =>
      let size := reference.bytes + 1
      some { parts with
        clean := parts.clean + size, wideClean := Nat.max parts.wideClean size
        wide := Nat.max parts.wide size, count := parts.count + 1 }
    | none =>
      let size := part.items.foldl (fun total item =>
        total + printSize (indexItemValue address item) + 1) header
      if room < partCost (parts.dirty + size) then none
      else some { parts with
        dirty := parts.dirty + size, wide := Nat.max parts.wide size, count := parts.count + 1 })
    {}

/-- The items one kind can hold after the edits; an admission has at most 256 targets. -/
def itemsBound (state : State) (before own : Load) : IndexKind → Nat
  | .entries | .entryHeads | .subject => state.entries.length + before.entries + own.entries
  | .spec | .digest => 256 * (state.entries.length + before.entries) + own.postings
  | .rows | .openMiss | .idempotency => state.origins.length + before.changes + own.changes

/-- The checkpoints that become due: their cost, longest object, references, objects. -/
structure Due where
  cost : Nat := 0
  widest : Nat := 0
  references : Nat := 0
  objects : Nat := 0

/-- One kind's checkpoint once its running tail can pass a limit. An edit changes its part and at
most one neighbour, so the unchanged parts give ≤ 2 per edit. When the commands before can bring a
checkpoint of their own, the parts are other runs of ≤ 1,024 items by then: each crosses ≤ 5 parts
of today (all but one hold ≥ 512 items) + one per 512 edits. A checkpoint writes its whole
directory. The edited items' bytes are the caller's. -/
def dueOf (basis : Basis) (room : Nat) (own : Load) (kind : IndexKind) : Option Due :=
  let state := basis.root.state
  let limits := basis.limits
  let before := basis.before
  let events := before.events + own.events
  let view := basis.root.layout.views.get kind
  if view.tailCount + events ≤ limits.tailOperations ∧
      view.tailBytes + eventBytes * events ≤ limits.tailBytes then some {} else
  let header := (encodeRecord .indexChunk (.object [("caller_id", .str state.founder),
    ("index", .str (indexName kind)), ("items", .arr [])])).size
  (partsOf room header basis.root.data.address (basis.root.chunks.get kind)).map fun parts =>
    let edits := before.edits kind + own.edits kind
    let bytes := before.itemBytes + own.itemBytes
    let again := basis.ahead.isSome ∧
      (limits.tailOperations < events ∨ limits.tailBytes < eventBytes * events)
    let wide := if again then (5 + edits / 512) * parts.wide + bytes else parts.wideClean
    let count := Nat.min (parts.count + edits) (itemsBound state before own kind / 512 + 1)
    let changed := parts.dirty + Nat.min parts.clean (2 * edits * wide) +
      (count - parts.count) * header
    let (nodes, children) := tree count
    { cost := partCost changed + nodeCost nodes children 16 + 2 * (perByte * skeleton + perObject)
      widest := Nat.max (Nat.min (changed + bytes) (recordBound .indexChunk))
        (Nat.min 128 count * childBytes 16 + skeleton)
      references := changed / shortestReference + 2 * children + 2
      objects := count + nodes + 1 }

/-- Every kind's; the new items' bytes count once over all of them. -/
def crossing (basis : Basis) (room : Nat) (own : Load) : Option Due :=
  let bytes := basis.before.itemBytes + own.itemBytes
  (indexKinds.foldlM (fun total kind => (dueOf basis (room - total.cost) own kind).map fun due =>
    { cost := total.cost + due.cost, widest := Nat.max total.widest due.widest
      references := total.references + due.references
      objects := total.objects + due.objects }) ({} : Due)).map fun total =>
    if total.cost = 0 then total else { total with
      cost := total.cost + partCost bytes
      references := total.references + bytes / shortestReference }

/-- The envelope by what it pays for: the frame with its commands' loads, the generation and a
queue's list cells; the streams' segments + directory nodes; index checkpoints; the longest of those
objects while it is written; paths of the store's maps; of the live set; rebuilt index parts. -/
structure Terms where
  load : Nat
  nodes : Nat
  due : Nat
  widest : Nat
  paths : Nat
  live : Nat
  rebuilt : Nat
  /-- The live objects + index items those terms count, before any rounding; not part of the sum. -/
  objects : Nat
  items : Nat
  deriving Repr

def Terms.total (terms : Terms) : Nat :=
  terms.load + terms.nodes + terms.due + terms.widest + terms.paths + terms.live + terms.rebuilt

/-- Nodes on one insertion's path (`Cost.heightBound`, both sides of a rotation, a new node). -/
def pathNodes (size : Nat) : Nat := 2 * Cost.heightBound size + 1

/-- `rebuilds` edits of index parts over `items` items: ≤ two parts of 1,025 cells each + four paths
of the parts' map; never more than every item + part in the six versions of a frame. -/
def rebuildCost (items rebuilds : Nat) : Nat :=
  let parts := items / 512 + 8
  Nat.min (rebuilds * (perCell * (2 * 1025) + 4 * perNode * pathNodes parts))
    (6 * (perCell * items + perNode * parts))

/-- The envelope E of `own` (one command, a batch or a prefix) at `basis`, term by term. -/
def terms (basis : Basis) (own : Load) : Option Terms := do
  let layout := basis.root.layout
  let written := basis.root.written
  let before := basis.before
  let stream := streamCost basis
  let streams := [
    stream layout.authority (!written.authority) before.events own.events,
    stream layout.requests (!written.requests) before.requests own.requests,
    stream layout.answers (!written.answers) before.answers own.answers,
    stream layout.changes (!written.changes) before.changes own.changes]
  let generation := if own.events = 0 then 0 else perBuilt * 4608 + 16 * perReference + perObject
  -- An enqueue copies the waiting list's cells; a drain reads them alone.
  let waiting := match basis.ahead with
    | none => 0
    | some (_, waiting) => (waiting / 1024 + 1) * 1024
  let load := perFrame + own.kept + own.peak + generation + 72 * waiting
  let nodes := (streams.map (·.1)).sum
  let due ← crossing basis (basis.limits.batchRetainedBytes - (load + nodes)) own
  let references := (streams.map (·.2.2)).sum + due.references
  -- Map paths: at most one per insertion or counted live entry, at most every node of a version.
  let fresh := before.objects + own.objects + due.objects + 64
  -- Before a certified ticket each operation can add directory nodes, a checkpoint its own parts.
  let grown := if basis.ahead.isSome then newNodes * before.events + due.objects else 0
  let live := basis.root.live.objects + fresh + grown
  let state := basis.root.state
  let items := 3 * (state.origins.length + before.changes + own.changes) +
    515 * (state.entries.length + before.entries) + 3 * own.entries + 2 * own.postings
  let (inserted, linked, counted) := match basis.ahead with
    | none =>
      let held := basis.staged + fresh
      (Nat.min (frameMaps * held) (pathNodes held * (own.inserts + 64)),
        Nat.min (3 * live) (pathNodes live * (2 * references + own.links + 64)), items)
    | some _ =>
      (pathNodes mostObjects * (own.inserts + 64),
        Nat.min (3 * ceiling live)
          (pathNodes mostObjects * (2 * references + own.links + 64)), ceiling items)
  -- The frame's longest object: a checkpoint's, a stream's node or its segment of new items.
  let widest := streams.foldl (fun widest stream => Nat.max widest stream.2.1)
    (Nat.max due.widest (own.events * eventBytes))
  return {
    load, nodes, due := due.cost, widest := perBuilt * widest
    paths := perNode * inserted, live := perNode * linked
    rebuilt := rebuildCost counted own.rebuilds, objects := live, items }

def envelope (basis : Basis) (own : Load) : Option Nat := (terms basis own).map Terms.total

/-! ## The driver's three questions -/

/-- E-A54's admission view, `DevBudget.viewOver` the commands' own audits
(`FvapiProof.Store.ActiveSites.auditView_eq`), each encoded only when a walk looks up the key its
command claims: the audits of a whole queue together outweigh one analysis. -/
def auditView (hash : Hash) (staged : CandidateData) (commands : List Value) :
    ObjectObservations :=
  fun key => match staged.observe key with
    | .missing => match commands.findSome? (auditAt key) with
      | some bytes => .bytes bytes
      | none => .missing
    | read => read
where
  auditAt (key : ObjectKey) (command : Value) : Option Bytes :=
    if DevCommand.claimedAudit command == some key then
      (DevCommand.ownAudit hash command).map Prod.snd else none

/-- One ticket behind `waiting` tickets whose loads sum to `ahead`: its load, once its envelope
over every state they can leave fits the active bound. -/
def certify (limits : Limits) (root : SealedRoot) (staged : Nat) (resident : ObjectKey → Bool)
    (view : ObjectObservations) (ahead : Load) (waiting : Nat) (command : Value) :
    Option Load := do
  let limit := limits.batchRetainedBytes
  let own ← loadOf (limit - perFrame) ahead.audit root resident view true ahead command
  let bound ← envelope ⟨root, limits, staged, some (ahead, waiting)⟩ own
  if bound ≤ limit then return own else none

/-- An explicit batch's loads in order, each over the ones before it: their sum. -/
def loadsOf (room : Nat) (root : SealedRoot) (view : ObjectObservations)
    (commands : List Value) : Option Load :=
  let audits := commands.foldl (fun largest command => Nat.max largest (auditCost command)) 0
  commands.foldlM (fun total command =>
    (loadOf (room - total.kept) audits root root.live.contains view false total command).map
      total.add) {}

/-- A load's envelope over the current state fits the active bound. -/
def fits (limits : Limits) (root : SealedRoot) (staged : Nat) (load : Load) : Bool :=
  (envelope ⟨root, limits, staged, none⟩ load).any (· ≤ limits.batchRetainedBytes)

/-- Explicit commands, run at once. -/
def admits (limits : Limits) (root : SealedRoot) (staged : Nat) (view : ObjectObservations)
    (commands : List Value) : Bool :=
  (loadsOf (limits.batchRetainedBytes - perFrame) root view commands).any
    (fits limits root staged)

/-- The largest count in `[low, high]` that passes `test`, for a test that fails above every count
it fails at; `low` is not tested. -/
def longest (test : Nat → Bool) (low high : Nat) : Nat :=
  if high ≤ low then low else
    let middle := (low + high + 1) / 2
    if test middle then longest test middle high else longest test low (middle - 1)
termination_by high - low

/-- How many of the tickets with these loads one drain runs: the longest prefix that fits (the
envelope grows with the prefix), never below its head. -/
def fitting (limits : Limits) (root : SealedRoot) (staged : Nat) (loads : List Load) : Nat :=
  let test (count : Nat) : Bool :=
    fits limits root staged ((loads.take count).foldl Load.add {})
  if loads.length ≤ 1 ∨ test loads.length then loads.length
  else longest test 1 (loads.length - 1)

end Fvapi.Store.ActiveWork
