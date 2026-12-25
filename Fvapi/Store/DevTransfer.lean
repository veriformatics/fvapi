import Fvapi.Store.Fixture
import Fvapi.Store.DevProtocol
import Fvapi.Store.ModelIO

namespace Fvapi.Store.DevTransfer

open Fvapi.Json

/-! E-A24b immutable diagnostic transfer: frozen sections, fixed part size, per-section delivered
frontier. An eager transfer's pages read its frozen arrays (`fitPage`); a lazy transfer's pages read
windows of its frozen source (`ObservePages` / `ObserveRows`); neither re-materializes the source
image. -/

/-- A data part = the suffix of a frozen source list at the part's offset + its length: the
bytes materialize only in the page that carries the part (no whole-image copy, E-A25b). -/
abbrev Part := List UInt8 × Nat

/-- One immutable section; `parts` (data section alone) is index-aligned with `items`. -/
structure Section where
  name : String
  items : Array Value
  parts : Array Part := #[]
  frontier : Nat := 0
  deriving Inhabited

/-- SW-N26b: a lazy observation transfer's frozen source — the model machine (none = the pure
backend), the acknowledgment log, the paused operation's accepted list, and the start's region
counts (live + stable images, their parts at the chunk size) the files + data windows need. -/
structure ObsSource where
  machine : Option ModelIO.Machine
  acks : Hist Acknowledgment
  accepted : List String
  live : Nat
  stable : Nat
  liveParts : Nat
  stableParts : Nat

structure Transfer where
  id : String
  kind : String
  chunkBytes : Nat
  sections : Array Section
  /-- The originating request: an identical retry returns `start` again. -/
  request : Value
  start : Value
  /-- Page byte bound: 16 MiB for export; observation pages also fit the configured
  observation bytes (E-A25b). -/
  limit : Nat := 16777216
  /-- SW-N26b: a lazy observation transfer reads its pages from this source (its sections keep
  names + frontiers alone); `none` = the eager sections (export, the frozen capture). -/
  source : Option ObsSource := none
  /-- SW-N26b: a lazy transfer's section totals, in section order. -/
  totals : Array Nat := #[]

/-- Largest part size (P ≤ 65536): one part + its wrapper always fits a 16 MiB page. -/
def chunkBytes : Nat := 65536
def pageItems : Nat := 1024
def pageBytes : Nat := 16777216

/-- Zero-padded Hex32 of a positive run-local or transfer-local ordinal (no entropy). -/
def hex32 (number : Nat) : String :=
  let bytes := (List.range 16).map fun index => UInt8.ofNat (number / 256 ^ (15 - index) % 256)
  Fvapi.Hash.hex bytes.toByteArray

/-- Fixed-size parts covering `[0, length)` exactly (a zero-byte file = one zero-byte part);
each part shares a suffix of `bytes`, so chunking copies no byte. -/
def chunks (bytes : List UInt8) (length size : Nat) : Array (Nat × Part) := Id.run do
  if length = 0 ∨ size = 0 then return #[(0, (bytes, length))]
  let mut out := #[]
  let mut rest := bytes
  for index in [0:(length + size - 1) / size] do
    let offset := index * size
    out := out.push (offset, (rest, min size (length - offset)))
    rest := rest.drop size
  return out

/-- The part's first `part.2` bytes (a per-byte Range loop dominated paging). -/
def partBytes (part : Part) : ByteArray :=
  go part.1 part.2 (ByteArray.emptyWithCapacity part.2)
where
  go : List UInt8 → Nat → ByteArray → ByteArray
    | _, 0, out => out
    | [], _, out => out
    | byte :: rest, count + 1, out => go rest count (out.push byte)

/-- data section over `(id, bytes, length)` files in files order: items + aligned parts. -/
def dataSection (files : Array (String × List UInt8 × Nat)) (size : Nat) :
    Array Value × Array Part := Id.run do
  let mut items : Array Value := #[]
  let mut parts : Array Part := #[]
  for (id, bytes, length) in files do
    for (offset, part) in chunks bytes length size do
      parts := parts.push part
      items := items.push (.object [("file", .str id), ("offset", .int offset),
        ("data", .str (hex32 parts.size))])
  return (items, parts)

def fileItems (files : Array (String × List UInt8 × Nat)) : Array Value :=
  files.map fun (id, bytes, length) => Value.object [("id", .str id), ("bytes", .int length),
    ("sha256", .str (sha256 bytes).hex)]

private def depth (path : String) : Nat := (path.splitOn "/").length

/-- Component count, then path bytes (UTF-8 preserves code-point order): parents first. -/
def sortNodes (nodes : List FixtureNode) : List FixtureNode :=
  nodes.mergeSort fun a b => depth a.path < depth b.path ∨
    (depth a.path = depth b.path ∧ a.path ≤ b.path)

def acknowledgmentItems (acknowledgments : Hist Acknowledgment) : Array Value :=
  (acknowledgments.map fun ack => Value.object [
    ("ticket", .str ack.ticket), ("generation", .int ack.generation)]).toArray

/-- Export sections in E-A24b inventory order: nodes, files, data, acknowledgments. -/
def exportSections (nodes : List FixtureNode) (acknowledgments : Hist Acknowledgment)
    (size : Nat := chunkBytes) : Array Section := Id.run do
  let mut nodeItems : Array Value := #[]
  let mut files : Array (String × List UInt8 × Nat) := #[]
  for node in sortNodes nodes do
    let base := [("path", Value.str node.path)]
    match node.kind with
    | .directory => nodeItems := nodeItems.push (.object (base ++ [("kind", .str "directory")]))
    | .symlink =>
      nodeItems := nodeItems.push (.object (base ++ [("kind", .str "symlink"),
        ("target", .str (String.fromUTF8! node.bytes.toByteArray))]))
    | .regular =>
      let id := hex32 (files.size + 1)
      files := files.push (id, node.bytes, node.bytes.length)
      nodeItems := nodeItems.push (.object (base ++ [("kind", .str "regular"),
        ("file", .str id)]))
  let (dataItems, parts) := dataSection files size
  return #[⟨"nodes", nodeItems, #[], 0⟩, ⟨"files", fileItems files, #[], 0⟩,
    ⟨"data", dataItems, parts, 0⟩, ⟨"acknowledgments", acknowledgmentItems acknowledgments, #[], 0⟩]

def transferValue (transfer : Transfer) : Value := .object [("id", .str transfer.id),
  ("kind", .str transfer.kind), ("chunk_bytes", .int transfer.chunkBytes),
  ("sections", .arr (transfer.sections.toList.map fun sect => Value.object [
    ("name", .str sect.name), ("total", .int sect.items.size)]))]

/-- Every section delivered to its end (E-A25b completion): a lazy transfer's frontiers against
its recorded totals, an eager one's against its items. -/
def delivered (transfer : Transfer) : Bool :=
  match transfer.source with
  | some _ => transfer.sections.size == transfer.totals.size &&
    (transfer.sections.zip transfer.totals).all fun entry => entry.1.frontier == entry.2
  | none => transfer.sections.all fun sect => sect.frontier == sect.items.size

/-- page_result for `count` items from `position`; `items` overrides them (size accounting). -/
def pageValue (transfer : Transfer) (sect : Section) (position count : Nat)
    (items : Option (List Value) := none) : Value :=
  let next := if position + count < sect.items.size then
    [("next_position", Value.int (position + count))] else []
  .object ([("transfer_id", .str transfer.id), ("section", .str sect.name),
    ("position", .int position), ("total", .int sect.items.size),
    ("items", .arr (items.getD (sect.items.extract position (position + count)).toList))] ++ next)

def pageAttachments (sect : Section) (position count : Nat) : List DevProtocol.Attachment :=
  ((sect.parts.extract position (position + count)).toList.zipIdx).map fun (part, index) =>
    ⟨hex32 (position + index + 1), partBytes part⟩

/-- Exact canonical frame cost of a page: completed header bytes + attachment bytes. -/
def pageCost (header : Value) (attachments : List DevProtocol.Attachment) : Option (Nat × Nat) :=
  match DevProtocol.completeHeader header attachments with
  | .error _ => none
  | .ok complete => some ((Fvapi.Json.print complete).size,
      (attachments.map fun attachment => attachment.data.size).sum)

/-- Printed size of one outer blobs entry: fixed-width id + digest, so no hashing is needed. -/
private def metaSize (id : String) (bytes : Nat) : Nat :=
  (Fvapi.Json.print (.object [("id", .str id), ("bytes", .int bytes),
    ("sha256", .str (String.ofList (List.replicate 64 '0')))])).size

/-- Longest complete-item prefix within 1,024 items/attachments, header and header +
attachments ≤ the transfer's limit (≤ 16 MiB); `none` when even one item cannot fit. Sizes
accumulate per item (canonical arrays = brackets + items + commas), each item printed once;
the chosen page is re-checked exactly before it is returned. -/
def fitPage (wrap : Value → Value) (transfer : Transfer) (sect : Section) (position : Nat) :
    Option (Nat × List DevProtocol.Attachment) := Id.run do
  let limit := min pageBytes transfer.limit
  let remaining := sect.items.size - position
  if remaining = 0 then return some (0, [])
  let mut itemBytes := 0
  let mut metaBytes := 0
  let mut dataBytes := 0
  let mut best : Option Nat := none
  for index in List.range (min remaining pageItems) do
    let count := index + 1
    itemBytes := itemBytes + (Fvapi.Json.print sect.items[position + index]!).size
    let attachments := if sect.parts.isEmpty then 0 else count
    if let some part := sect.parts[position + index]? then
      metaBytes := metaBytes + metaSize (hex32 (position + index + 1)) part.2
      dataBytes := dataBytes + part.2
    let base := match pageCost (wrap (pageValue transfer sect position count (some []))) [] with
      | some (bytes, _) => bytes | none => limit + 1
    let header := base + itemBytes + (count - 1) +
      (if attachments = 0 then 0 else metaBytes + (attachments - 1))
    if header ≤ limit ∧ header + dataBytes ≤ limit then best := some count else break
  -- Exact re-check of the chosen prefix (the accounting above mirrors the canonical printer);
  -- the fitting prefix's attachments are the page's, built once.
  let mut chosen := best
  while true do
    match chosen with
    | none => break
    | some 0 => chosen := none; break
    | some count =>
      let attachments := pageAttachments sect position count
      match pageCost (wrap (pageValue transfer sect position count)) attachments with
      | some (header, data) =>
        if header ≤ limit ∧ header + data ≤ limit then return some (count, attachments)
        else chosen := some (count - 1)
      | none => chosen := none; break
  return none

end Fvapi.Store.DevTransfer
