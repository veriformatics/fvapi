import Fvapi.Store.DevTransfer
import Fvapi.Store.DevRender
import Fvapi.Store.ObservePages
import Fvapi.Store.ObserveEmit
import Fvapi.Store.ObserveReply
import Fvapi.Store.ObserveRows
import Fvapi.Json.Size

/-! Store walks SW-N26b/s (c): an observation page from its window, counted. The page value from
explicit fields (no section held), and its item count = the largest k ≤ min(1,024, total −
position) whose page meets the wire comparator (header ≤ limit ∧ header + data ≤ limit), from
counts alone (`Fvapi.Json.printSize`, the fixed-width blobs entry) — no page built, no item printed
(`FvapiProof.Store.N26Page`: the counted header = the page's exact cost; every k is tested, so the
largest fitting k is found without assuming the cost grows with k). -/

namespace Fvapi.Store.ObservePage

open Fvapi.Json

/-- A page's value from its fields: next_position when the count leaves items after it. -/
def pageValueOf (id name : String) (total position count : Nat) (items : List Value) : Value :=
  let next := if position + count < total then
    [("next_position", Value.int (position + count))] else []
  .object ([("transfer_id", .str id), ("section", .str name), ("position", .int position),
    ("total", .int total), ("items", .arr items)] ++ next)

/-- The printed size of one blobs entry (the digest is 64 hex characters whatever the bytes). -/
def metaBytes (n bytes : Nat) : Nat :=
  printSize (.object [("id", .str (DevTransfer.hex32 n)), ("bytes", .int bytes),
    ("sha256", .str (String.ofList (List.replicate 64 '0')))])

/-- The completed header of the wrapped page with no items and no blobs, at count `count`. -/
def headerBase (id name : String) (total position count : Nat) : Nat :=
  match DevProtocol.completeHeader
      (DevRender.ok "diagnostic-page" (pageValueOf id name total position count [])) [] with
  | .ok complete => printSize complete
  | .error _ => 0

/-- The page's counted cost at count `k` (k ≥ 1) from the running sums of its items' sizes, its
blobs entries' sizes and its data bytes: (header, data). -/
def costAt (id name : String) (total position : Nat) (attached : Bool) (k items metas data : Nat) :
    Nat × Nat :=
  (headerBase id name total position k + items + (k - 1) +
    (if attached then metas + (k - 1) else 0), data)

/-- Every count from `k` on (`items` = the window's items from there, `parts` = their parts):
the largest that fits so far. -/
def scan (id name : String) (total position limit : Nat) (attached : Bool) :
    Nat → Nat → Nat → Nat → Option Nat → List Value → List DevTransfer.Part → Option Nat
  | _, _, _, _, best, [], _ => best
  | k, items, metas, data, best, item :: rest, parts =>
    let items := items + printSize item
    let (metas, data, parts) := match parts with
      | part :: more => (metas + metaBytes (position + k) part.2, data + part.2, more)
      | [] => (metas, data, [])
    let (header, bytes) := costAt id name total position attached k items metas data
    let best := if header ≤ limit ∧ header + bytes ≤ limit then some k else best
    scan id name total position limit attached (k + 1) items metas data best rest parts

/-- The page's item count over its window (≤ 1,024 items from `position`; `parts` aligned for
the data section, else empty): 0 at the terminal page; `none` when no count fits. -/
def pageCount (id name : String) (total position limit : Nat) (items : List Value)
    (parts : List DevTransfer.Part) : Option Nat :=
  if total ≤ position then some 0
  else scan id name total position limit (!parts.isEmpty) 1 0 0 0 none
    (items.take (min (total - position) DevTransfer.pageItems)) parts

/-- A page's attachments: the window's first `count` parts, ids numbered from the page position. -/
def pageAtts (position : Nat) (parts : List DevTransfer.Part) (count : Nat) :
    List DevProtocol.Attachment :=
  ((parts.take count).zipIdx).map fun e =>
    ⟨DevTransfer.hex32 (position + e.2 + 1), DevTransfer.partBytes e.1⟩

/-- The page over a window (≤ 1,024 items from `position`; `parts` aligned for `data`, else
empty): its count, wrapped value + attachments; `none` when no count fits. -/
def windowPage (id name : String) (total position limit : Nat) (items : List Value)
    (parts : List DevTransfer.Part) : Option (Nat × Value × List DevProtocol.Attachment) :=
  (pageCount id name total position limit items parts).map fun count =>
    (count, DevRender.ok "diagnostic-page"
      (pageValueOf id name total position count (items.take count)), pageAtts position parts count)

/-- SW-N26b: a lazy observation transfer's page — section `name`'s window of ≤ 1,024 items from
`position` (+ its parts for `data`) read from the frozen source at chunk size `chunk`, counted
(`windowPage`); `total` = the section's recorded item count. -/
def sourcePage (source : DevTransfer.ObsSource) (id name : String)
    (chunk total position limit : Nat) : Option (Nat × Value × List DevProtocol.Attachment) :=
  let regions : ObservePages.Regions :=
    ⟨source.live, source.stable, source.liveParts, source.stableParts⟩
  let width := min (total - position) DevTransfer.pageItems
  let items := ObservePages.sectionWindow source.machine source.acks source.accepted chunk regions
    name position width
  let parts := if name == "data" then
    ObservePages.dataParts source.machine chunk regions position width else []
  windowPage id name total position limit items parts

/-- A row's part added to the running `blobs` + data sums (`k` = its count on the page). -/
def addPart (position k metas data : Nat) : Option DevTransfer.Part → Nat × Nat
  | some part => (metas + metaBytes (position + k) part.2, data + part.2)
  | none => (metas, data)

/-- SW-N26s c2: `scan` over at most `n` rows: each row's width (a `files` row's closed form, else
its value built, measured and dropped) + its part's length; no value list, no digest of a file of at
most `maxNumber` bytes. -/
def scanR (id name : String) (total position limit : Nat) (attached : Bool) :
    Nat → Nat → Nat → Nat → Nat → Option Nat → List ObserveRows.Row → Option Nat
  | 0, _, _, _, _, best, _ => best
  | _ + 1, _, _, _, _, best, [] => best
  | n + 1, k, items, metas, data, best, r :: rest =>
    let items := items + r.width
    let (metas, data) := addPart position k metas data r.part?
    let (header, bytes) := costAt id name total position attached k items metas data
    let best := if header ≤ limit ∧ header + bytes ≤ limit then some k else best
    scanR id name total position limit attached n (k + 1) items metas data best rest

/-- SW-N26s c2: `pageCount` over the window's rows (`FvapiProof.Store.N26Rows`: = `pageCount` of
their values + parts). -/
def pageCountR (id name : String) (total position limit : Nat) (rows : List ObserveRows.Row) :
    Option Nat :=
  if total ≤ position then some 0
  else scanR id name total position limit (rows.any (·.part?.isSome))
    (min (total - position) DevTransfer.pageItems) 1 0 0 0 none rows

/-- SW-N26s c2: `sourcePage` as a plan over rows: the window's rows read once from the frozen
source and counted (`pageCountR`); the page = the first `count` (no value built, no copy). -/
def sourceRowsPlan (source : DevTransfer.ObsSource) (id name : String)
    (chunk total position limit : Nat) : Option ObserveEmit.PagePlan :=
  let regions : ObservePages.Regions :=
    ⟨source.live, source.stable, source.liveParts, source.stableParts⟩
  let rows := ObserveRows.sectionRows source.machine source.acks source.accepted chunk regions
    name position (min (total - position) DevTransfer.pageItems)
  (pageCountR id name total position limit rows).map fun count =>
    ⟨id, name, total, position, count, rows⟩

/-- A page's header members in print order from its fields: the wrapped page value with its
`items` and the header's `blobs` empty (both expanded by the generator). -/
def pageMembersOf (id name : String) (total position count : Nat) : List (String × Value) :=
  match DevRender.ok "diagnostic-page" (pageValueOf id name total position count []) with
  | .obj fields => ObserveEmit.headerMembers fields
  | _ => []

/-- A page plan's header members in print order. -/
def pageMembers (pp : ObserveEmit.PagePlan) : List (String × Value) :=
  pageMembersOf pp.id pp.name pp.total pp.position pp.count

/-- The first `n` rows: how many + their widths, summed (one walk, no list built). -/
def rowSums : Nat → List ObserveRows.Row → Nat × Nat
  | 0, _ => (0, 0)
  | _ + 1, [] => (0, 0)
  | n + 1, r :: rs => let s := rowSums n rs; (s.1 + 1, s.2 + r.width)

/-- A page plan's frame: its header size counted from row and part-entry widths, then its
pieces (length line, header, count line, attachments). Sizing a `files` row needs no digest
at length ≤ `maxNumber`; a longer file uses the frozen item, including its digest. -/
def pageFrame (pp : ObserveEmit.PagePlan) : Nat × List ObserveEmit.Piece :=
  let ms := pageMembers pp
  let items := rowSums pp.count pp.rows
  let parts := ObserveEmit.partSums pp.count (pp.position + 1) pp.rows
  let size := printSize (.obj ms) + items.2 + (items.1 - 1) + parts.2 + (parts.1 - 1)
  (size, [.raw (s!"{size}\n").toUTF8, .obj .header ms pp, .raw (s!"{parts.1}\n").toUTF8,
    .atts pp.count (pp.position + 1) pp.rows])

/-- SW-N26s c4 (contract v2.4 K3): `scanR`'s state carried across batches — the next row's count
`k`, the running sums (item widths, `blobs` entry widths, data bytes, parts) and the last fitting
count `best` with its header size `hdr`, data bytes `dat` and attachment count `atts`. -/
structure Carry where
  k : Nat
  items : Nat
  metas : Nat
  data : Nat
  parts : Nat
  best : Option Nat
  hdr : Nat
  dat : Nat
  atts : Nat

/-- The carried state before the first row. -/
def Carry.init : Carry := ⟨1, 0, 0, 0, 0, none, 0, 0, 0⟩

/-- One row of `scanR`, carried: every count is tested; the last fit wins with its sums. -/
def Carry.step (id name : String) (total position limit : Nat) (attached : Bool) (c : Carry)
    (r : ObserveRows.Row) : Carry :=
  let part := r.part?
  let items := c.items + r.width
  let (metas, data) := addPart position c.k c.metas c.data part
  let parts := if part.isSome then c.parts + 1 else c.parts
  let (header, bytes) := costAt id name total position attached c.k items metas data
  if header ≤ limit ∧ header + bytes ≤ limit then
    ⟨c.k + 1, items, metas, data, parts, some c.k, header, bytes, parts⟩
  else ⟨c.k + 1, items, metas, data, parts, c.best, c.hdr, c.dat, c.atts⟩

/-- The count pass's remaining batches: rows `[q, q + n)` read in successive batches at absolute
positions, each folded into the carry; the recursion keeps the carry alone (a refill overlap is
charged unless pinned lifetime evidence excludes it). -/
def countRest (id name : String) (total position limit : Nat) (attached : Bool)
    (src : ObserveEmit.BatchSrc) (q n : Nat) (c : Carry) : Carry :=
  if _h : n = 0 then c
  else
    countRest id name total position limit attached src (q + src.size n) (n - src.size n)
      ((ObserveEmit.readRows q (src.size n) src).foldl
        (Carry.step id name total position limit attached) c)
termination_by n
decreasing_by
  have h1 := src.size_pos _h
  have h2 := src.size_le n
  omega

/-- SW-N26s c4 (contract v2.4 K3): the page plan of section `name` from `position` at batch size
`b`: the window's rows read in batches at absolute positions, every count tested on the carried
sums (`attached` from the first batch: a section's rows all carry a part or none) and the last fit
kept with its header size, data bytes + attachment count; b ≥ w keeps its one batch (the cache)
for every pass; `position ≥ total` → the empty page, no read; `none` when no count fits. -/
def sourceBatchPlan (source : DevTransfer.ObsSource) (id name : String)
    (chunk total position limit b : Nat) : Option ObserveEmit.BatchPlan :=
  let src : ObserveEmit.BatchSrc :=
    ⟨source, ⟨source.live, source.stable, source.liveParts, source.stableParts⟩, chunk, name, b⟩
  let w := min (total - position) DevTransfer.pageItems
  if w = 0 then
    some ⟨id, name, total, position, 0, printSize (.obj (pageMembersOf id name total position 0)),
      0, 0, src, some []⟩
  else
    let m := src.size w
    let rows := ObserveEmit.readRows position m src
    let attached := rows.any ObserveEmit.hasPart
    let c := rows.foldl (Carry.step id name total position limit attached) Carry.init
    let (c, cache) := if w ≤ m then (c, some rows)
      else (countRest id name total position limit attached src (position + m) (w - m) c, none)
    c.best.map fun k => ⟨id, name, total, position, k, c.hdr, c.dat, c.atts, src, cache⟩

/-- SW-N26s c4: a batched plan's frame: the length line from the carried header size, the header
(its lazy members from the cache or read in batches), the count line from the carried attachment
count, then the attachments (none without parts: no read). -/
def batchFrame (bp : ObserveEmit.BatchPlan) : List ObserveEmit.Piece :=
  let ms := pageMembersOf bp.id bp.name bp.total bp.position bp.count
  let atts : List ObserveEmit.Piece :=
    if bp.atts == 0 then []
    else
      match bp.cache with
      | some rows => [.atts bp.count (bp.position + 1) rows]
      | none => [.attsSrc bp.count bp.position (bp.position + 1) bp.src]
  .raw (s!"{bp.hdr}\n").toUTF8 :: .objB .header ms bp :: .raw (s!"{bp.atts}\n").toUTF8 :: atts

/-- What to write: a reply, a page plan (the wide oracle) or a batched page plan. -/
inductive FramePlan where
  | reply (r : ObserveReply.Reply)
  | page (pp : ObserveEmit.PagePlan)
  | batch (bp : ObserveEmit.BatchPlan)

/-- The frozen reply a plan stands for. -/
def FramePlan.denote : FramePlan → Value × List DevProtocol.Attachment
  | .reply r => r.denote
  | .page pp => (DevRender.ok "diagnostic-page" (pageValueOf pp.id pp.name pp.total pp.position
      pp.count ((pp.rows.take pp.count).map ObserveRows.Row.build)),
    pageAtts pp.position (pp.rows.filterMap ObserveRows.Row.part?) pp.count)
  | .batch bp =>
    let rows := match bp.cache with
      | some rows => rows
      | none => ObserveEmit.readRows bp.position bp.count bp.src
    (DevRender.ok "diagnostic-page" (pageValueOf bp.id bp.name bp.total bp.position bp.count
      ((rows.take bp.count).map ObserveRows.Row.build)),
      pageAtts bp.position (rows.filterMap ObserveRows.Row.part?) bp.count)

/-- Writes a plan: a reply by `ObserveReply.Reply.write`; `page` + `batch` = its frame drained by
`ObserveEmit.drainTo` (blocks of at most `blockBytes` when every step is): no header print, no item
list, no attachment copy. -/
def write (output : IO.FS.Stream) : FramePlan → IO Unit
  | .reply r => r.write output
  | .page pp => do
    let (size, pieces) := pageFrame pp
    if 16777216 < size then throw (IO.userError "store: response_header_limit")
    ObserveEmit.drainTo output pieces
  | .batch bp => do
    if 16777216 < bp.hdr then throw (IO.userError "store: response_header_limit")
    ObserveEmit.drainTo output (batchFrame bp)

end Fvapi.Store.ObservePage
