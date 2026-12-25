import Fvapi.Store.ObservePage

/-! Store walks SW-N26b w2: a paged observation's start, on counts alone (E-A57 §§2–3). It picks the
largest chunk size in [1, 65,536] at which the held events + the descriptor fit the observation
bytes, the descriptor's reply + every page the transfer can be asked for the frame limit; it refuses
only when there is none (`FvapiProof.Store.N26Start.start_ok`, `start_refused`, over the frozen
eager capture). Rows are read in page-sized batches: no item list, part list or image print. -/

namespace Fvapi.Store.ObserveStart

open Fvapi.Json Fvapi.Store.ObserveEmit

/-- E-A25b's observation sections, in inventory order. -/
def names : List String := ["model", "counts", "events", "inodes", "bindings", "file_windows",
  "file_pending", "directory_windows", "directory_stable", "directory_pending",
  "directory_pending_bindings", "files", "data", "acknowledgments", "accepted"]

/-- What a start freezes: the model machine (`none` = the pure backend), the acknowledgment log, the
paused operation's accepted list, the stop; `id` = the transfer's. -/
structure Capture where
  id : String
  machine : Option ModelIO.Machine
  acks : Hist Acknowledgment
  accepted : List String
  stopId : Option Nat

/-- The pages' source at chunk size `chunk`. -/
def Capture.source (cap : Capture) (chunk : Nat) : DevTransfer.ObsSource :=
  let regions : ObservePages.Regions := match cap.machine with
    | some m => ObservePages.regionsOf m.persistence.core chunk
    | none => ⟨0, 0, 0, 0⟩
  { machine := cap.machine
    acks := cap.acks
    accepted := cap.accepted
    live := regions.live
    stable := regions.stable
    liveParts := regions.liveParts
    stableParts := regions.stableParts }

/-- A source's section, read a page's rows at a time. -/
def rowsOf (source : DevTransfer.ObsSource) (chunk : Nat) (name : String) : BatchSrc :=
  ⟨source, ⟨source.live, source.stable, source.liveParts, source.stableParts⟩, chunk, name,
    DevTransfer.pageItems⟩

/-- A section's item count. -/
def total (source : DevTransfer.ObsSource) (chunk : Nat) (name : String) : Nat :=
  ObservePages.sectionTotal source.machine source.acks source.accepted chunk
    ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name

/-- The descriptor's inventory. -/
def totals (source : DevTransfer.ObsSource) (chunk : Nat) : List (String × Nat) :=
  names.map fun name => (name, total source chunk name)

/-- An inventory entry. -/
def entry (name : String) (total : Nat) : Value :=
  .object [("name", .str name), ("total", .int total)]

/-- The `observation_start` value at chunk size `chunk` over the inventory `totals`. -/
def descriptor (cap : Capture) (chunk : Nat) (totals : List (String × Nat)) : Value :=
  .object ([("transfer", .object [("id", .str cap.id), ("kind", .str "observation"),
      ("chunk_bytes", .int chunk), ("sections", .arr (totals.map fun t => entry t.1 t.2))]),
    ("epoch", .int ((cap.machine.map (·.epoch)).getD 1)),
    ("after_sequence", .int ((cap.machine.map (·.afterSequence)).getD 0)),
    ("sequence", .int ((cap.machine.map (·.sequence)).getD 0)),
    ("model", .bool cap.machine.isSome)] ++
    (cap.stopId.map fun stop => [("stop_id", Value.int stop)]).getD [])

/-- A reply's completed header size (0 = it has none: no object). -/
def replySize (reply : Value) : Nat :=
  match DevProtocol.completeHeader reply with
  | .ok header => printSize header
  | .error _ => 0

/-- The retained events + the descriptor fit the observation bytes, its reply (`wrap`) the frame
limit. -/
def descriptorFits (cap : Capture) (byteLimit limit : Nat) (wrap : Value → Value) (chunk : Nat) :
    Bool :=
  let value := descriptor cap chunk (totals (cap.source chunk) chunk)
  Decidable.decide ((cap.machine.map (·.eventBytes)).getD 0 + printSize value ≤ byteLimit ∧
    replySize (wrap value) ≤ limit)

/-- A page can start at row `r` of position `p`: the row's own page fits, else the longest does (a
section's last page drops `next_position`, so it can fit where the row alone does not). -/
def reaches (src : BatchSrc) (id : String) (total limit p : Nat) (r : ObserveRows.Row) : Bool :=
  let (metas, data) := ObservePage.addPart p 1 0 0 r.part?
  let (header, bytes) :=
    ObservePage.costAt id src.name total p (hasPart r) 1 (0 + r.width) metas data
  Decidable.decide (header ≤ limit ∧ header + bytes ≤ limit) ||
    (ObservePage.sourceBatchPlan src.source id src.name src.chunk total p limit src.b).isSome

/-- Every row, positions from `p`. -/
def allReach (src : BatchSrc) (id : String) (total limit : Nat) :
    Nat → List ObserveRows.Row → Bool
  | _, [] => true
  | p, r :: rs => reaches src id total limit p r && allReach src id total limit (p + 1) rs

/-- Rows `[q, q + n)`, a batch at a time. -/
def pagesFrom (src : BatchSrc) (id : String) (total limit : Nat) (q n : Nat) : Bool :=
  if _h : n = 0 then true
  else allReach src id total limit q (readRows q (src.size n) src) &&
    pagesFrom src id total limit (q + src.size n) (n - src.size n)
termination_by n
decreasing_by
  have h1 := src.size_pos _h
  have h2 := src.size_le n
  omega

/-- Every page of a section a client can ask for fits: one from each item, the empty one at its
end. -/
def sectionFits (source : DevTransfer.ObsSource) (id : String) (limit chunk : Nat)
    (name : String) : Bool :=
  let total := total source chunk name
  Decidable.decide (ObservePage.headerBase id name total total 0 ≤ limit) &&
    pagesFrom (rowsOf source chunk name) id total limit 0 total

/-- The longest of `m` and the files' lengths. -/
def longer (m : Nat) (files : List Inode) : Nat := files.foldl (fun m f => max m f.bytes.length) m

/-- The longest file's length over the live, stable and pending images. -/
def longest (t : ModelTables.Core) : Nat :=
  t.files.foldl (fun m _ bucket => match bucket with
    | (slot, _) :: _ => longer (longer m slot.stable.toList) slot.pending.newest
    | [] => m) (t.inodes.foldl (fun m _ bucket => longer m (ObservePages.liveFiles bucket)) 0)

/-- What a `data` page takes beside its first part's bytes, at least. -/
def least (id : String) : Nat :=
  ObservePage.headerBase id "data" 0 0 0 + ObservePage.metaBytes 1 0

/-- Where the search starts: above it some file's first part fits no page. -/
def top (cap : Capture) (limit : Nat) : Nat :=
  let longest := match cap.machine with
    | some m => longest m.persistence.core
    | none => 0
  if 0 < longest ∧ limit < least cap.id + longest then
    min DevTransfer.chunkBytes (limit - least cap.id)
  else DevTransfer.chunkBytes

/-- The largest chunk size of fewer digits. A smaller size of as many digits has no smaller
descriptor: its data total is no smaller. -/
def below (chunk : Nat) : Nat :=
  if 10000 ≤ chunk then 9999 else if 1000 ≤ chunk then 999 else if 100 ≤ chunk then 99
  else if 10 ≤ chunk then 9 else 0

theorem below_lt {chunk : Nat} (h : chunk ≠ 0) : below chunk < chunk := by
  unfold below
  repeat' split
  all_goals omega

/-- The largest chunk size from `chunk` down that fits both tests. -/
def search (descriptor data : Nat → Bool) (chunk : Nat) : Option Nat :=
  if _h : chunk = 0 then none
  else if descriptor chunk then
    if data chunk then some chunk else search descriptor data (chunk - 1)
  else search descriptor data (below chunk)
termination_by chunk
decreasing_by
  · omega
  · exact below_lt _h

/-- The transfer's chunk size (E-A57 §3); `none` = no size fits. The sections beside `data` do not
depend on it. -/
def choose (cap : Capture) (byteLimit : Nat) (wrap : Value → Value) : Option Nat :=
  let limit := min DevTransfer.pageBytes byteLimit
  let source := cap.source DevTransfer.chunkBytes
  if (names.filter (· != "data")).all
      (sectionFits source cap.id limit DevTransfer.chunkBytes) then
    search (descriptorFits cap byteLimit limit wrap)
      (fun chunk => sectionFits (cap.source chunk) cap.id limit chunk "data") (top cap limit)
  else none

end Fvapi.Store.ObserveStart
