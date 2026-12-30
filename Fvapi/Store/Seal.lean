import Fvapi.Store.Prepare
import Fvapi.Store.TraversalFast
import Fvapi.Store.LiveSet
import Fvapi.Store.IndexParts
import Fvapi.Store.IndexSizes
import Fvapi.Store.AttemptPositions
import Fvapi.Store.PointSidecars
import Fvapi.Store.BasisIndex

namespace Fvapi.Store

open Fvapi.Json

structure IndexView where
  checkpoint : Option AnyRecordRef := none
  covered : Nat := 0
  tailCount : Nat := 0
  tailBytes : Nat := 0

structure IndexViews where
  entries : IndexView := {}
  entryHeads : IndexView := {}
  spec : IndexView := {}
  digest : IndexView := {}
  subject : IndexView := {}
  rows : IndexView := {}
  openMiss : IndexView := {}
  idempotency : IndexView := {}

def IndexViews.get (views : IndexViews) : IndexKind → IndexView
  | .entries => views.entries | .entryHeads => views.entryHeads | .spec => views.spec
  | .digest => views.digest | .subject => views.subject | .rows => views.rows
  | .openMiss => views.openMiss | .idempotency => views.idempotency

def IndexViews.set (views : IndexViews) (kind : IndexKind) (view : IndexView) : IndexViews :=
  match kind with
  | .entries => { views with entries := view } | .entryHeads => { views with entryHeads := view }
  | .spec => { views with spec := view } | .digest => { views with digest := view }
  | .subject => { views with subject := view } | .rows => { views with rows := view }
  | .openMiss => { views with openMiss := view }
  | .idempotency => { views with idempotency := view }

structure RootLayout where
  authority : Head := ⟨.authority, 0, 0, none⟩
  requests : Head := ⟨.requests, 0, 0, none⟩
  answers : Head := ⟨.answers, 0, 0, none⟩
  changes : Head := ⟨.changes, 0, 0, none⟩
  views : IndexViews := {}

/-- Store walks SW-N4: per layout stream, whether this root's head directory was written in this
root lineage (every node stored at its ref in the root's data); false at genesis and on both startup
routes, cleared in pins. -/
structure LayoutWritten where
  authority : Bool := false
  requests : Bool := false
  answers : Bool := false
  changes : Bool := false
  deriving Repr, DecidableEq

/-- `frozenSelected` = the frozen closure visit's reads (`finish`, startup); a live seal
(`finishLive`) leaves it `[]`: shipped consumers read `live` (membership, bytes, totals) and `fresh`
(the keys this seal added to `live`, first-read order). -/
structure SealedRoot where
  state : State
  data : CandidateData
  layout : RootLayout
  reference : AnyRecordRef
  current : Bytes
  frozenSelected : List ObjectKey
  live : LiveSet := {}
  fresh : List ObjectKey := []
  /-- Store walks SW-N6a sidecars. `gens` = the writer's alone (pins project it out); a page of rows
  reads `rows`. -/
  gens : GenIndex := {}
  rows : RowIndex := {}
  /-- Store walks SW-N4 evidence (writer-only; pins clear it). -/
  written : LayoutWritten := {}
  /-- Store walks SW-K2 sidecars (writer-only; pins clear them). -/
  chunks : IndexSidecar := {}
  /-- SW-K2 size cache (scientist-22 F1): clean chunks' item counts by digest (writer-only; pins
  clear it). -/
  sizes : IndexSizes := {}
  /-- Store walks SW-A3 attempt-position sidecar (writer-only; pins clear it). -/
  positions : PositionIndex := {}
  /-- Store walks section A point sidecars (writer-only; pins clear them). -/
  points : PointSidecars := {}
  /-- Store walks SW-A5 basis index (writer-only; pins clear it). -/
  basisIdx : BasisIndex := {}

def partitions {α : Type} : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, values => values.take 1024 :: partitions fuel (values.drop 1024)

/-- A kind's tail after appending `freshCount` events of `freshBytes` printed bytes to its old tail:
the running totals (Tier B K3: only new events are sized, no tail list is built). -/
@[inline] def runningTail (view : IndexView) (freshCount freshBytes : Nat) : Nat × Nat :=
  (view.tailCount + freshCount, view.tailBytes + freshBytes)

private def viewValue (view : IndexView) : Value :=
  .object ([("covered_operation", .int view.covered), ("tail_count", .int view.tailCount),
    ("tail_bytes", .int view.tailBytes)] ++ optionalValue "checkpoint" refValue view.checkpoint)

private def compatibility : Value := .object [("format", .str "fvapi.store.write.v1"),
  ("version", .int 1), ("requires", .arr []), ("namespace", .str "sha256-v1"),
  ("authority", .str "effects-v1"), ("history", .str "append128-v1"),
  ("lock", .str "flock-v1"), ("commit", .str "root-last-v1")]

def generationValue (founder : String) (state : State) (layout : RootLayout)
    (previous : Option AnyRecordRef) (now : Nat) : Value := .object (
  [("caller_id", .str founder), ("store_id", .str state.store), ("number", .int state.generation),
   ("compatibility", compatibility), ("last_operation", .int state.counters.operation),
   ("last_request", .int state.counters.request), ("last_answer", .int state.counters.answer),
   ("last_change_seq", .int state.counters.change),
   ("catalog_revision", .int state.counters.catalog),
   ("authority", headValue layout.authority), ("requests", headValue layout.requests),
   ("answers", headValue layout.answers), ("changes", headValue layout.changes),
   ("views", .object (indexKinds.map fun kind =>
     (indexName kind, viewValue (layout.views.get kind)))),
   ("created_ms", .int now)] ++ optionalValue "previous" refValue previous)

/-! `finishLive` walks only the keys outside the previous root's live set (`traverseLive`), then
advances the set (NEW entries, edge counts, the root marks, the release cascade): genesis' seal +
the seals that `sealBatchRenewed` replaced (`FvapiRef/Store/Seal.lean`). = `finish`, a walk of the
whole closure, when the previous set is exact (`FvapiProof.Store.LiveSeal`). -/

def finishLive (founder : String) (hash : Hash) (state : State) (data : CandidateData)
    (layout : RootLayout) (before : Option (AnyRecordRef × LiveSet)) (now : Nat) :
    Except ReadError SealedRoot := do
  if founder ≠ state.founder then throw (.corrupt .graph)
  let previous := before.map Prod.fst
  let live := (before.map Prod.snd).getD {}
  let (data, reference) ← data.putRecord hash .generation
    (generationValue founder state layout previous now)
  let (loaded, found) := traverseLive hash data.observe live addressKeyBudget {}
    [.enter (.record reference)] []
  let _ ← loaded
  let current := encodeCurrent (.object [("format", .str "fvapi.store.current.v1"),
    ("generation", refValue reference), ("number", .int state.generation)])
  return { state, data, layout, reference, current, frozenSelected := []
           live := live.advance found (some (objectKey (.record reference)))
             (previous.map fun old => objectKey (.record old))
           fresh := found.map LiveNew.key }

/-- `sealGenesis` with the genesis closure's live set (all keys NEW: `fresh` = the closure). -/
def sealGenesisLive (founder : String) (hash : Hash) (store : String) (now : Nat) :
    Except ReadError SealedRoot :=
  finishLive founder hash { store, founder, generation := 0, counters := {} } {} {} none now

/-- `checkpointChunks` with a part's block count read through `partSize` (scientist-22 F1: a
clean part's cached count on a cache hit; a miss — a dirty part, or any part at a kind's first
crossing after an open, whose map is empty — walks its item list); otherwise the same loop + tail.
-/
private def checkpointChunksCore (founder : String) (hash : Hash) (state : State)
    (authority : Head) (initial : CandidateData) (kind : IndexKind) (chunks : IndexChunks)
    (sizes : ChunkSizes) : Except ReadError (CandidateData × AnyRecordRef × IndexChunks) := do
  let source := Value.object [("operation", .int state.counters.operation),
    ("authority", headValue authority)]
  let mut data := initial
  let mut parts := chunks.parts
  let mut blocks : Array Block := #[]
  let mut count := 0
  for (bound, part) in chunks.parts.toList do
    let range : Range := ⟨count + 1, count + partSize sizes part, partSize sizes part⟩
    match part.ref with
    | some reference => blocks := blocks.push ⟨.checkpoint kind, range, reference⟩
    | none =>
      let (withChunk, reference) ← data.putRecord hash .indexChunk (.object [
        ("caller_id", .str founder), ("index", .str (indexName kind)),
        ("items", .arr (part.items.map (indexItemValue data.address)))])
      data := withChunk
      parts := parts.insert bound { part with ref := some reference }
      blocks := blocks.push ⟨.checkpoint kind, range, reference⟩
    count := count + partSize sizes part
  let head ← match buildDirectory founder hash (.checkpoint kind) blocks.toList with
    | .error _ => throw (.corrupt .graph)
    | .ok head => pure head
  data ← match head.root with
    | none => pure data
    | some directory => prepareDirectory founder hash data directory
  let (sealed, reference) ← data.putRecord hash .indexCheckpoint (.object [
    ("caller_id", .str founder), ("index", .str (indexName kind)), ("source", source),
    ("chunks", headValue head)])
  return (sealed, reference, { chunks with parts })

/-- A crossed kind's new size map = the final parts' counts (a part encoded at this crossing is
looked up or measured once more: its walk is the encode's). -/
def freshSizes (sizes : ChunkSizes) (parts : IndexParts) : ChunkSizes :=
  parts.foldl (init := ({} : ChunkSizes)) fun map _ part =>
    match part.ref with
    | some reference => map.insert reference.digest.hex (partSize sizes part)
    | none => map

/-- `refreshKindChunks` with the crossing's counts read through `partSize`. -/
private def refreshKindChunksCore (founder : String) (hash : Hash) (limits : Limits)
    (state : State) (authority : Head) (data : CandidateData) (kind : IndexKind)
    (view : IndexView) (chunks : IndexChunks) (sizes : ChunkSizes) (freshCount freshBytes : Nat) :
    Except ReadError (CandidateData × IndexView × IndexChunks) :=
  if state.counters.operation < view.covered then .error (.corrupt .graph)
  else
    let total := runningTail view freshCount freshBytes
    if limits.tailOperations < total.1 ∨ limits.tailBytes < total.2 then
      (checkpointChunksCore founder hash state authority data kind chunks sizes).map fun built =>
        (built.1, ⟨some built.2.1, state.counters.operation, 0, 0⟩, built.2.2)
    else .ok (data, { view with tailCount := total.1, tailBytes := total.2 }, chunks)

/-- `refreshViewsChunks` with the size cache (the kinds written out: one compiled symbol). -/
@[noinline]
def refreshViewsChunksCore (founder : String) (hash : Hash) (limits : Limits)
    (state : State) (authority : Head) (initial : CandidateData) (old : IndexViews)
    (side : IndexSidecar) (sizes : IndexSizes) (enc : Event → Value) (fresh : List Event) :
    Except ReadError (CandidateData × IndexViews × IndexSidecar) := do
  let freshCount := fresh.length
  let freshBytes := tailBytes enc fresh
  let step (acc : CandidateData × IndexViews × IndexSidecar) (kind : IndexKind) :=
    (refreshKindChunksCore founder hash limits state authority acc.1 kind (old.get kind)
      (acc.2.2.get kind) (sizes.get kind) freshCount freshBytes).map fun next =>
        (next.1, acc.2.1.set kind next.2.1, acc.2.2.set kind next.2.2)
  let acc ← step (initial, old, side) .entries
  let acc ← step acc .entryHeads
  let acc ← step acc .spec
  let acc ← step acc .digest
  let acc ← step acc .subject
  let acc ← step acc .rows
  let acc ← step acc .openMiss
  step acc .idempotency

/-- The size cache after a seal: a kind whose view holds a new checkpoint (it crossed) maps its
final parts' counts, any other kind keeps its map. Read from the views, so no second pass over the
batch's NEW events; either branch stays stored (`SizesStored`), the test decides garbage alone. -/
def sizesAfter (before root : SealedRoot) : IndexSizes :=
  let pick (kind : IndexKind) : ChunkSizes :=
    if (root.layout.views.get kind).checkpoint != (before.layout.views.get kind).checkpoint then
      freshSizes (before.sizes.get kind) (root.chunks.get kind).parts
    else before.sizes.get kind
  ⟨pick .entries, pick .entryHeads, pick .spec, pick .digest, pick .subject, pick .rows,
    pick .openMiss, pick .idempotency⟩

/-! ### The shipped seal (cost close C2)

`sealBatchRenewed` = `sealBatchPoints` on every reached root (`FvapiProof.Store.RenewSeal`): the
same appends with each new history node printed + hashed once (`renewDirectory`), its text put as it
is, and the live set walked + counted over what changed. -/

/-- `appendItemsSpine` + the nodes it wrote on a certified head. -/
private def appendItemsRenewed (founder : String) (hash : Hash) (generation : Nat)
    (initial : CandidateData) (old : Head) (stored : Bool) (values : List Value) :
    Except ReadError (CandidateData × Head × Bool × List NodeWrite) := do
  let mut data := initial
  let mut head := old
  let mut stored := stored
  let mut written : List NodeWrite := []
  for items in partitions values.length values do
    let first := head.count + 1
    let last := head.count + items.length
    let (withSegment, segment) ← data.putRecord hash .segment (.object [
      ("caller_id", .str founder), ("stream", streamValue head.stream),
      ("generation", .int generation), ("first", .int first), ("last", .int last),
      ("count", .int items.length), ("items", .arr items)])
    let block : Block := ⟨head.stream, ⟨first, last, items.length⟩, segment⟩
    if stored then
      match renewDirectory founder hash head block with
      | .error _ => throw (.corrupt .graph)
      | .ok (next, writes) =>
        data ← writes.foldlM (fun data write => data.putText write.ref write.bytes) withSegment
        head := next
        written := writes ++ written
    else
      match appendDirectory founder hash head [block] with
      | .error _ => throw (.corrupt .graph)
      | .ok next =>
        data ← match next.root with
          | none => throw (.corrupt .graph)
          | some directory => prepareDirectory founder hash withSegment directory
        head := next
        stored := true
  return (data, head, stored, written)

def NodeWrite.item (write : NodeWrite) : LiveNew :=
  ⟨objectKey (.record write.ref), .record write.ref, write.bytes, write.edges⟩

/-- `finishLive` over a previous root, with the nodes the appends wrote. -/
private def finishRenewed (founder : String) (hash : Hash) (state : State) (data : CandidateData)
    (layout : RootLayout) (before : SealedRoot) (written : List NodeWrite) (now : Nat) :
    Except ReadError SealedRoot := do
  if founder ≠ state.founder then throw (.corrupt .graph)
  let (data, reference) ← data.putRecord hash .generation
    (generationValue founder state layout (some before.reference) now)
  let known := written.map fun write =>
    before.live.renewal write.item (write.old.map fun old => objectKey (.record old))
  let (loaded, found) := traverseRenewed hash data.observe data.shareRef before.live known
    addressKeyBudget {} [.enter (.record reference)] []
  let _ ← loaded
  let current := encodeCurrent (.object [("format", .str "fvapi.store.current.v1"),
    ("generation", refValue reference), ("number", .int state.generation)])
  return { state, data, layout, reference, current, frozenSelected := []
           live := before.live.advanceRenewed found (objectKey (.record reference))
             (objectKey (.record before.reference))
           fresh := found.map fun renewal => renewal.item.key }

def sealBatchRenewed (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot := do
  let certified := founder == before.state.founder
  let events := state.authority.drop before.state.authority.length
  let revisions := state.revisions.drop before.state.revisions.length
  let (data, authority, writtenAuthority, first) ← appendItemsRenewed founder hash
    state.generation candidate before.layout.authority (certified && before.written.authority)
    (events.map (eventValue candidate.address))
  let (data, requests, writtenRequests, second) ← appendItemsRenewed founder hash
    state.generation data before.layout.requests (certified && before.written.requests)
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers, writtenAnswers, third) ← appendItemsRenewed founder hash
    state.generation data before.layout.answers (certified && before.written.answers)
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes, writtenChanges, fourth) ← appendItemsRenewed founder hash
    state.generation data before.layout.changes (certified && before.written.changes)
    (revisions.map fun row => refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views, chunks) ← refreshViewsChunksCore founder hash limits state authority data
    before.layout.views (before.chunks.extend before.state state) before.sizes
    (eventValue candidate.address) events
  let root ← finishRenewed founder hash state data
    ⟨authority, requests, answers, changes, views⟩ before (first ++ second ++ third ++ fourth) now
  let root := { root with
    gens := before.gens.extend events
    rows := before.rows.extend revisions
    written := ⟨writtenAuthority, writtenRequests, writtenAnswers, writtenChanges⟩
    chunks }
  return { root with
    sizes := sizesAfter before root
    positions := before.positions.extend revisions
    points := before.points.extend (StateDelta.of before.state state)
    basisIdx := (before.basisIdx.extend events).withHead state }

end Fvapi.Store
