import Fvapi.Store.Prepare
import Fvapi.Store.TraversalMemo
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
  /-- Store walks SW-N6a sidecars (writer-only; pins project them out). -/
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

private def partitions {α : Type} : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, values => values.take 1024 :: partitions fuel (values.drop 1024)

private def appendItems (founder : String) (hash : Hash) (generation : Nat)
    (initial : CandidateData) (old : Head) (values : List Value) :
    Except ReadError (CandidateData × Head) := do
  let mut data := initial
  let mut head := old
  for items in partitions values.length values do
    let first := head.count + 1
    let last := head.count + items.length
    let (withSegment, segment) ← data.putRecord hash .segment (.object [
      ("caller_id", .str founder), ("stream", streamValue head.stream),
      ("generation", .int generation), ("first", .int first), ("last", .int last),
      ("count", .int items.length), ("items", .arr items)])
    let next ← match appendDirectory founder head [⟨head.stream,
        ⟨first, last, items.length⟩, segment⟩] with
      | .error _ => throw (.corrupt .graph)
      | .ok next => pure next
    data ← match next.root with
      | none => throw (.corrupt .graph)
      | some directory => prepareDirectory founder hash withSegment directory
    head := next
  return (data, head)

private def buildCheckpoint (founder : String) (hash : Hash) (state : State)
    (authority : Head) (initial : CandidateData) (kind : IndexKind) :
    Except ReadError (CandidateData × AnyRecordRef) := do
  let source := Value.object [("operation", .int state.counters.operation),
    ("authority", headValue authority)]
  let items := index state kind
  let mut data := initial
  let mut head : Head := ⟨.checkpoint kind, 0, 0, none⟩
  for chunk in partitions items.length items do
    let first := head.count + 1
    let last := head.count + chunk.length
    let (withChunk, reference) ← data.putRecord hash .indexChunk (.object [
      ("caller_id", .str founder), ("index", .str (indexName kind)),
      ("items", .arr (chunk.map (indexItemValue data.address)))])
    let next ← match appendDirectory founder head [⟨head.stream,
        ⟨first, last, chunk.length⟩, reference⟩] with
      | .error _ => throw (.corrupt .graph)
      | .ok next => pure next
    data ← match next.root with
      | none => throw (.corrupt .graph)
      | some directory => prepareDirectory founder hash withChunk directory
    head := next
  data.putRecord hash .indexCheckpoint (.object [("caller_id", .str founder),
    ("index", .str (indexName kind)), ("source", source), ("chunks", headValue head)])

/-- A kind's tail after appending `freshCount` events of `freshBytes` printed bytes to its old tail:
the running totals (Tier B K3: only new events are sized, no tail list is built). -/
@[inline] def runningTail (view : IndexView) (freshCount freshBytes : Nat) : Nat × Nat :=
  (view.tailCount + freshCount, view.tailBytes + freshBytes)

/-- One kind's refreshed view: the running tail within limits, else a new checkpoint. -/
private def refreshKind (founder : String) (hash : Hash) (limits : Limits) (state : State)
    (authority : Head) (data : CandidateData) (kind : IndexKind) (view : IndexView)
    (freshCount freshBytes : Nat) : Except ReadError (CandidateData × IndexView) :=
  if state.counters.operation < view.covered then .error (.corrupt .graph)
  else
    let total := runningTail view freshCount freshBytes
    if limits.tailOperations < total.1 ∨ limits.tailBytes < total.2 then
      (buildCheckpoint founder hash state authority data kind).map fun built =>
        (built.1, ⟨some built.2, state.counters.operation, 0, 0⟩)
    else .ok (data, { view with tailCount := total.1, tailBytes := total.2 })

/-- Each kind's view from its OLD view + the batch's NEW authority events `fresh`, sized here once
under `enc` (M4 §9 R10: the NEW sizing belongs to the T1 region). The running total is exact only
when the OLD view is (`FvapiProof.Store.TierB.refreshViews_preserves`); startup checks every
stored view.
The M4 T1 cells observe this function as a region ⇒ its compiled symbol must survive: `noinline`
stops Lean's inliner, and the kinds are written out (= the `indexKinds` fold,
`FvapiProof.Store.TierB.refreshViews_fold`) because clang inlined the fold's thin wrapper into
both seals and `--gc-sections` dropped the symbol. -/
@[noinline]
private def refreshViews (founder : String) (hash : Hash) (limits : Limits) (state : State)
    (authority : Head) (initial : CandidateData) (old : IndexViews) (enc : Event → Value)
    (fresh : List Event) : Except ReadError (CandidateData × IndexViews) := do
  let freshCount := fresh.length
  let freshBytes := tailBytes enc fresh
  let step (acc : CandidateData × IndexViews) (kind : IndexKind) :=
    (refreshKind founder hash limits state authority acc.1 kind (old.get kind) freshCount
      freshBytes).map fun next => (next.1, acc.2.set kind next.2)
  let acc ← step (initial, old) .entries
  let acc ← step acc .entryHeads
  let acc ← step acc .spec
  let acc ← step acc .digest
  let acc ← step acc .subject
  let acc ← step acc .rows
  let acc ← step acc .openMiss
  step acc .idempotency

private def viewValue (view : IndexView) : Value :=
  .object ([("covered_operation", .int view.covered), ("tail_count", .int view.tailCount),
    ("tail_bytes", .int view.tailBytes)] ++ optionalValue "checkpoint" refValue view.checkpoint)

private def compatibility : Value := .object [("format", .str "fvapi.store.write.v1"),
  ("version", .int 1), ("requires", .arr []), ("namespace", .str "sha256-v1"),
  ("authority", .str "effects-v1"), ("history", .str "append1024-v1"),
  ("lock", .str "flock-v1"), ("commit", .str "root-last-v1")]

private def generationValue (founder : String) (state : State) (layout : RootLayout)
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

private def finish (founder : String) (hash : Hash) (state : State) (data : CandidateData)
    (layout : RootLayout) (previous : Option AnyRecordRef) (now : Nat) :
    Except ReadError SealedRoot := do
  if founder ≠ state.founder then throw (.corrupt .graph)
  let (data, reference) ← data.putRecord hash .generation
    (generationValue founder state layout previous now)
  let (loaded, selected) := visitList hash data.observe [] [.record reference]
  let _ ← loaded
  let current := encodeCurrent (.object [("format", .str "fvapi.store.current.v1"),
    ("generation", refValue reference), ("number", .int state.generation)])
  return { state, data, layout, reference, current, frozenSelected := selected }

def sealGenesis (founder : String) (hash : Hash) (store : String) (now : Nat) :
    Except ReadError SealedRoot :=
  finish founder hash { store, founder, generation := 0, counters := {} } {} {} none now

/-- One complete root, with old checkpoint sources retained and the exact authority suffix. -/
def sealBatch (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot := do
  let fresh := state.authority.drop before.state.authority.length
  let (data, authority) ← appendItems founder hash state.generation candidate
    before.layout.authority (fresh.map (eventValue candidate.address))
  let (data, requests) ← appendItems founder hash state.generation data before.layout.requests
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers) ← appendItems founder hash state.generation data before.layout.answers
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes) ← appendItems founder hash state.generation data before.layout.changes
    ((state.revisions.drop before.state.revisions.length).map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views) ← refreshViews founder hash limits state authority data before.layout.views
    (eventValue candidate.address) fresh
  finish founder hash state data ⟨authority, requests, answers, changes, views⟩
    (some before.reference) now

private def finishMemo (founder : String) (hash : Hash) (state : State) (data : CandidateData)
    (layout : RootLayout) (previous : Option AnyRecordRef) (now : Nat) (memo : DecodeMemo hash) :
    Except ReadError (SealedRoot × DecodeMemo hash) := do
  if founder ≠ state.founder then throw (.corrupt .graph)
  let (data, reference) ← data.putRecord hash .generation
    (generationValue founder state layout previous now)
  let ((loaded, selected), memo) := visitListMemo hash data.observe memo [.record reference]
  let _ ← loaded
  let current := encodeCurrent (.object [("format", .str "fvapi.store.current.v1"),
    ("generation", refValue reference), ("number", .int state.generation)])
  return ({ state, data, layout, reference, current, frozenSelected := selected }, memo)

private theorem map_fst_bind {α β γ : Type} (x : Except ReadError α)
    (f : α → Except ReadError β) (g : α → Except ReadError (β × γ))
    (h : ∀ a, (g a).map Prod.fst = f a) : (x >>= g).map Prod.fst = x >>= f := by
  cases x with
  | error => rfl
  | ok a => exact h a

private theorem finishMemo_fst (founder : String) (hash : Hash) (state : State)
    (data : CandidateData) (layout : RootLayout) (previous : Option AnyRecordRef) (now : Nat)
    (memo : DecodeMemo hash) :
    (finishMemo founder hash state data layout previous now memo).map Prod.fst =
      finish founder hash state data layout previous now := by
  unfold finishMemo finish
  by_cases same : founder = state.founder
  · subst same
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    apply map_fst_bind
    rintro ⟨data, reference⟩
    have visit := visitListMemo_fst hash data.observe memo [.record reference]
    rcases h : visitListMemo hash data.observe memo [.record reference] with
      ⟨⟨loaded, selected⟩, memo'⟩
    rw [h] at visit
    dsimp only at visit ⊢
    rw [← visit]
    cases loaded <;> rfl
  · simp only [ne_eq, same, not_false_eq_true, ↓reduceIte]
    rfl

/-- `sealBatch` with the decode memo threaded through its closure visit (`sealBatchMemo_fst`). -/
def sealBatchMemo (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) (memo : DecodeMemo hash) :
    Except ReadError (SealedRoot × DecodeMemo hash) := do
  let fresh := state.authority.drop before.state.authority.length
  let (data, authority) ← appendItems founder hash state.generation candidate
    before.layout.authority (fresh.map (eventValue candidate.address))
  let (data, requests) ← appendItems founder hash state.generation data before.layout.requests
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers) ← appendItems founder hash state.generation data before.layout.answers
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes) ← appendItems founder hash state.generation data before.layout.changes
    ((state.revisions.drop before.state.revisions.length).map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views) ← refreshViews founder hash limits state authority data before.layout.views
    (eventValue candidate.address) fresh
  finishMemo founder hash state data ⟨authority, requests, answers, changes, views⟩
    (some before.reference) now memo

theorem sealBatchMemo_fst (founder : String) (hash : Hash) (limits : Limits)
    (before : SealedRoot) (state : State) (candidate : CandidateData) (now : Nat)
    (memo : DecodeMemo hash) :
    (sealBatchMemo founder hash limits before state candidate now memo).map Prod.fst =
      sealBatch founder hash limits before state candidate now := by
  unfold sealBatchMemo sealBatch
  apply map_fst_bind; rintro ⟨data, authority⟩
  apply map_fst_bind; rintro ⟨data, requests⟩
  apply map_fst_bind; rintro ⟨data, answers⟩
  apply map_fst_bind; rintro ⟨data, changes⟩
  apply map_fst_bind; rintro ⟨data, views⟩
  exact finishMemo_fst founder hash state data ⟨authority, requests, answers, changes, views⟩
    (some before.reference) now memo

/-! Store walks SW-K1: the shipped seal. The frozen `finish` re-walked the new root's whole closure;
`finishLive` walks only keys outside the previous root's live set (`traverseLive`), then advances
the set (NEW entries, edge counts, the root marks, the release cascade). Refinement to `finish`
(ok/err, error, state/data/layout/reference/current) under the previous set's exactness =
`FvapiProof.Store.LiveSeal`. -/

private def finishLive (founder : String) (hash : Hash) (state : State) (data : CandidateData)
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

/-- `sealBatch` over `before`'s live set: the same appends + views, then `finishLive`. -/
def sealBatchLive (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot := do
  let fresh := state.authority.drop before.state.authority.length
  let (data, authority) ← appendItems founder hash state.generation candidate
    before.layout.authority (fresh.map (eventValue candidate.address))
  let (data, requests) ← appendItems founder hash state.generation data before.layout.requests
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers) ← appendItems founder hash state.generation data before.layout.answers
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes) ← appendItems founder hash state.generation data before.layout.changes
    ((state.revisions.drop before.state.revisions.length).map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views) ← refreshViews founder hash limits state authority data before.layout.views
    (eventValue candidate.address) fresh
  finishLive founder hash state data ⟨authority, requests, answers, changes, views⟩
    (some (before.reference, before.live)) now

/-- Store walks SW-N6a: `sealBatchLive` + the sidecars extended by the batch's NEW events and
revisions (chronological suffixes, `Hist.drop` = O(1 + NEW), SW-K8). -/
def sealBatchIdx (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot :=
  (sealBatchLive founder hash limits before state candidate now).map fun root =>
    { root with
      gens := before.gens.extend (state.authority.drop before.state.authority.length)
      rows := before.rows.extend (state.revisions.drop before.state.revisions.length) }

/-- Store walks SW-N4: `appendItems` over literal `sha256` whose directory writes take the spine
writer while `stored` certifies the current head (the first write per uncertified head = the frozen
writer); every successful write leaves its head stored. -/
private def appendItemsSpine (founder : String) (generation : Nat) (initial : CandidateData)
    (old : Head) (stored : Bool) (values : List Value) :
    Except ReadError (CandidateData × Head × Bool) := do
  let mut data := initial
  let mut head := old
  let mut stored := stored
  for items in partitions values.length values do
    let first := head.count + 1
    let last := head.count + items.length
    let (withSegment, segment) ← data.putRecord sha256 .segment (.object [
      ("caller_id", .str founder), ("stream", streamValue head.stream),
      ("generation", .int generation), ("first", .int first), ("last", .int last),
      ("count", .int items.length), ("items", .arr items)])
    let next ← match appendDirectory founder head [⟨head.stream,
        ⟨first, last, items.length⟩, segment⟩] with
      | .error _ => throw (.corrupt .graph)
      | .ok next => pure next
    data ← match next.root with
      | none => throw (.corrupt .graph)
      | some directory =>
        if stored then prepareSpine founder sha256 withSegment directory
        else prepareDirectory founder sha256 withSegment directory
    head := next
    stored := true
  return (data, head, stored)

/-- Store walks SW-N4: `sealBatchIdx` at literal `sha256` with spine writes on the certified layout
heads (founder guard: only the store's own founder certifies); the sidecars as `sealBatchIdx`. -/
def sealBatchSpine (founder : String) (limits : Limits) (before : SealedRoot) (state : State)
    (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot := do
  let certified := founder == before.state.founder
  let fresh := state.authority.drop before.state.authority.length
  let (data, authority, writtenAuthority) ← appendItemsSpine founder state.generation candidate
    before.layout.authority (certified && before.written.authority)
    (fresh.map (eventValue candidate.address))
  let (data, requests, writtenRequests) ← appendItemsSpine founder state.generation data
    before.layout.requests (certified && before.written.requests)
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers, writtenAnswers) ← appendItemsSpine founder state.generation data
    before.layout.answers (certified && before.written.answers)
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes, writtenChanges) ← appendItemsSpine founder state.generation data
    before.layout.changes (certified && before.written.changes)
    ((state.revisions.drop before.state.revisions.length).map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views) ← refreshViews founder sha256 limits state authority data before.layout.views
    (eventValue candidate.address) fresh
  let root ← finishLive founder sha256 state data ⟨authority, requests, answers, changes, views⟩
    (some (before.reference, before.live)) now
  return { root with
    gens := before.gens.extend (state.authority.drop before.state.authority.length)
    rows := before.rows.extend (state.revisions.drop before.state.revisions.length)
    written := ⟨writtenAuthority, writtenRequests, writtenAnswers, writtenChanges⟩ }

/-! Store walks SW-K2: the shipped seal = `sealBatchSpine` with each kind's checkpoint built from
its sidecar (`IndexParts`): the batch's edits land first; at a crossing only the parts changed since
the kind's covered checkpoint are encoded, every other part keeps its stored chunk, and the
directory is built once bottom-up + prepared once. -/

/-- `kind`'s checkpoint from its parts: changed parts → v2 chunks (content addresses), unchanged
parts → their stored refs; ordinals from the part lengths; one `buildDirectory` + one
`prepareDirectory`; every part clean after. -/
private def checkpointChunks (founder : String) (hash : Hash) (state : State) (authority : Head)
    (initial : CandidateData) (kind : IndexKind) (chunks : IndexChunks) :
    Except ReadError (CandidateData × AnyRecordRef × IndexChunks) := do
  let source := Value.object [("operation", .int state.counters.operation),
    ("authority", headValue authority)]
  let mut data := initial
  let mut parts := chunks.parts
  let mut blocks : Array Block := #[]
  let mut count := 0
  for (bound, part) in chunks.parts.toList do
    let range : Range := ⟨count + 1, count + part.items.length, part.items.length⟩
    match part.ref with
    | some reference => blocks := blocks.push ⟨.checkpoint kind, range, reference⟩
    | none =>
      let (withChunk, reference) ← data.putRecord hash .indexChunk (.object [
        ("caller_id", .str founder), ("index", .str (indexName kind)),
        ("items", .arr (part.items.map (indexItemValue data.address)))])
      data := withChunk
      parts := parts.insert bound { part with ref := some reference }
      blocks := blocks.push ⟨.checkpoint kind, range, reference⟩
    count := count + part.items.length
  let head ← match buildDirectory founder (.checkpoint kind) blocks.toList with
    | .error _ => throw (.corrupt .graph)
    | .ok head => pure head
  data ← match head.root with
    | none => pure data
    | some directory => prepareDirectory founder hash data directory
  let (sealed, reference) ← data.putRecord hash .indexCheckpoint (.object [
    ("caller_id", .str founder), ("index", .str (indexName kind)), ("source", source),
    ("chunks", headValue head)])
  return (sealed, reference, { chunks with parts })

/-- `refreshKind` over the kind's sidecar: the running tail within limits, else its checkpoint. -/
private def refreshKindChunks (founder : String) (hash : Hash) (limits : Limits) (state : State)
    (authority : Head) (data : CandidateData) (kind : IndexKind) (view : IndexView)
    (chunks : IndexChunks) (freshCount freshBytes : Nat) :
    Except ReadError (CandidateData × IndexView × IndexChunks) :=
  if state.counters.operation < view.covered then .error (.corrupt .graph)
  else
    let total := runningTail view freshCount freshBytes
    if limits.tailOperations < total.1 ∨ limits.tailBytes < total.2 then
      (checkpointChunks founder hash state authority data kind chunks).map fun built =>
        (built.1, ⟨some built.2.1, state.counters.operation, 0, 0⟩, built.2.2)
    else .ok (data, { view with tailCount := total.1, tailBytes := total.2 }, chunks)

/-- `refreshViews` over the sidecars (same NEW sizing; the kinds written out as there: the M4 T1
region keeps one compiled symbol). -/
@[noinline]
private def refreshViewsChunks (founder : String) (hash : Hash) (limits : Limits) (state : State)
    (authority : Head) (initial : CandidateData) (old : IndexViews) (side : IndexSidecar)
    (enc : Event → Value) (fresh : List Event) :
    Except ReadError (CandidateData × IndexViews × IndexSidecar) := do
  let freshCount := fresh.length
  let freshBytes := tailBytes enc fresh
  let step (acc : CandidateData × IndexViews × IndexSidecar) (kind : IndexKind) :=
    (refreshKindChunks founder hash limits state authority acc.1 kind (old.get kind)
      (acc.2.2.get kind) freshCount freshBytes).map fun next =>
        (next.1, acc.2.1.set kind next.2.1, acc.2.2.set kind next.2.2)
  let acc ← step (initial, old, side) .entries
  let acc ← step acc .entryHeads
  let acc ← step acc .spec
  let acc ← step acc .digest
  let acc ← step acc .subject
  let acc ← step acc .rows
  let acc ← step acc .openMiss
  step acc .idempotency

/-- `sealBatchSpine` with the SW-K2 views: the sidecars extended by the batch, then
`refreshViewsChunks`. -/
def sealBatchChunks (founder : String) (limits : Limits) (before : SealedRoot) (state : State)
    (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot := do
  let certified := founder == before.state.founder
  let fresh := state.authority.drop before.state.authority.length
  let (data, authority, writtenAuthority) ← appendItemsSpine founder state.generation candidate
    before.layout.authority (certified && before.written.authority)
    (fresh.map (eventValue candidate.address))
  let (data, requests, writtenRequests) ← appendItemsSpine founder state.generation data
    before.layout.requests (certified && before.written.requests)
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers, writtenAnswers) ← appendItemsSpine founder state.generation data
    before.layout.answers (certified && before.written.answers)
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes, writtenChanges) ← appendItemsSpine founder state.generation data
    before.layout.changes (certified && before.written.changes)
    ((state.revisions.drop before.state.revisions.length).map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views, chunks) ← refreshViewsChunks founder sha256 limits state authority data
    before.layout.views (before.chunks.extend before.state state) (eventValue candidate.address)
    fresh
  let root ← finishLive founder sha256 state data ⟨authority, requests, answers, changes, views⟩
    (some (before.reference, before.live)) now
  return { root with
    gens := before.gens.extend (state.authority.drop before.state.authority.length)
    rows := before.rows.extend (state.revisions.drop before.state.revisions.length)
    written := ⟨writtenAuthority, writtenRequests, writtenAnswers, writtenChanges⟩
    chunks }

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
  let head ← match buildDirectory founder (.checkpoint kind) blocks.toList with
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
private def refreshViewsChunksCore (founder : String) (hash : Hash) (limits : Limits)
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

/-- `sealBatchChunks` with the crossing counts read through `before.sizes`. -/
def sealBatchChunksCore (founder : String) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot := do
  let certified := founder == before.state.founder
  let fresh := state.authority.drop before.state.authority.length
  let (data, authority, writtenAuthority) ← appendItemsSpine founder state.generation candidate
    before.layout.authority (certified && before.written.authority)
    (fresh.map (eventValue candidate.address))
  let (data, requests, writtenRequests) ← appendItemsSpine founder state.generation data
    before.layout.requests (certified && before.written.requests)
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers, writtenAnswers) ← appendItemsSpine founder state.generation data
    before.layout.answers (certified && before.written.answers)
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes, writtenChanges) ← appendItemsSpine founder state.generation data
    before.layout.changes (certified && before.written.changes)
    ((state.revisions.drop before.state.revisions.length).map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views, chunks) ← refreshViewsChunksCore founder sha256 limits state authority data
    before.layout.views (before.chunks.extend before.state state) before.sizes
    (eventValue candidate.address) fresh
  let root ← finishLive founder sha256 state data ⟨authority, requests, answers, changes, views⟩
    (some (before.reference, before.live)) now
  return { root with
    gens := before.gens.extend (state.authority.drop before.state.authority.length)
    rows := before.rows.extend (state.revisions.drop before.state.revisions.length)
    written := ⟨writtenAuthority, writtenRequests, writtenAnswers, writtenChanges⟩
    chunks }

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

/-- SW-K2 seal layer: `sealBatchChunksCore` + the new size cache (shipped: `sealBatchPoints`). -/
def sealBatchChunksSized (founder : String) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot :=
  (sealBatchChunksCore founder limits before state candidate now).map fun root =>
    { root with sizes := sizesAfter before root }

/-- Store walks SW-A3 seal layer (shipped: `sealBatchPoints`): `sealBatchChunksSized` + the
attempt-position sidecar extended by the batch's NEW revisions (`Hist.drop` = O(1 + NEW), SW-K8). -/
def sealBatchA3 (founder : String) (limits : Limits) (before : SealedRoot) (state : State)
    (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot :=
  (sealBatchChunksSized founder limits before state candidate now).map fun root =>
    { root with
      positions := before.positions.extend (state.revisions.drop before.state.revisions.length) }

/-- Store walks section A: the shipped seal = `sealBatchA3` + the point sidecars extended by the
batch's NEW suffixes + SW-A5's basis index extended by the batch's NEW authority events (the new
committed group's points + the entry scalar) and moved to the batch's head (the last layer: later
section A rows extend `PointSidecars`). -/
def sealBatchPoints (founder : String) (limits : Limits) (before : SealedRoot) (state : State)
    (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot :=
  (sealBatchA3 founder limits before state candidate now).map fun root =>
    { root with
      points := before.points.extend (StateDelta.of before.state state)
      basisIdx := (before.basisIdx.extend
        (state.authority.drop before.state.authority.length)).withHead state }

end Fvapi.Store
