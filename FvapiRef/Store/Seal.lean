import Fvapi.Store.Seal
import FvapiRef.Store.Prepare
import FvapiRef.Store.TraversalMemo

namespace Fvapi.Store

open Fvapi.Json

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
    let next ← match appendDirectory founder hash head [⟨head.stream,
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
    let next ← match appendDirectory founder hash head [⟨head.stream,
        ⟨first, last, chunk.length⟩, reference⟩] with
      | .error _ => throw (.corrupt .graph)
      | .ok next => pure next
    data ← match next.root with
      | none => throw (.corrupt .graph)
      | some directory => prepareDirectory founder hash withChunk directory
    head := next
  data.putRecord hash .indexCheckpoint (.object [("caller_id", .str founder),
    ("index", .str (indexName kind)), ("source", source), ("chunks", headValue head)])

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

/-- Store walks SW-N4: `appendItems` whose directory writes take the spine
writer while `stored` certifies the current head (the first write per uncertified head = the frozen
writer); every successful write leaves its head stored. -/
private def appendItemsSpine (founder : String) (hash : Hash) (generation : Nat)
    (initial : CandidateData) (old : Head) (stored : Bool) (values : List Value) :
    Except ReadError (CandidateData × Head × Bool) := do
  let mut data := initial
  let mut head := old
  let mut stored := stored
  for items in partitions values.length values do
    let first := head.count + 1
    let last := head.count + items.length
    let (withSegment, segment) ← data.putRecord hash .segment (.object [
      ("caller_id", .str founder), ("stream", streamValue head.stream),
      ("generation", .int generation), ("first", .int first), ("last", .int last),
      ("count", .int items.length), ("items", .arr items)])
    let next ← match appendDirectory founder hash head [⟨head.stream,
        ⟨first, last, items.length⟩, segment⟩] with
      | .error _ => throw (.corrupt .graph)
      | .ok next => pure next
    data ← match next.root with
      | none => throw (.corrupt .graph)
      | some directory =>
        if stored then prepareSpine founder hash withSegment directory
        else prepareDirectory founder hash withSegment directory
    head := next
    stored := true
  return (data, head, stored)

/-- Store walks SW-N4: `sealBatchIdx` with spine writes on the certified layout
heads (founder guard: only the store's own founder certifies); the sidecars as `sealBatchIdx`. -/
def sealBatchSpine (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot := do
  let certified := founder == before.state.founder
  let fresh := state.authority.drop before.state.authority.length
  let (data, authority, writtenAuthority) ← appendItemsSpine founder hash state.generation candidate
    before.layout.authority (certified && before.written.authority)
    (fresh.map (eventValue candidate.address))
  let (data, requests, writtenRequests) ← appendItemsSpine founder hash state.generation data
    before.layout.requests (certified && before.written.requests)
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers, writtenAnswers) ← appendItemsSpine founder hash state.generation data
    before.layout.answers (certified && before.written.answers)
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes, writtenChanges) ← appendItemsSpine founder hash state.generation data
    before.layout.changes (certified && before.written.changes)
    ((state.revisions.drop before.state.revisions.length).map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views) ← refreshViews founder hash limits state authority data before.layout.views
    (eventValue candidate.address) fresh
  let root ← finishLive founder hash state data ⟨authority, requests, answers, changes, views⟩
    (some (before.reference, before.live)) now
  return { root with
    gens := before.gens.extend (state.authority.drop before.state.authority.length)
    rows := before.rows.extend (state.revisions.drop before.state.revisions.length)
    written := ⟨writtenAuthority, writtenRequests, writtenAnswers, writtenChanges⟩ }

/-! Store walks SW-K2: this seal = `sealBatchSpine` with each kind's checkpoint built from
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
def sealBatchChunks (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot := do
  let certified := founder == before.state.founder
  let fresh := state.authority.drop before.state.authority.length
  let (data, authority, writtenAuthority) ← appendItemsSpine founder hash state.generation candidate
    before.layout.authority (certified && before.written.authority)
    (fresh.map (eventValue candidate.address))
  let (data, requests, writtenRequests) ← appendItemsSpine founder hash state.generation data
    before.layout.requests (certified && before.written.requests)
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers, writtenAnswers) ← appendItemsSpine founder hash state.generation data
    before.layout.answers (certified && before.written.answers)
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes, writtenChanges) ← appendItemsSpine founder hash state.generation data
    before.layout.changes (certified && before.written.changes)
    ((state.revisions.drop before.state.revisions.length).map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views, chunks) ← refreshViewsChunks founder hash limits state authority data
    before.layout.views (before.chunks.extend before.state state) (eventValue candidate.address)
    fresh
  let root ← finishLive founder hash state data ⟨authority, requests, answers, changes, views⟩
    (some (before.reference, before.live)) now
  return { root with
    gens := before.gens.extend (state.authority.drop before.state.authority.length)
    rows := before.rows.extend (state.revisions.drop before.state.revisions.length)
    written := ⟨writtenAuthority, writtenRequests, writtenAnswers, writtenChanges⟩
    chunks }

/-- `sealBatchChunks` with the crossing counts read through `before.sizes`. -/
def sealBatchChunksCore (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot := do
  let certified := founder == before.state.founder
  let fresh := state.authority.drop before.state.authority.length
  let (data, authority, writtenAuthority) ← appendItemsSpine founder hash state.generation candidate
    before.layout.authority (certified && before.written.authority)
    (fresh.map (eventValue candidate.address))
  let (data, requests, writtenRequests) ← appendItemsSpine founder hash state.generation data
    before.layout.requests (certified && before.written.requests)
    ((state.audits.drop before.state.audits.length).map fun audit =>
      refValue (data.address (.audit audit.ordinal)))
  let (data, answers, writtenAnswers) ← appendItemsSpine founder hash state.generation data
    before.layout.answers (certified && before.written.answers)
    ((state.answers.drop before.state.answers.length).map fun answer =>
      refValue (data.address (.answer answer.caller answer.id)))
  let (data, changes, writtenChanges) ← appendItemsSpine founder hash state.generation data
    before.layout.changes (certified && before.written.changes)
    ((state.revisions.drop before.state.revisions.length).map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let (data, views, chunks) ← refreshViewsChunksCore founder hash limits state authority data
    before.layout.views (before.chunks.extend before.state state) before.sizes
    (eventValue candidate.address) fresh
  let root ← finishLive founder hash state data ⟨authority, requests, answers, changes, views⟩
    (some (before.reference, before.live)) now
  return { root with
    gens := before.gens.extend (state.authority.drop before.state.authority.length)
    rows := before.rows.extend (state.revisions.drop before.state.revisions.length)
    written := ⟨writtenAuthority, writtenRequests, writtenAnswers, writtenChanges⟩
    chunks }

/-- SW-K2 seal layer: `sealBatchChunksCore` + the new size cache (shipped: `sealBatchPoints`). -/
def sealBatchChunksSized (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot :=
  (sealBatchChunksCore founder hash limits before state candidate now).map fun root =>
    { root with sizes := sizesAfter before root }

/-- Store walks SW-A3 seal layer (shipped: `sealBatchPoints`): `sealBatchChunksSized` + the
attempt-position sidecar extended by the batch's NEW revisions (`Hist.drop` = O(1 + NEW), SW-K8). -/
def sealBatchA3 (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot :=
  (sealBatchChunksSized founder hash limits before state candidate now).map fun root =>
    { root with
      positions := before.positions.extend (state.revisions.drop before.state.revisions.length) }

/-- Store walks section A: the shipped seal = `sealBatchA3` + the point sidecars extended by the
batch's NEW suffixes + SW-A5's basis index extended by the batch's NEW authority events (the new
committed group's points + the entry scalar) and moved to the batch's head (the last layer: later
section A rows extend `PointSidecars`). -/
def sealBatchPoints (founder : String) (hash : Hash) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) : Except ReadError SealedRoot :=
  (sealBatchA3 founder hash limits before state candidate now).map fun root =>
    { root with
      points := before.points.extend (StateDelta.of before.state state)
      basisIdx := (before.basisIdx.extend
        (state.authority.drop before.state.authority.length)).withHead state }

end Fvapi.Store
