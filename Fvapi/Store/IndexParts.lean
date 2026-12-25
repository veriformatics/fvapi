import Fvapi.Store.GraphValues
import Std.Data.TreeMap

/-! Store walks SW-K2: each index kind's writer-only sidecar = its current ordered projection held
as a partition into parts (≤ 1,024 items each, at most one under 512 = E-A56 P23), each part
remembering the stored chunk it equals while unchanged. A batch applies its NEW entries, revisions
and origins as keyed edits; an edit touches one part + at most one neighbour. -/
namespace Fvapi.Store

open Fvapi.Json

/-- A total order on key atoms: absent < text < number. One index's keys hold one atom kind per
position (absent | text at open-miss positions), where this agrees with `AtomLess`. -/
def atomCompare : KeyAtom → KeyAtom → Ordering
  | .absent, .absent => .eq
  | .absent, _ => .lt
  | _, .absent => .gt
  | .text a, .text b => compare a b
  | .text _, .number _ => .lt
  | .number _, .text _ => .gt
  | .number a, .number b => compare a b

/-- Lexicographic `atomCompare` (core's `List.compareLex`: its order laws come with it); `[]`
(the first part's bound) precedes every index key. -/
abbrev keyCompare : List KeyAtom → List KeyAtom → Ordering := List.compareLex atomCompare

/-- One part: its items ascending by key; `ref` = the stored chunk holding exactly these items. -/
structure IndexPart where
  items : List IndexItem
  ref : Option AnyRecordRef := none
  deriving Repr

/-- Parts by bound: `[]` for the first, else the part's first item key. -/
abbrev IndexParts := Std.TreeMap (List KeyAtom) IndexPart keyCompare

structure IndexChunks where
  parts : IndexParts := {}
  /-- The bound of the one part holding fewer than 512 items, if any. -/
  short : Option (List KeyAtom) := none

inductive IndexEdit where
  /-- Insert unless an item holds its key. -/
  | insert (item : IndexItem)
  /-- Insert or replace the item at its key. -/
  | set (item : IndexItem)
  | erase (key : List KeyAtom)

def IndexEdit.key : IndexEdit → List KeyAtom
  | .insert item | .set item => indexKey item
  | .erase key => key

def findItem (key : List KeyAtom) : List IndexItem → Option IndexItem
  | [] => none
  | x :: xs => match keyCompare (indexKey x) key with
    | .lt => findItem key xs
    | .eq => some x
    | .gt => none

/-- `edit` on an ascending item list; `none` = no change. -/
def editItems (edit : IndexEdit) : List IndexItem → Option (List IndexItem)
  | [] => match edit with
    | .insert item | .set item => some [item]
    | .erase _ => none
  | x :: xs => match keyCompare (indexKey x) edit.key with
    | .lt => (editItems edit xs).map (x :: ·)
    | .eq => match edit with
      | .insert _ => none
      | .set item => if item = x then none else some (item :: xs)
      | .erase _ => some xs
    | .gt => match edit with
      | .insert item | .set item => some (item :: x :: xs)
      | .erase _ => none

/-- A nonempty part's canonical bound. -/
def partBound (first : Bool) (items : List IndexItem) : List KeyAtom :=
  if first then [] else (items.head?.map indexKey).getD []

def IndexChunks.find? (chunks : IndexChunks) (key : List KeyAtom) : Option IndexItem :=
  (chunks.parts.getEntryLE? key).bind fun (_, part) => findItem key part.items

/-- Re-insert the edited part (bound `bound`, already erased from `parts`) holding `items`, keeping
every part at 1–1,024 items with at most one under 512: split above 1,024; a second short part
merges with a neighbour (sum ≤ 1,024) or borrows to 512; an empty part leaves, the next part taking
the first bound. -/
def IndexChunks.settle (chunks : IndexChunks) (parts : IndexParts) (bound : List KeyAtom)
    (items : List IndexItem) : IndexChunks :=
  let first := bound.isEmpty
  let short := if chunks.short = some bound then none else chunks.short
  if items.isEmpty then
    match first, parts.getEntryGT? bound with
    | true, some (next, part) =>
      { parts := (parts.erase next).insert [] part
        short := if short = some next then some [] else short }
    | _, _ => { parts, short }
  else if 1024 < items.length then
    let left := items.take 512
    let right := items.drop 512
    { parts := (parts.insert (partBound first left) ⟨left, none⟩).insert
        (partBound false right) ⟨right, none⟩
      short }
  else if 512 ≤ items.length then
    { parts := parts.insert (partBound first items) ⟨items, none⟩, short }
  else
    let own := partBound first items
    match short with
    | none => { parts := parts.insert own ⟨items, none⟩, short := some own }
    | some other =>
      match parts.getEntryGT? bound, parts.getEntryLT? bound with
      | some (next, part), _ =>
        let rest := parts.erase next
        if items.length + part.items.length ≤ 1024 then
          let merged := items ++ part.items
          { parts := rest.insert own ⟨merged, none⟩
            short := if other = next then (if merged.length < 512 then some own else none)
              else some other }
        else
          let moved := 512 - items.length
          let kept := part.items.drop moved
          { parts := (rest.insert own ⟨items ++ part.items.take moved, none⟩).insert
              (partBound false kept) ⟨kept, none⟩
            short := some other }
      | none, some (previous, part) =>
        let rest := parts.erase previous
        if part.items.length + items.length ≤ 1024 then
          let merged := part.items ++ items
          { parts := rest.insert previous ⟨merged, none⟩
            short := if other = previous then (if merged.length < 512 then some previous else none)
              else some other }
        else
          let keep := part.items.length - (512 - items.length)
          let mine := part.items.drop keep ++ items
          { parts := (rest.insert previous ⟨part.items.take keep, none⟩).insert
              (partBound false mine) ⟨mine, none⟩
            short := some other }
      | none, none => { parts := parts.insert own ⟨items, none⟩, short := some own }

def IndexChunks.apply (chunks : IndexChunks) (edit : IndexEdit) : IndexChunks :=
  match chunks.parts.getEntryLE? edit.key with
  | none => match edit with
    | .insert item | .set item =>
      { parts := chunks.parts.insert [] ⟨[item], none⟩, short := some [] }
    | .erase _ => chunks
  | some (bound, part) => match editItems edit part.items with
    | none => chunks
    | some items => chunks.settle (chunks.parts.erase bound) bound items

/-- A NEW entry's effect on `kind` (`indexCandidates` per entry; heads keep the highest
revision). -/
def IndexChunks.applyEntry (kind : IndexKind) (chunks : IndexChunks) (entry : Entry) :
    IndexChunks :=
  match kind with
  | .entries => chunks.apply (.insert (.entry entry.identity))
  | .entryHeads =>
    match chunks.find? [.text entry.identity.id] with
    | some (.entryHead old) =>
      if old.revision ≤ entry.identity.revision then chunks.apply (.set (.entryHead entry.identity))
      else chunks
    | _ => chunks.apply (.set (.entryHead entry.identity))
  | .spec => (arrayAt entry.payload "targets").foldl (fun chunks target =>
      chunks.apply (.insert (.spec (textAt target "spec_id") entry.identity))) chunks
  | .digest => (arrayAt entry.payload "targets").foldl (fun chunks target =>
      chunks.apply (.insert (.digest (textAt target "statement_digest") entry.identity))) chunks
  | .subject =>
    match (member (field entry.payload "subject") "artifact_sha256").bind Value.asStr? with
    | some hash => chunks.apply (.insert (.subject hash entry.identity))
    | none => chunks
  | _ => chunks

/-- A NEW row revision's effect: rows = the newest revision; open misses = the row's item while
open, removed when the row it names closes. -/
def IndexChunks.applyRow (kind : IndexKind) (chunks : IndexChunks) (row : Row) : IndexChunks :=
  match kind with
  | .rows => chunks.apply (.set (.row row.caller row.id row.revision))
  | .openMiss =>
    if row.origin.kind = .miss then
      let item := IndexItem.openMiss row.caller row.origin.keys row.id row.revision
      if row.state = .queued ∨ row.state = .beingProved then chunks.apply (.set item)
      else match chunks.find? (indexKey item) with
        | some (.openMiss _ _ id _) =>
          if id = row.id then chunks.apply (.erase (indexKey item)) else chunks
        | _ => chunks
    else chunks
  | _ => chunks

/-- A NEW origin's effect: a request's idempotency key binds its first origin. -/
def IndexChunks.applyOrigin (kind : IndexKind) (chunks : IndexChunks) (origin : Origin) :
    IndexChunks :=
  match kind, origin.kind, origin.idempotency with
  | .idempotency, .request, some key =>
    chunks.apply (.insert (.idempotency origin.caller key origin.id))
  | _, _, _ => chunks

def IndexChunks.flatten (chunks : IndexChunks) : List IndexItem :=
  chunks.parts.toList.flatMap fun entry => entry.2.items

/-- E-A56 P23 + the sidecar's canonical bounds and `short` record. -/
def IndexChunks.wellFormed (chunks : IndexChunks) : Bool :=
  let entries := chunks.parts.toList
  let sizes := entries.map fun entry => entry.2.items.length
  sizes.all (fun n => 0 < n && n ≤ 1024) && (sizes.filter (· < 512)).length ≤ 1 &&
    (entries.zipIdx.all fun (entry, i) => entry.1 == partBound (i == 0) entry.2.items) &&
    chunks.short == (entries.find? fun entry => entry.2.items.length < 512).map Prod.fst

/-- The 8 kinds' sidecars. -/
structure IndexSidecar where
  entries : IndexChunks := {}
  entryHeads : IndexChunks := {}
  spec : IndexChunks := {}
  digest : IndexChunks := {}
  subject : IndexChunks := {}
  rows : IndexChunks := {}
  openMiss : IndexChunks := {}
  idempotency : IndexChunks := {}

def IndexSidecar.get (side : IndexSidecar) : IndexKind → IndexChunks
  | .entries => side.entries | .entryHeads => side.entryHeads | .spec => side.spec
  | .digest => side.digest | .subject => side.subject | .rows => side.rows
  | .openMiss => side.openMiss | .idempotency => side.idempotency

def IndexSidecar.set (side : IndexSidecar) (kind : IndexKind) (chunks : IndexChunks) :
    IndexSidecar :=
  match kind with
  | .entries => { side with entries := chunks } | .entryHeads => { side with entryHeads := chunks }
  | .spec => { side with spec := chunks } | .digest => { side with digest := chunks }
  | .subject => { side with subject := chunks } | .rows => { side with rows := chunks }
  | .openMiss => { side with openMiss := chunks }
  | .idempotency => { side with idempotency := chunks }

/-- One kind's sidecar after chronological NEW entries, revisions and origins. -/
def IndexChunks.extend (kind : IndexKind) (chunks : IndexChunks) (entries : List Entry)
    (rows : List Row) (origins : List Origin) : IndexChunks :=
  origins.foldl (applyOrigin kind) (rows.foldl (applyRow kind) (entries.foldl (applyEntry kind)
    chunks))

/-- Every kind's sidecar after the batch from `before` to `state` (NEW suffixes, SW-K8
O(1 + NEW)). -/
def IndexSidecar.extend (side : IndexSidecar) (before state : State) : IndexSidecar :=
  let entries := state.entries.drop before.entries.length
  let rows := state.revisions.drop before.revisions.length
  let origins := state.origins.drop before.origins.length
  indexKinds.foldl (fun side kind =>
    side.set kind ((side.get kind).extend kind entries rows origins)) side

/-- A kind's covered partition: the checkpoint's items sliced by its chunk directory's blocks
(counts + refs), every part clean. -/
def IndexChunks.ofCovered (items : List IndexItem) (blocks : List Block) : IndexChunks :=
  let rec go : List Block → Bool → List IndexItem → IndexChunks → IndexChunks
    | [], _, _, acc => acc
    | block :: rest, first, items, acc =>
      let part := items.take block.range.count
      let bound := partBound first part
      go rest false (items.drop block.range.count)
        { parts := acc.parts.insert bound ⟨part, some block.ref⟩
          short := if part.length < 512 then some bound else acc.short }
  go blocks true items {}

/-- Startup (both routes): the covered partition of the kind's selected checkpoint, then the
effects after its covered prefix = the writer's exact edit sequence since that checkpoint. -/
def IndexChunks.ofStartup (kind : IndexKind) (state : State) (covered : Nat)
    (blocks : List Block) : IndexChunks :=
  let restricted := restrict state covered
  (IndexChunks.ofCovered (index restricted kind) blocks).extend kind
    (state.entries.drop restricted.entries.length)
    (state.revisions.drop restricted.revisions.length)
    (state.origins.drop restricted.origins.length)

end Fvapi.Store
