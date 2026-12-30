import Fvapi.Store.Views
import Fvapi.Store.NodeText

/-! P18–P20: bounded append directory, independent summaries + selected subtree sharing. -/
namespace Fvapi.Store

inductive Stream where
  | authority | requests | answers | changes
  | attempts (caller row : String)
  | evidence (entry : EntryId)
  | checkpoint (index : IndexKind)
  deriving Repr, DecidableEq

structure Range where
  first : Nat
  last : Nat
  count : Nat
  deriving Repr, DecidableEq

def Range.Valid (r : Range) : Prop := 0 < r.first ∧ r.first ≤ r.last ∧
  r.last ≤ maxNumber ∧ 0 < r.count ∧ r.count ≤ maxNumber ∧ r.last + 1 = r.first + r.count

instance historyRangeValidDecidable (range : Range) : Decidable range.Valid := by
  unfold Range.Valid
  infer_instance

/-- Authority items are effects; its physical descriptor uses the same range/count interface. -/
structure Block where
  stream : Stream
  range : Range
  ref : AnyRecordRef
  deriving Repr, DecidableEq

inductive Directory where
  | leaf (ref : RecordRef .historyNode) (stream : Stream) (summary : Range) (blocks : List Block)
  | branch (ref : RecordRef .historyNode) (stream : Stream) (summary : Range)
      (level blocks : Nat) (children : List Directory)
  deriving Repr

def Directory.ref : Directory → RecordRef .historyNode
  | .leaf ref _ _ _ => ref | .branch ref _ _ _ _ _ => ref

def Directory.stream : Directory → Stream
  | .leaf _ stream _ _ => stream | .branch _ stream _ _ _ _ => stream

def Directory.range : Directory → Range
  | .leaf _ _ range _ => range | .branch _ _ range _ _ _ => range

def Directory.level : Directory → Nat
  | .leaf _ _ _ _ => 0 | .branch _ _ _ level _ _ => level

def Directory.blocks : Directory → Nat
  | .leaf _ _ _ blocks => blocks.length | .branch _ _ _ _ blocks _ => blocks

def Directory.flatten : Directory → List Block
  | .leaf _ _ _ blocks => blocks
  | .branch _ _ _ _ _ children => children.flatMap Directory.flatten

def AdjacentRanges : List Range → Prop
  | [] | [_] => True
  | a :: b :: rest => a.last + 1 = b.first ∧ AdjacentRanges (b :: rest)

def RangesExact (parent : Range) (children : List Range) : Prop :=
  children ≠ [] ∧ parent.Valid ∧ (∀ child ∈ children, child.Valid) ∧
  (children.head?.map Range.first) = some parent.first ∧
  (children.getLast?.map Range.last) = some parent.last ∧
  (children.map Range.count).sum = parent.count ∧ AdjacentRanges children

def blockCapacity (level : Nat) : Nat := 128 ^ (level + 1)

structure Head where
  stream : Stream
  count : Nat
  blocks : Nat
  root : Option Directory
  deriving Repr

def entryValue (r : EntryId) : Fvapi.Json.Value :=
  jsonObject [("id", .str r.id), ("revision", .int r.revision)]

def indexName : IndexKind → String
  | .entries => "entries" | .entryHeads => "entry-heads" | .spec => "spec"
  | .digest => "digest" | .subject => "subject" | .rows => "rows"
  | .openMiss => "open-miss" | .idempotency => "idempotency"

def streamValue : Stream → Fvapi.Json.Value
  | .authority => jsonObject [("name", .str "authority")]
  | .requests => jsonObject [("name", .str "requests")]
  | .answers => jsonObject [("name", .str "answers")]
  | .changes => jsonObject [("name", .str "changes")]
  | .attempts caller row => jsonObject [("name", .str "attempts"),
      ("caller_id", .str caller), ("row", .str row)]
  | .evidence entry => jsonObject [("name", .str "evidence"), ("entry", entryValue entry)]
  | .checkpoint index => jsonObject [("name", .str "checkpoint"), ("index", .str (indexName index))]

private def summary (ranges : List Range) : Range :=
  ⟨(ranges.head?.map Range.first).getD 0, (ranges.getLast?.map Range.last).getD 0,
    (ranges.map Range.count).sum⟩

private def rangeEdge (range : Range) (blocks : Nat) (ref : AnyRecordRef) : NodeEdge :=
  ⟨range.first, range.last, range.count, blocks, ref⟩

private def rangeText (caller : String) (stream : Stream) (range : Range) (level blocks : Nat)
    (edges : List NodeEdge) : Bytes :=
  nodeText caller (streamValue stream) level range.first range.last range.count blocks edges

private def nodeRef (caller : String) (hash : Hash) (stream : Stream) (range : Range)
    (level blocks : Nat) (edges : List NodeEdge) : RecordRef .historyNode :=
  let bytes := rangeText caller stream range level blocks edges
  ⟨hash bytes, bytes.size⟩

private def leaf (caller : String) (hash : Hash) (stream : Stream) (blocks : List Block) :
    Directory :=
  let range := summary (blocks.map Block.range)
  .leaf (nodeRef caller hash stream range 0 blocks.length
    (blocks.map fun block => rangeEdge block.range 1 block.ref)) stream range blocks

private def branch (caller : String) (hash : Hash) (stream : Stream) (level : Nat)
    (children : List Directory) : Directory :=
  let range := summary (children.map Directory.range)
  let blocks := (children.map Directory.blocks).sum
  .branch (nodeRef caller hash stream range level blocks (children.map fun child =>
    rangeEdge child.range child.blocks child.ref.erase)) stream range level blocks children

private def appendNode (caller : String) (hash : Hash) : Nat → Directory → Block →
    Except Error (Directory × Option Directory)
  | 0, _, _ => .error .invalid
  | _ + 1, old@(.leaf _ stream _ blocks), block =>
    if blocks.length < 128 then .ok (leaf caller hash stream (blocks ++ [block]), none)
    else .ok (old, some (leaf caller hash stream [block]))
  | fuel + 1, old@(.branch _ stream _ level _ children), block => do
    let last ← require children.getLast?
    let (last, sibling) ← appendNode caller hash fuel last block
    match sibling with
    | none => return (branch caller hash stream level (children.dropLast ++ [last]), none)
    | some sibling =>
      if children.length < 128 then
        return (branch caller hash stream level (children.dropLast ++ [last, sibling]), none)
      else return (old, some (branch caller hash stream level [sibling]))

private def appendBlock (caller : String) (hash : Hash) (head : Head) (block : Block) :
    Except Error Head := do
  if block.stream ≠ head.stream ∨ block.range.first ≠ head.count + 1 ∨
      ¬ block.range.Valid ∨ ¬ block.ref.Valid ∨
      block.ref.kind ≠ (match head.stream with
        | .checkpoint _ => .indexChunk | _ => .segment) ∨
      maxNumber < head.blocks + 1 ∨ maxNumber < head.count + block.range.count then
    throw .invalid
  let root ← match head.root with
    | none => pure (leaf caller hash head.stream [block])
    | some old => do
      let (next, sibling) ← appendNode caller hash 8 old block
      match sibling with
      | none => pure next
      | some sibling =>
        if 7 ≤ old.level then throw .invalid
        pure (branch caller hash head.stream (old.level + 1) [next, sibling])
  return ⟨head.stream, head.count + block.range.count, head.blocks + 1, some root⟩

/-- The unchanged left subtrees keep their exact old references; only the right spine is rebuilt. -/
def appendDirectory (caller : String) (hash : Hash) (old : Head) (added : List Block) :
    Except Error Head :=
  added.foldlM (appendBlock caller hash) old

/-! The same append with each new node's text beside it, so that the writer neither prints nor
hashes the node again and the live set takes its references from here. -/

/-- A node that an append has made: its reference, its text, its children's references + the old
node whose place it takes (none = a new sibling or a new root). -/
structure NodeWrite where
  ref : AnyRecordRef
  bytes : Bytes
  edges : List ObjectRef
  old : Option AnyRecordRef

/-- `leaf` + its text. -/
private def leafWrite (caller : String) (hash : Hash) (stream : Stream) (blocks : List Block)
    (old : Option AnyRecordRef) : Directory × NodeWrite :=
  let range := summary (blocks.map Block.range)
  let bytes := rangeText caller stream range 0 blocks.length
    (blocks.map fun block => rangeEdge block.range 1 block.ref)
  let ref : RecordRef .historyNode := ⟨hash bytes, bytes.size⟩
  (.leaf ref stream range blocks,
    ⟨ref.erase, bytes, blocks.map fun block => .record block.ref, old⟩)

/-- `branch` + its text, over the children `kept` of an old node, then those that the append `made`.
A kept child is full (`PackedChildren`): the level tells how many blocks it holds. A leaf counts its
own list, which would walk every block of the stream at each commit. -/
private def branchWrite (caller : String) (hash : Hash) (stream : Stream) (level : Nat)
    (kept made : List Directory) (old : Option AnyRecordRef) : Directory × NodeWrite :=
  let children := kept ++ made
  let range := summary (children.map Directory.range)
  let full := blockCapacity (level - 1)
  let blocks := kept.length * full + (made.map Directory.blocks).sum
  let bytes := rangeText caller stream range level blocks
    (kept.map (fun child => rangeEdge child.range full child.ref.erase) ++
      made.map fun child => rangeEdge child.range child.blocks child.ref.erase)
  let ref : RecordRef .historyNode := ⟨hash bytes, bytes.size⟩
  (.branch ref stream range level blocks children,
    ⟨ref.erase, bytes, children.map fun child => .record child.ref.erase, old⟩)

/-- `appendNode` + the nodes it made, children before parents. -/
private def renewNode (caller : String) (hash : Hash) : Nat → Directory → Block →
    Except Error (Directory × Option Directory × List NodeWrite)
  | 0, _, _ => .error .invalid
  | _ + 1, old@(.leaf ref stream _ blocks), block =>
    if blocks.length < 128 then
      let (next, write) := leafWrite caller hash stream (blocks ++ [block]) (some ref.erase)
      .ok (next, none, [write])
    else
      let (next, write) := leafWrite caller hash stream [block] none
      .ok (old, some next, [write])
  | fuel + 1, old@(.branch ref stream _ level _ children), block => do
    let last ← require children.getLast?
    let (last, sibling, writes) ← renewNode caller hash fuel last block
    match sibling with
    | none =>
      let (next, write) := branchWrite caller hash stream level children.dropLast [last]
        (some ref.erase)
      return (next, none, writes ++ [write])
    | some sibling =>
      if children.length < 128 then
        let (next, write) := branchWrite caller hash stream level children.dropLast
          [last, sibling] (some ref.erase)
        return (next, none, writes ++ [write])
      else
        let (next, write) := branchWrite caller hash stream level [] [sibling] none
        return (old, some next, writes ++ [write])

/-- `appendDirectory` of one block + the nodes it made, children before parents. -/
def renewDirectory (caller : String) (hash : Hash) (head : Head) (block : Block) :
    Except Error (Head × List NodeWrite) := do
  if block.stream ≠ head.stream ∨ block.range.first ≠ head.count + 1 ∨
      ¬ block.range.Valid ∨ ¬ block.ref.Valid ∨
      block.ref.kind ≠ (match head.stream with
        | .checkpoint _ => .indexChunk | _ => .segment) ∨
      maxNumber < head.blocks + 1 ∨ maxNumber < head.count + block.range.count then
    throw .invalid
  let (root, writes) ← match head.root with
    | none =>
      let (next, write) := leafWrite caller hash head.stream [block] none
      pure (next, [write])
    | some old => do
      let (next, sibling, writes) ← renewNode caller hash 8 old block
      match sibling with
      | none => pure (next, writes)
      | some sibling =>
        if 7 ≤ old.level then throw .invalid
        let (next, write) := branchWrite caller hash head.stream (old.level + 1) []
          [next, sibling] none
        pure (next, writes ++ [write])
  return (⟨head.stream, head.count + block.range.count, head.blocks + 1, some root⟩, writes)

/-- Consecutive groups of 128 (the last may be shorter); `fuel` = the list length suffices. -/
private def nodeGroups {α : Type} : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, values => values.take 128 :: nodeGroups fuel (values.drop 128)

/-- One branch level per pass over the nodes of `level` until a single root remains (eight levels
cover every head within `maxNumber` blocks). -/
private def buildLevels (caller : String) (hash : Hash) (stream : Stream) :
    Nat → Nat → List Directory → Option Directory
  | _, _, [] => none
  | _, _, [node] => some node
  | 0, _, _ => none
  | fuel + 1, level, nodes => buildLevels caller hash stream fuel (level + 1)
      ((nodeGroups nodes.length nodes).map (branch caller hash stream (level + 1)))

/-- `appendBlock`'s guard for `block` after `count` items in `total` blocks. -/
private def blockFits (stream : Stream) (count total : Nat) (block : Block) : Prop :=
  block.stream = stream ∧ block.range.first = count + 1 ∧ block.range.Valid ∧
    block.ref.Valid ∧
    block.ref.kind = (match stream with | .checkpoint _ => .indexChunk | _ => .segment) ∧
    total + 1 ≤ maxNumber ∧ count + block.range.count ≤ maxNumber

private instance blockFitsDecidable (stream : Stream) (count total : Nat) (block : Block) :
    Decidable (blockFits stream count total block) := by
  unfold blockFits
  infer_instance

/-- `appendBlock`'s guards over the running item count + block total: the final pair, else
`invalid` at the first block they refuse. -/
private def guardBlocks (stream : Stream) : Nat → Nat → List Block → Except Error (Nat × Nat)
  | count, total, [] => .ok (count, total)
  | count, total, block :: rest =>
    if blockFits stream count total block then
      guardBlocks stream (count + block.range.count) (total + 1) rest
    else .error .invalid

/-- Store walks SW-K2: the packed directory over `blocks` built once, bottom-up (leaves of 128
blocks, then 128 children per branch), each node constructed once = `appendDirectory caller hash
⟨stream, 0, 0, none⟩ blocks` (`FvapiProof.Store.K2Directory`), incl. `appendBlock`'s guards over
the running counts. -/
def buildDirectory (caller : String) (hash : Hash) (stream : Stream) (blocks : List Block) :
    Except Error Head := do
  let (count, total) ← guardBlocks stream 0 0 blocks
  match buildLevels caller hash stream 8 0
      ((nodeGroups blocks.length blocks).map (leaf caller hash stream)) with
  | none => return ⟨stream, 0, 0, none⟩
  | some root => if 7 < root.level then throw .invalid else return ⟨stream, count, total, some root⟩

end Fvapi.Store
