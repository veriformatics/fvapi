import Fvapi.Store.Views
import Fvapi.Store.Objects

/-! P18–P20: bounded append directory, independent summaries + selected subtree sharing. -/
namespace Fvapi.Store

inductive Stream where
  | authority | requests | answers | changes
  | attempts (caller row : String)
  | evidence (entry : EntryId)
  | checkpoint (index : IndexKind)
  deriving Repr, DecidableEq

def Stream.Valid : Stream → Prop
  | .attempts caller row => ScalarDenotes .token (.str caller) ∧ Hex 32 row
  | .evidence entry => entryIdValid entry
  | _ => True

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

structure Segment where
  stream : Stream
  range : Range
  items : List AnyRecordRef
  ref : AnyRecordRef
  deriving Repr, DecidableEq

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

def blockCapacity (level : Nat) : Nat := 1024 ^ (level + 1)

/-- Every non-rightmost child is full; rightmost shape is checked recursively. -/
def PackedChildren (children : List Directory) : Prop :=
  ∀ child ∈ children.dropLast, child.blocks = blockCapacity child.level

inductive Directory.Valid : Directory → Prop
  | leaf {ref : RecordRef .historyNode} {stream : Stream} {summary : Range} {blocks : List Block} :
      ref.erase.Valid → 0 < blocks.length → blocks.length ≤ 1024 →
      RangesExact summary (blocks.map Block.range) →
      (∀ block ∈ blocks, block.stream = stream ∧ block.ref.Valid ∧
        (match stream with
         | .checkpoint _ => block.ref.kind = .indexChunk
         | _ => block.ref.kind = .segment)) →
      Directory.Valid (.leaf ref stream summary blocks)
  | branch {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
      {level blocks : Nat} {children : List Directory} :
      ref.erase.Valid → 0 < level → level ≤ 5 →
      0 < children.length → children.length ≤ 1024 →
      (∀ child ∈ children, Directory.Valid child) →
      (∀ child ∈ children, child.stream = stream ∧ child.level + 1 = level) →
      RangesExact summary (children.map Directory.range) →
      blocks = (children.map Directory.blocks).sum → PackedChildren children →
      blocks ≤ blockCapacity level →
      Directory.Valid (.branch ref stream summary level blocks children)

def Directory.RootValid (d : Directory) : Prop := d.Valid ∧
  d.range.first = 1 ∧ d.blocks ≤ maxNumber ∧
  (d.level = 0 ∨ 1024 ^ d.level < d.blocks) ∧
  (match d with | .branch _ _ _ _ _ children => 2 ≤ children.length | _ => True)

structure Head where
  stream : Stream
  count : Nat
  blocks : Nat
  root : Option Directory
  deriving Repr

def Head.Valid (h : Head) : Prop := h.stream.Valid ∧
  ((h.root = none ∧ h.count = 0 ∧ h.blocks = 0) ∨
    ∃ d, h.root = some d ∧ d.RootValid ∧ d.stream = h.stream ∧
      h.count = d.range.count ∧ h.blocks = d.blocks)

/-- Block-ordinal ranges of selected directory objects, separate from item ranges. -/
def directoryObjects (offset : Nat) : Directory → List (Nat × Nat × RecordRef .historyNode)
  | .leaf ref _ _ blocks => [(offset, offset + blocks.length, ref)]
  | .branch ref _ _ _ blocks children =>
      (offset, offset + blocks, ref) ::
        (children.foldl (fun (acc : Nat × List (Nat × Nat × RecordRef .historyNode)) child =>
          (acc.1 + child.blocks, acc.2 ++ directoryObjects acc.1 child)) (offset, [])).2

def SpineShared (old new : Directory) : Prop :=
  ∀ object ∈ directoryObjects 0 old, object.2.1 < old.blocks →
    object ∈ directoryObjects 0 new

/-- Append affects the last path; full left subtrees keep their exact references. -/
def AppendDirectory (old new : Head) (added : List Block) : Prop :=
  old.Valid ∧ new.Valid ∧ old.stream = new.stream ∧
  (old.root.toList.flatMap Directory.flatten) ++ added =
    new.root.toList.flatMap Directory.flatten ∧
  (∀ a ∈ added, a.stream = old.stream) ∧
  (∀ before ∈ old.root, ∀ after ∈ new.root, SpineShared before after)

inductive Seek (position : Nat) : Directory → List (RecordRef .historyNode) → Block → Prop
  | leaf {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
      {blocks : List Block} {block : Block} : block ∈ blocks →
      block.range.first ≤ position → position ≤ block.range.last →
      Seek position (.leaf ref stream summary blocks) [ref] block
  | branch {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
      {level blocks : Nat} {children : List Directory} {child : Directory}
      {path : List (RecordRef .historyNode)} {block : Block} :
      child ∈ children → child.range.first ≤ position → position ≤ child.range.last →
      Seek position child path block →
      Seek position (.branch ref stream summary level blocks children) (ref :: path) block

/-- Exact requested ordinal intersection, then emitted-record/byte costs remain separate. -/
def RangeBlocks (d : Directory) (first last : Nat) (blocks : List Block) : Prop :=
  blocks = d.flatten.filter (fun b => decide (b.range.first ≤ last ∧ first ≤ b.range.last))

private def seekNode : Nat → Directory → Nat →
    Option (List (RecordRef .historyNode) × Block)
  | 0, _, _ => none
  | _ + 1, .leaf ref _ _ blocks, position =>
    (blocks.find? fun block => block.range.first ≤ position && position ≤ block.range.last).map
      (fun block => ([ref], block))
  | fuel + 1, .branch ref _ _ _ _ children, position =>
    (children.find? fun child =>
      child.range.first ≤ position && position ≤ child.range.last).bind fun child =>
        (seekNode fuel child position).map fun (path, block) => (ref :: path, block)

def seek (directory : Directory) (position : Nat) :
    Option (List (RecordRef .historyNode) × Block) :=
  seekNode (directory.level + 1) directory position

def rangeValue (range : Range) (blocks : Nat) (ref : AnyRecordRef) : Fvapi.Json.Value :=
  jsonObject [("first", .int range.first), ("last", .int range.last),
    ("count", .int range.count), ("blocks", .int blocks), ("object", refValue ref)]

private def streamValue : Stream → Fvapi.Json.Value
  | .authority => jsonObject [("name", .str "authority")]
  | .requests => jsonObject [("name", .str "requests")]
  | .answers => jsonObject [("name", .str "answers")]
  | .changes => jsonObject [("name", .str "changes")]
  | .attempts caller row => jsonObject [("name", .str "attempts"),
      ("caller_id", .str caller), ("row", .str row)]
  | .evidence entry => jsonObject [("name", .str "evidence"),
      ("entry", jsonObject [("id", .str entry.id), ("revision", .int entry.revision)])]
  | .checkpoint kind => jsonObject [("name", .str "checkpoint"), ("index", .str (match kind with
      | .entries => "entries" | .entryHeads => "entry-heads" | .spec => "spec"
      | .digest => "digest" | .subject => "subject" | .rows => "rows"
      | .openMiss => "open-miss" | .idempotency => "idempotency"))]

private def summary (ranges : List Range) : Range :=
  ⟨(ranges.head?.map Range.first).getD 0, (ranges.getLast?.map Range.last).getD 0,
    (ranges.map Range.count).sum⟩

private def nodeRef (caller : String) (stream : Stream) (range : Range)
    (level blocks : Nat) (children : List Fvapi.Json.Value) : RecordRef .historyNode :=
  let bytes := encodeRecord .historyNode (jsonObject [("caller_id", .str caller),
    ("stream", streamValue stream), ("level", .int level), ("first", .int range.first),
    ("last", .int range.last), ("count", .int range.count), ("blocks", .int blocks),
    ("children", .arr children)])
  ⟨sha256 bytes, bytes.length⟩

private def leaf (caller : String) (stream : Stream) (blocks : List Block) : Directory :=
  let range := summary (blocks.map Block.range)
  .leaf (nodeRef caller stream range 0 blocks.length
    (blocks.map fun block => rangeValue block.range 1 block.ref)) stream range blocks

private def branch (caller : String) (stream : Stream) (level : Nat)
    (children : List Directory) : Directory :=
  let range := summary (children.map Directory.range)
  let blocks := (children.map Directory.blocks).sum
  .branch (nodeRef caller stream range level blocks (children.map fun child =>
    rangeValue child.range child.blocks child.ref.erase)) stream range level blocks children

private def appendNode (caller : String) : Nat → Directory → Block →
    Except Error (Directory × Option Directory)
  | 0, _, _ => .error .invalid
  | _ + 1, old@(.leaf _ stream _ blocks), block =>
    if blocks.length < 1024 then .ok (leaf caller stream (blocks ++ [block]), none)
    else .ok (old, some (leaf caller stream [block]))
  | fuel + 1, old@(.branch _ stream _ level _ children), block => do
    let last ← require children.getLast?
    let (last, sibling) ← appendNode caller fuel last block
    match sibling with
    | none => return (branch caller stream level (children.dropLast ++ [last]), none)
    | some sibling =>
      if children.length < 1024 then
        return (branch caller stream level (children.dropLast ++ [last, sibling]), none)
      else return (old, some (branch caller stream level [sibling]))

private def appendBlock (caller : String) (head : Head) (block : Block) : Except Error Head := do
  if block.stream ≠ head.stream ∨ block.range.first ≠ head.count + 1 ∨
      ¬ block.range.Valid ∨ ¬ block.ref.Valid ∨
      block.ref.kind ≠ (match head.stream with
        | .checkpoint _ => .indexChunk | _ => .segment) ∨
      maxNumber < head.blocks + 1 ∨ maxNumber < head.count + block.range.count then
    throw .invalid
  let root ← match head.root with
    | none => pure (leaf caller head.stream [block])
    | some old => do
      let (next, sibling) ← appendNode caller 6 old block
      match sibling with
      | none => pure next
      | some sibling =>
        if 5 ≤ old.level then throw .invalid
        pure (branch caller head.stream (old.level + 1) [next, sibling])
  return ⟨head.stream, head.count + block.range.count, head.blocks + 1, some root⟩

/-- The unchanged left subtrees keep their exact old references; only the right spine is rebuilt. -/
def appendDirectory (caller : String) (old : Head) (added : List Block) : Except Error Head :=
  added.foldlM (appendBlock caller) old

/-- Consecutive groups of 1,024 (the last may be shorter); `fuel` = the list length suffices. -/
private def groups1024 {α : Type} : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, values => values.take 1024 :: groups1024 fuel (values.drop 1024)

/-- One branch level per pass over the nodes of `level` until a single root remains (six levels
cover every head within `maxNumber` blocks). -/
private def buildLevels (caller : String) (stream : Stream) :
    Nat → Nat → List Directory → Option Directory
  | _, _, [] => none
  | _, _, [node] => some node
  | 0, _, _ => none
  | fuel + 1, level, nodes => buildLevels caller stream fuel (level + 1)
      ((groups1024 nodes.length nodes).map (branch caller stream (level + 1)))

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

/-- Store walks SW-K2: the packed directory over `blocks` built once, bottom-up (leaves of 1,024
blocks, then 1,024 children per branch), each node constructed once = `appendDirectory caller
⟨stream, 0, 0, none⟩ blocks` (`FvapiProof.Store.K2Directory`), incl. `appendBlock`'s guards over
the running counts. -/
def buildDirectory (caller : String) (stream : Stream) (blocks : List Block) :
    Except Error Head := do
  let (count, total) ← guardBlocks stream 0 0 blocks
  match buildLevels caller stream 6 0
      ((groups1024 blocks.length blocks).map (leaf caller stream)) with
  | none => return ⟨stream, 0, 0, none⟩
  | some root => if 5 < root.level then throw .invalid else return ⟨stream, count, total, some root⟩

end Fvapi.Store
