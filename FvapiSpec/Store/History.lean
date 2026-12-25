import FvapiSpec.Store.Views

/-! P18–P20: bounded append directory, independent summaries + selected subtree sharing. -/
namespace FvapiSpec.Store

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

end FvapiSpec.Store
