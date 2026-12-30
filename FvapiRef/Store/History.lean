import Fvapi.Store.History

namespace Fvapi.Store

def Stream.Valid : Stream → Prop
  | .attempts caller row => ScalarDenotes .token (.str caller) ∧ Hex 32 row
  | .evidence entry => entryIdValid entry
  | _ => True

structure Segment where
  stream : Stream
  range : Range
  items : List AnyRecordRef
  ref : AnyRecordRef
  deriving Repr, DecidableEq

/-- Every non-rightmost child is full; rightmost shape is checked recursively. -/
def PackedChildren (children : List Directory) : Prop :=
  ∀ child ∈ children.dropLast, child.blocks = blockCapacity child.level

inductive Directory.Valid : Directory → Prop
  | leaf {ref : RecordRef .historyNode} {stream : Stream} {summary : Range} {blocks : List Block} :
      ref.erase.Valid → 0 < blocks.length → blocks.length ≤ 128 →
      RangesExact summary (blocks.map Block.range) →
      (∀ block ∈ blocks, block.stream = stream ∧ block.ref.Valid ∧
        (match stream with
         | .checkpoint _ => block.ref.kind = .indexChunk
         | _ => block.ref.kind = .segment)) →
      Directory.Valid (.leaf ref stream summary blocks)
  | branch {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
      {level blocks : Nat} {children : List Directory} :
      ref.erase.Valid → 0 < level → level ≤ 7 →
      0 < children.length → children.length ≤ 128 →
      (∀ child ∈ children, Directory.Valid child) →
      (∀ child ∈ children, child.stream = stream ∧ child.level + 1 = level) →
      RangesExact summary (children.map Directory.range) →
      blocks = (children.map Directory.blocks).sum → PackedChildren children →
      blocks ≤ blockCapacity level →
      Directory.Valid (.branch ref stream summary level blocks children)

def Directory.RootValid (d : Directory) : Prop := d.Valid ∧
  d.range.first = 1 ∧ d.blocks ≤ maxNumber ∧
  (d.level = 0 ∨ 128 ^ d.level < d.blocks) ∧
  (match d with | .branch _ _ _ _ _ children => 2 ≤ children.length | _ => True)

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

end Fvapi.Store
