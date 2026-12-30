import Fvapi.Store.IndexParts
import Fvapi.Store.PointSidecars
import Fvapi.Store.Seal
import Std.Data.HashMap

/-! Which entries answer a caller's keys, in which order (contract `docs/contracts/U5-lookup.md` L1,
L2, L11): from a root's own indexes, no walk over its entries. Reviewed relation:
`FvapiSpec/Lookup.lean`. -/
namespace Fvapi.Store

open Fvapi.Json

/-! ### Postings -/

/-- The entry that a posting of `key` names. -/
def posting (key : String) : IndexItem → Option EntryId
  | .spec text entry | .digest text entry | .subject text entry =>
    if text == key then some entry else none
  | _ => none

def collect (key : String) (found : Array EntryId) (items : List IndexItem) :
    Array EntryId :=
  items.foldl (fun found item => match posting key item with
    | some entry => found.push entry
    | none => found) found

/-- The postings of `key` in the parts behind `bound`: a later part's bound = its first item's key
⇒ the first part that begins with another key ends them. -/
def IndexChunks.behind (chunks : IndexChunks) (key : String) :
    Nat → List KeyAtom → Array EntryId → Array EntryId
  | 0, _, found => found
  | fuel + 1, bound, found => match chunks.parts.getEntryGT? bound with
    | some (.text text :: rest, part) =>
      if text == key then chunks.behind key fuel (.text text :: rest) (collect key found part.items)
      else found
    | _ => found

/-- The entries that a posting of `key` names, ascending by id + revision. -/
def IndexChunks.named (chunks : IndexChunks) (key : String) : Array EntryId :=
  match chunks.parts.getEntryLE? [.text key] with
  | none => #[]
  | some (bound, part) => chunks.behind key chunks.parts.size bound (collect key #[] part.items)

/-- What discovery asks of a root: the postings by each key + its entries by identity. -/
structure Shelf where
  spec : IndexChunks := {}
  digest : IndexChunks := {}
  subject : IndexChunks := {}
  entries : EntryMap := {}

def SealedRoot.shelf (root : SealedRoot) : Shelf :=
  ⟨root.chunks.spec, root.chunks.digest, root.chunks.subject, root.points.entries⟩

def Shelf.entry? (shelf : Shelf) (identity : EntryId) : Option Entry :=
  shelf.entries.get? (identity.id, identity.revision)

/-- L1: the entries that hold every supplied key, found by one of them: the artifact's names the
fewest, a specification's the most. -/
def Shelf.candidates (shelf : Shelf) (keys : Keys) : List Entry :=
  let named := match keys.artifact, keys.statement, keys.spec with
    | some hash, _, _ => shelf.subject.named hash
    | none, some digest, _ => shelf.digest.named digest
    | none, none, some spec => shelf.spec.named spec
    | none, none, none => #[]
  named.toList.filterMap fun identity =>
    (shelf.entry? identity).filter fun entry => Decidable.decide (keyMatches keys entry)

/-! ### Order (L2) -/

/-- A candidate on its way to its place. -/
structure Standing where
  identity : EntryId
  /-- None twice (P00d). -/
  targets : List Value
  size : Nat

def Standing.of (entry : Entry) : Standing :=
  let targets := arrayAt entry.payload "targets"
  { identity := entry.identity, targets, size := targets.length }

/-- A target as a key: found by the text that tells most. -/
structure Target where
  value : Value
  deriving DecidableEq

instance : Hashable Target := ⟨fun target => hash (textAt target.value "statement_digest")⟩

/-- Which of them hold a target: bit `i` = the `i`-th does. -/
def holders (standings : List Standing) : Std.HashMap Target Nat :=
  (standings.foldl (fun (held, bit) next =>
    (next.targets.foldl (fun held target =>
      held.alter ⟨target⟩ fun set => some (set.getD 0 ||| bit)) held, 2 * bit)) ({}, 1)).1

/-- The layer, from 0, of each of those that are left, by descending size. `bit` = the next one's;
`larger` = the bits of all with more than `size` targets, `before` = of all so far; `levels` = of
the layers so far. Who holds all targets of a candidate + has more is above it; what is above that
one is above the candidate too ⇒ the layers that hold one above it come first, its own is the
next. -/
def layers (held : Std.HashMap Target Nat) :
    List Standing → (bit size larger before : Nat) → (levels : Array Nat) → List (Nat × EntryId)
  | [], _, _, _, _, _ => []
  | next :: rest, bit, size, larger, before, levels =>
    let larger := if next.size == size then larger else before
    let above := if larger == 0 then 0 else
      next.targets.foldl (fun above target => above &&& held.getD ⟨target⟩ 0) larger
    let layer := (levels.findIdx? fun level => above &&& level == 0).getD levels.size
    let levels := if layer < levels.size then levels.modify layer (· ||| bit) else levels.push bit
    (layer, next.identity) :: layers held rest (2 * bit) next.size larger (before ||| bit) levels

/-- Lower layers first, in a layer the newest first, then by id. -/
def precedes (a b : Nat × EntryId) : Bool :=
  a.1 < b.1 || a.1 == b.1 && (b.2.revision < a.2.revision ||
    b.2.revision == a.2.revision && Decidable.decide (a.2.id ≤ b.2.id))

/-- The candidates in their order. No two of them are compared for their targets. -/
def ranked (candidates : List Entry) : List EntryId :=
  let standings := (candidates.map Standing.of).mergeSort fun a b => b.size ≤ a.size
  -- One size: nobody is above anybody.
  let held := if standings.all fun each => some each.size == standings.head?.map (·.size)
    then {} else holders standings
  ((layers held standings 1 0 0 0 #[]).mergeSort precedes).map Prod.snd

def Shelf.lookup (shelf : Shelf) (keys : Keys) : List EntryId := ranked (shelf.candidates keys)

end Fvapi.Store
