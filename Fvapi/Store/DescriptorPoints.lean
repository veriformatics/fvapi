import Fvapi.Store.GenIndex
import Std.Data.TreeSet

/-! Store walks SW-A8 (`docs/contracts/U4A-storewalk.md` `| SW-A8 |`): the descriptor scans at
points. C06's `CommittedChallenge` = the committed N6a `GenIndex` point of the receipt's exact
challenge descriptor key (a batch's NEW provisions never qualify: the per-evaluation overlay keeps
the root's index as installed); C09's `ref ∈ descriptors` = that index or the overlay's key set of
the accepted steps' NEW descriptor roots, under the same key. `FvapiProof.Store.A8Descriptors`
proves both = the frozen decisions on every serial prestate of an exact root. -/
namespace Fvapi.Store

/-- Descriptor keys (`genKey (.descriptor ref)`) of the NEW authority events an overlay
observed (an evaluation's accepted steps; inside the checker also the proposal under check). -/
abbrev KeySet := Std.TreeSet GenKey genCompare

/-- One root: a descriptor root's key joins the set; any other root is skipped (no insert). -/
def KeySet.note (set : KeySet) (root : LogicalRef) : KeySet :=
  match root with
  | .descriptor _ => set.insert (genKey root)
  | _ => set

/-- `set` + the descriptor roots of chronological NEW events (a provision event's root). -/
def KeySet.observe (set : KeySet) (events : List Event) : KeySet :=
  events.foldl (fun set event => event.roots.foldl KeySet.note set) set

/-- The exact challenge descriptor a receipt names: kind `.challenge` + the receipt's digest and
length fields (the frozen predicate's three equalities), read once. -/
def challengeRef (receipt : Fvapi.Json.Value) : AnyRecordRef :=
  let challenge := field receipt "challenge"
  ⟨.challenge, ⟨textAt challenge "sha256"⟩, numberAt challenge "bytes"⟩

/-- SW-A8 C06 `CommittedChallenge`: the committed index holds the key of the receipt's challenge
ref (its holder = a committed C09 event). -/
def committedChallengeA8 (gens : GenIndex) (receipt : Fvapi.Json.Value) : Bool :=
  gens.contains (genKey (.descriptor (challengeRef receipt)))

/-- SW-A8 C09 `ref ∈ descriptors`: committed, or provisioned by an accepted step of this
evaluation. -/
def descriptorHasA8 (gens : GenIndex) (fresh : KeySet) (ref : AnyRecordRef) : Bool :=
  gens.contains (genKey (.descriptor ref)) || fresh.contains (genKey (.descriptor ref))

end Fvapi.Store
