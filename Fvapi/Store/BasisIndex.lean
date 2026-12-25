import Fvapi.Store.Commands
import Std.Data.TreeMap

/-! Store walks SW-A5 (`docs/contracts/U4A-storewalk.md` `| SW-A5 |`): the basis guard's live
twin beside the raw `Basis.ValidAt` + `basisInvalid`. A committed state's authority = nonempty
contiguous groups 1 … generation in order (startup's `reconstruct` refuses any other state; an
advanced batch's seal keeps it), each event's operation = its ordinal ⇒ a committed group's
boundary = its last event's operation, the head's = `counters.operation`, a serial prestate's NEW
events = the working group (base generation + 1); with the basis catalog = the current one, the
catalog fold at `op` = the current catalog iff no event after `op` carries an entry root
(`FvapiProof.Store.A5Basis`). -/

namespace Fvapi.Store

/-- Writer-only (pins clear it): committed generation → its last operation, the last operation
whose event carries an `.entry` root (0 if none), and the committed head (generation, operation). -/
structure BasisIndex where
  groupLast : Std.TreeMap Nat Nat compare := {}
  lastEntry : Nat := 0
  headGen : Nat := 0
  headOp : Nat := 0

/-- `catalogAtPrefix`'s per-event term is positive. -/
def hasEntryRoot (event : Event) : Bool :=
  event.roots.any fun ref => match ref with | .entry _ => true | _ => false

/-- The last entry-root operation after chronological `events`. -/
def lastEntryAfter (last : Nat) (events : List Event) : Nat :=
  events.foldl (fun n event => if hasEntryRoot event then event.operation else n) last

/-- One chronological committed event: its generation's point (the last wins) + the entry
scalar. -/
def BasisIndex.step (bi : BasisIndex) (event : Event) : BasisIndex :=
  { bi with
    groupLast := bi.groupLast.insert event.generation event.operation
    lastEntry := if hasEntryRoot event then event.operation else bi.lastEntry }

def BasisIndex.extend (bi : BasisIndex) (events : List Event) : BasisIndex :=
  events.foldl BasisIndex.step bi

/-- The committed head of `state` (a seal's next state, startup's reconstructed state). -/
def BasisIndex.withHead (bi : BasisIndex) (state : State) : BasisIndex :=
  { bi with
    headGen := state.generation
    headOp := state.counters.operation }

/-- Startup (both routes; SW-K9's `K9-open` owner): the index of a reconstructed state. -/
def BasisIndex.ofState (state : State) : BasisIndex :=
  (({} : BasisIndex).extend (state.authority.drop 0)).withHead state

/-- A serial step's NEW events advance the entry scalar alone (the working group is not committed:
its points never enter `groupLast`, the head stays the base's). -/
def BasisIndex.observe (bi : BasisIndex) (events : List Event) : BasisIndex :=
  { bi with lastEntry := lastEntryAfter bi.lastEntry events }

/-- A committed group's boundary test: the head's counter for the head group, else the group's
point. -/
def BasisIndex.committedAt (bi : BasisIndex) (generation operation : Nat) : Bool :=
  if generation == bi.headGen then operation == bi.headOp
  else bi.groupLast.get? generation == some operation

/-- `b.ValidAt pre` given `b.catalog = pre.counters.catalog` (evaluated first by
`basisInvalidA5`): the catalog fold → `lastEntry ≤ op`; a committed boundary → the head
(`headOp`) or a group point; the working group → `headOp < op`. -/
def basisLiveA5 (bi : BasisIndex) (pre : State) (b : Basis) : Bool :=
  b.store == pre.store && b.decisionOperation == pre.counters.operation &&
    Decidable.decide (b.operation ≤ pre.counters.operation) &&
    Decidable.decide (b.generation ≤ maxNumber) &&
    Decidable.decide (bi.lastEntry ≤ b.operation) &&
    ((b.generation == 0 && b.operation == 0) ||
      (Decidable.decide (0 < b.generation) && Decidable.decide (b.generation ≤ pre.generation) &&
        bi.committedAt b.generation b.operation) ||
      (b.generation == pre.generation + 1 && Decidable.decide (bi.headOp < b.operation)))

/-- `prefixGeneration pre pre.counters.operation`: genesis 0, a working step's group, else the
committed head's. -/
def headGenerationA5 (bi : BasisIndex) (pre : State) : Nat :=
  if pre.counters.operation == 0 then 0
  else if Decidable.decide (bi.headOp < pre.counters.operation) then pre.generation + 1
  else bi.headGen

/-- SW-A5 `basisInvalid pre`: each arm's catalog / operation / generation conjuncts first, then
`basisLiveA5`. -/
def basisInvalidA5 (bi : BasisIndex) (pre : State) : Command → Bool
  | .lookup r => !(r.expectedCatalog == pre.counters.catalog &&
      r.basis.catalog == r.expectedCatalog && basisLiveA5 bi pre r.basis)
  | .check r => !(r.expectedCatalog == pre.counters.catalog &&
      r.basis.catalog == r.expectedCatalog && basisLiveA5 bi pre r.basis)
  | .semanticFailure r => !(r.basis.operation == pre.counters.operation &&
      r.basis.catalog == pre.counters.catalog && r.basis.generation == headGenerationA5 bi pre &&
      basisLiveA5 bi pre r.basis)
  | _ => false

end Fvapi.Store
