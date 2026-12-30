import Fvapi.Store.GraphChecks

namespace Fvapi.Store

/-! Store walks SW-N6a: committed generation + row indexes = writer-only `SealedRoot` sidecars.
Inside a batch a lookup = the batch base's committed index + a scan of the queried state's entries
beyond the base's lengths (`Hist.length` O(1), SW-K8); no per-command update. Each twin equals
`introducedGeneration` / `latestRow` / `expectedStreamGeneration` on a state that extends the base
(proof library). -/

abbrev GenKey := Nat × String × String × Nat

/-- An injective encoding of a logical reference (the candidate map's address layout). -/
def genKey : LogicalRef → GenKey
  | .entry entry => (0, entry.id, "", entry.revision)
  | .origin caller id => (1, caller, id, 0)
  | .row caller id revision => (2, caller, id, revision)
  | .audit ordinal => (3, "", "", ordinal)
  | .answer caller id => (4, caller, id, 0)
  | .admission entry => (5, entry.id, "", entry.revision)
  | .delivery operation => (6, "", "", operation)
  | .descriptor reference => (7, kindName reference.kind, reference.digest.hex, reference.bytes)

def genCompare (first second : GenKey) : Ordering :=
  match compare first.1 second.1 with
  | .eq => match compare first.2.1 second.2.1 with
    | .eq => match compare first.2.2.1 second.2.2.1 with
      | .eq => compare first.2.2.2 second.2.2.2
      | other => other
    | other => other
  | other => other

def rowCompare (first second : String × String) : Ordering :=
  match compare first.1 second.1 with
  | .eq => compare first.2 second.2
  | other => other

/-- Each root of a committed authority event → the generation of its OLDEST holder. -/
abbrev GenIndex := Std.TreeMap GenKey Nat genCompare

/-- Each (caller, id) → that row's committed revisions, newest-first. -/
abbrev RowIndex := Std.TreeMap (String × String) (List Row) rowCompare

/-- `gens` + chronological events: a root's generation inserted iff absent (the oldest wins). -/
def GenIndex.extend (gens : GenIndex) (events : List Event) : GenIndex :=
  events.foldl (fun gens event => event.roots.foldl (fun gens root =>
    gens.insertIfNew (genKey root) event.generation) gens) gens

/-- `rows` + chronological revisions: each consed onto its own row's newest-first spine. -/
def RowIndex.extend (rows : RowIndex) (revisions : List Row) : RowIndex :=
  revisions.foldl (fun rows row =>
    rows.insert (row.caller, row.id) (row :: (rows.get? (row.caller, row.id)).getD [])) rows

/-- Startup (both routes): the indexes of a reconstructed state. -/
def GenIndex.ofState (state : State) : GenIndex := ({} : GenIndex).extend (state.authority.drop 0)

def RowIndex.ofState (state : State) : RowIndex := ({} : RowIndex).extend (state.revisions.drop 0)

/-- Chronological lists by key. -/
abbrev Groups (α : Type) := Std.TreeMap GenKey (List α) genCompare

def Groups.at {α : Type} (groups : Groups α) (key : GenKey) : List α := (groups.get? key).getD []

@[specialize] def groupsOf {α : Type} (key : α → GenKey) (items : Hist α) : Groups α :=
  items.newest.foldl (fun groups item =>
    let key := key item
    groups.insert key (item :: Groups.at groups key)) {}

/-- The last match among the first `count` elements (a newest-first prefix's oldest match);
`found` = the match so far, no allocation per element. -/
@[specialize] def lastPrefix {α : Type} (p : α → Bool) : Nat → List α → Option α → Option α
  | 0, _, found => found
  | _, [], found => found
  | count + 1, x :: xs, found => lastPrefix p count xs (if p x then some x else found)

/-- `introducedGeneration state ref` for a `state` extending `base`: the committed index, else the
oldest of `state`'s events beyond `base` holding `ref`. -/
def introducedGenerationIdx (gens : GenIndex) (base state : State) (ref : LogicalRef) :
    Option Nat :=
  match gens.get? (genKey ref) with
  | some generation => some generation
  | none => (lastPrefix (fun event => event.roots.contains ref)
      (state.authority.length - base.authority.length) state.authority.newest none).map
        Event.generation

end Fvapi.Store
