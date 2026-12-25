import Fvapi.Store.AttemptFacts
import Std.Data.TreeSet

/-! Store walks section A (`docs/contracts/U4A-storewalk.md`): a step's (or a batch's) NEW
suffixes + the writer-only point sidecars of a sealed root that section A rows extend from them.
SW-A2: the origin + answer id sets (`allocatedHas`'s namespace = their union); SW-A7: the
per-current-row attempt facts (`AttemptFacts.lean`); SW-A1: each entry identity's oldest entry +
the printed delivery receipts. Later rows add their fields to `PointSidecars`, so the seal layer,
startup, pins and the root invariant's carrier stay unchanged. -/
namespace Fvapi.Store

/-- The NEW suffixes of `next` beyond a prefix `pre`, chronological (`Hist.drop` = O(1 + NEW),
SW-K8). -/
structure StateDelta where
  revisions : List Row
  origins : List Origin
  answers : List Answer
  entries : List Entry
  deliveries : List (Nat × Fvapi.Json.Value)

def StateDelta.of (pre next : State) : StateDelta :=
  ⟨next.revisions.drop pre.revisions.length, next.origins.drop pre.origins.length,
    next.answers.drop pre.answers.length, next.entries.drop pre.entries.length,
    next.deliveries.drop pre.deliveries.length⟩

instance : Append StateDelta :=
  ⟨fun a b => ⟨a.revisions ++ b.revisions, a.origins ++ b.origins, a.answers ++ b.answers,
    a.entries ++ b.entries, a.deliveries ++ b.deliveries⟩⟩

abbrev IdSet := Std.TreeSet String compare

/-- An entry identity `(id, revision)` as a map key. -/
abbrev EntryKey := String × Nat

/-- C07's literal tuple `.obj [("id", .str id), ("revision", .int n)]` (`n ≥ 0`) → its key; any
other value names no entry (an exact parse: no lossy field read). -/
def entryKeyOf? : Fvapi.Json.Value → Option EntryKey
  | .obj [("id", .str id), ("revision", .int (.ofNat n))] => some (id, n)
  | _ => none

/-- `rowCompare`'s shape on `(id, revision)` (= `compare`: `FvapiProof.Store.A1Points`). -/
def entryCompare (first second : EntryKey) : Ordering :=
  match compare first.1 second.1 with
  | .eq => compare first.2 second.2
  | other => other

/-- Each accepted entry identity → its OLDEST chronological entry (insert-if-absent = `entryAt`'s
`Hist.find?`); the values are the state's own entries (shared). -/
abbrev EntryMap := Std.TreeMap EntryKey Entry entryCompare

/-- Lexicographic byte order from index `i`: one indexed pass (`ByteArray.data` is a linear-time
copy, so the order never reads it). -/
def bytesCompareFrom (a b : ByteArray) (i : Nat) : Ordering :=
  if h : i < a.size then
    if h' : i < b.size then
      match compare a[i] b[i] with
      | .eq => bytesCompareFrom a b (i + 1)
      | other => other
    else .gt
  else if i < b.size then .lt else .eq
termination_by a.size - i

/-- `List.compareLex` on the bytes (`FvapiProof.Store.A1Points.bytesCompare_eq`). -/
def bytesCompare (a b : ByteArray) : Ordering := bytesCompareFrom a b 0

/-- The canonical print (`Fvapi.Json.print`, injective on every value) of every delivery event's
receipt: membership = exact full receipt equality. -/
abbrev ReceiptSet := Std.TreeSet ByteArray bytesCompare

/-- Section A's writer-only sealed-root sidecars (pins clear them). Each field = a chronological
fold over ONE history, so two extensions = one extension by both suffixes (a set fed by two
histories would insert in a different order). SW-A2: the ids of every origin and every answer, any
caller. SW-A7: each current row's attempt facts (a fold over the revisions). SW-A1: each entry
identity's oldest entry (a fold over the entries) + every delivery's printed receipt (a fold over
the deliveries). -/
structure PointSidecars where
  originIds : IdSet := {}
  answerIds : IdSet := {}
  facts : AttemptFacts := {}
  entries : EntryMap := {}
  receipts : ReceiptSet := {}

def PointSidecars.extend (points : PointSidecars) (delta : StateDelta) : PointSidecars :=
  ⟨delta.origins.foldl (fun ids origin => ids.insert origin.id) points.originIds,
    delta.answers.foldl (fun ids answer => ids.insert answer.id) points.answerIds,
    points.facts.extend delta.revisions,
    delta.entries.foldl (fun map entry =>
      map.insertIfNew (entry.identity.id, entry.identity.revision) entry) points.entries,
    delta.deliveries.foldl (fun set pair => set.insert (Fvapi.Json.print pair.2)) points.receipts⟩

/-- `allocatedHas`'s point: the union of the two id sets. -/
def PointSidecars.allocated (points : PointSidecars) (id : String) : Bool :=
  points.originIds.contains id || points.answerIds.contains id

/-- Startup (both routes): the sidecars of a reconstructed state (K9's startup owner), from the
histories they read; the attempt facts from each row's latest revision alone (`| SW-A7 |`). -/
def PointSidecars.ofState (state : State) : PointSidecars :=
  { ({} : PointSidecars).extend ⟨[], state.origins.drop 0, state.answers.drop 0,
      state.entries.drop 0, state.deliveries.drop 0⟩ with
    facts := AttemptFacts.ofState state }

end Fvapi.Store
