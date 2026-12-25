import Fvapi.Store.GenIndex

/-! Store walks SW-A7 (`docs/contracts/U4A-storewalk.md` `| SW-A7 |`): writer-only per-current-row
attempt facts `(caller, id) → (newest event per attempt number, maximum number)` for the decision's
attempt-append check and the NEW-row serializer, beside the frozen `latestAttempt` /
`attemptCount` (startup replay + reads keep them). Values = the retained `Attempt` objects
(shared); `events` = the extension cursor alone (the decision's ordinal reads `old.attempts.length`,
an O(1) `Hist.length`). Carried as a `PointSidecars` field: the seal layer, pins and the root
invariant's carrier stay; the twins = `A3Overlay.lean`; `FvapiProof.Store.A7Facts` proves the
switched decisions = the frozen ones on the exact serial prefix. -/
namespace Fvapi.Store

structure RowAttempts where
  latest : Std.TreeMap Nat Attempt compare := {}
  max : Nat := 0
  events : Nat := 0

/-- One more chronological attempt. -/
@[inline] def RowAttempts.push (f : RowAttempts) (a : Attempt) : RowAttempts :=
  { latest := f.latest.insert a.number a, max := Max.max f.max a.number, events := f.events + 1 }

abbrev AttemptFacts := Std.TreeMap (String × String) RowAttempts rowCompare

/-- A row without attempts has no entry. -/
@[inline] def AttemptFacts.get (facts : AttemptFacts) (caller id : String) : RowAttempts :=
  (facts.get? (caller, id)).getD {}

/-- A NEW revision: its attempts past the cursor folded in (`Hist.drop` = O(1 + NEW), SW-K8); an
attempt-free or coalesced revision leaves the entry shared. -/
def AttemptFacts.push (facts : AttemptFacts) (row : Row) : AttemptFacts :=
  let f := facts.get row.caller row.id
  if f.events < row.attempts.length then
    facts.insert (row.caller, row.id) ((row.attempts.drop f.events).foldl RowAttempts.push f)
  else facts

def AttemptFacts.extend (facts : AttemptFacts) (revisions : List Row) : AttemptFacts :=
  revisions.foldl AttemptFacts.push facts

abbrev RowKeys := Std.TreeSet (String × String) rowCompare

/-- Startup's newest-first step: a key's first revision on the spine = its latest; the key's
older revisions are skipped (key test only, their attempts never read). -/
def AttemptFacts.startStep (acc : AttemptFacts × RowKeys) (row : Row) : AttemptFacts × RowKeys :=
  let key := (row.caller, row.id)
  if acc.2.contains key then acc
  else
    ((if row.attempts.isEmpty then acc.1
      else acc.1.insert key ((row.attempts.drop 0).foldl RowAttempts.push {})),
      acc.2.insert key)

/-- Startup (both routes; K9's startup owner): each current row's entry from its latest revision
alone. -/
def AttemptFacts.ofState (state : State) : AttemptFacts :=
  (state.revisions.newest.foldl AttemptFacts.startStep ({}, {})).1

/-- The NEW row's attempt maximum: 0 without attempts (a first row needs no entry), else the facts'
maximum over the attempts past their cursor (= `attemptCount row.attempts` when `row` extends
the row the facts describe). -/
def AttemptFacts.countAfter (facts : AttemptFacts) (row : Row) : Nat :=
  if row.attempts.isEmpty then 0
  else
    let f := facts.get row.caller row.id
    (row.attempts.drop f.events).foldl (fun n a => Max.max n a.number) f.max

end Fvapi.Store
