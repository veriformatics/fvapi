import Fvapi.Store.Commands
import FvapiRef.Store.Commands
import FvapiRef.Store.Model

/-! Tier B G2-M-R: the history readers + writer on a synthesized logical history (arbitrary
lists: the runtime twins' equalities are unconditional), one fresh process per size n (origins =
revisions = answers = audits = authority = n; ids + keys fixed-width, so no input's bytes vary
with n), each primitive one `fresh-observe.py` region
(exports called through ref'd closures, Nat results: `.claude/rules/observer.md`), each called
twice (cold, then warm). Stock = the lists' red baseline; an arm swaps `history` + the calls for
its representation and keeps every export name. Target row (open, keys `keysOf t`) at t = 0
(oldest) | n − 1 (newest) | n (absent). -/

open Fvapi.Store Fvapi.Json

private def zeros (k : Nat) : String := String.ofList (List.replicate k '0')

private def empty : BlobRef := ⟨⟨zeros 64⟩, 0⟩

private def ctx : Context := ⟨⟨"founder", "principal", "key", empty, empty⟩, 0, .null⟩

/-- 32 lowercase hex digits. -/
private def hex (i : Nat) : String :=
  let digits := Nat.toDigits 16 i
  String.ofList (List.replicate (32 - digits.length) '0' ++ digits)

/-- Row ids = hex (2⁴⁰ + i): one digit count for every i < 2⁴⁰ (a decimal or unpadded id would
allocate more digit cells as n grows). -/
private def rowId (i : Nat) : String := hex (1099511627776 + i)

private def keysOf (i : Nat) : Keys := ⟨some ("spec-" ++ rowId i), none, none⟩

private def origin (i : Nat) : Origin :=
  ⟨"founder", rowId i, .miss, keysOf i, none, none, 0, i + 1⟩

private def row (i : Nat) (state : RowState) : Row :=
  ⟨"founder", rowId i, 1, origin i, state, 1, none, Hist.empty, none, none, i + 1, 0⟩

private def answer (i : Nat) : Answer :=
  ⟨"founder", hex (4294967296 + i), i + 1, 0, ⟨zeros 32, 1, i, i, 0⟩, .lookup (keysOf i) none⟩

private def audit (i : Nat) : Audit := ⟨i + 1, ctx, "lookup", 404, "miss"⟩

private def event (i : Nat) : Event := ⟨i + 1, 1, "lookup-miss-new", "founder", [.audit (i + 1)]⟩

private def history (n t : Nat) : State :=
  { store := zeros 32, generation := 1, counters := ⟨n, n, n, n, 0⟩, founder := "founder",
    origins := Hist.ofList ((List.range n).map origin),
    revisions := Hist.ofList ((List.range n).map fun i =>
      row i (if i = t then .queued else .declined)),
    answers := Hist.ofList ((List.range n).map answer),
    audits := Hist.ofList ((List.range n).map audit),
    authority := Hist.ofList ((List.range n).map event) }

/-- `coalescingRow` for the target keys: the hit's `seq` | 0. -/
@[noinline, export hist_rd_coalesce]
def rdCoalesce (s : State) (t : Nat) : Nat :=
  match coalescingRow s "founder" (keysOf t) with | some r => r.seq | none => 0

/-- The demand allocator's predicate; an absent candidate scans both history families. -/
@[noinline, export hist_rd_member]
def rdMember (s : State) (k : Nat) : Nat :=
  if allocatedHas s (hex (8589934592 + k)) then 1 else 0

/-- `latestRow` for the target id. -/
@[noinline, export hist_rd_latest]
def rdLatest (s : State) (t : Nat) : Nat :=
  match latestRow s "founder" (rowId t) with | some r => r.seq | none => 0

/-- The basis prefix readers at operation `op`. -/
@[noinline, export hist_rd_prefix]
def rdPrefix (s : State) (op : Nat) : Nat := prefixGeneration s op + catalogAtPrefix s op

/-- The writer: one new-row miss (audit, origin, row, answer + its event); the result kept by the
caller. -/
@[noinline, export hist_rd_extend]
def rdExtend (s : State) (k : Nat) : State :=
  extend s "lookup-miss-new" "founder" [audit k] [origin k] [row k .queued] [] [answer k] [] [] []

/-- Arguments: n, the target mode `oldest` | `newest` | `absent`, then optionally the regions to
call (`coalesce,member,latest,prefix,extend`; default all: the lists' coalescing reader is
quadratic, so the stock sweep drops it past 10⁴). -/
def main (args : List String) : IO UInt32 := do
  let usage := "usage: N oldest|newest|absent [REGION,…]"
  let some n := args.head?.bind String.toNat? | do IO.eprintln usage; return 2
  let t ← match args.drop 1 |>.take 1 with
    | ["oldest"] => pure 0
    | ["newest"] => pure (n - 1)
    | ["absent"] => pure n
    | _ => do IO.eprintln usage; return 2
  let all := ["coalesce", "member", "latest", "prefix", "extend"]
  let only := match args.drop 2 with
    | [names] => names.splitOn ","
    | _ => all
  unless only.all all.contains do IO.eprintln usage; return 2
  let size ← IO.mkRef n
  let target ← IO.mkRef t
  let s := history (← size.get) (← target.get)
  let coalesce ← IO.mkRef rdCoalesce
  let member ← IO.mkRef rdMember
  let latest ← IO.mkRef rdLatest
  let pre ← IO.mkRef rdPrefix
  let ext ← IO.mkRef rdExtend
  let kept ← IO.mkRef ([] : List State)
  let mut seen : List Nat := []
  for _ in [0, 1] do
    let k ← target.get
    if only.contains "coalesce" then seen := seen ++ [(← coalesce.get) s k]
    if only.contains "member" then seen := seen ++ [(← member.get) s k]
    if only.contains "latest" then seen := seen ++ [(← latest.get) s k]
    if only.contains "prefix" then
      seen := seen ++ [(← pre.get) s (s.counters.operation - k % (s.counters.operation + 1))]
    if only.contains "extend" then
      let next := (← ext.get) s (n + k)
      kept.modify (next :: ·)
  let lengths := (← kept.get).map fun x => x.audits.length + x.authority.length
  IO.println s!"hist-rd: n={n} t={t} results={seen} kept={lengths}"
  return 0
