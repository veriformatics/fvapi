import Fvapi.Store.ObservePage
import FvapiRef.Store.DevProtocol
import FvapiRef.Store.ObservePage

/-! SW-N26s c4 (contract v2.4 K3) batch probe: the batched page plan (`ObservePage.sourceBatchPlan`
at batch size b, the forced-b parameter until w2) against the wide row plan (`sourceRowsPlan`, the
oracle) on a model source holding every observation section: tables built by
`ModelTables.Tables.step`, 10-byte images in chunks of 4 (3 data parts each), acknowledgment
generations + event values 0…n (items of differing widths). Per section × position × byte limit ×
b ∈ {0, 1, 2, 3, 16, 128, w − 1, w, pageItems} (w = the window): no plan for both, or the same count
k, header size H, attachment count m and data bytes D; `ObservePage.write` of the batched plan = the
frozen `writeFrame` of the wide reply, every block ≤ `blockBytes`; the batched plan's denoted reply
written by `writeFrame` = the same bytes. Coverage counts: cells without the cache (b < w) and those
with attachments. rc 0 = every case passed, 1 = a failure. -/

open Fvapi.Store Fvapi.Json

namespace N26BatchProbe

/-- A recording sink: each call's bytes (`true` = a `putStr` line). -/
structure Sink where
  calls : IO.Ref (Array (Bool × ByteArray))

def Sink.stream (s : Sink) : IO.FS.Stream where
  flush := pure ()
  read _ := pure ByteArray.empty
  write b := s.calls.modify (·.push (false, b))
  getLine := pure ""
  putStr str := s.calls.modify (·.push (true, str.toUTF8))
  isTty := pure false

/-- A writer's bytes, whether it threw, whether every block write held at most `blockBytes`
(`putStr` lines exempt). -/
def capture (act : IO.FS.Stream → IO Unit) : IO (List UInt8 × Bool × Bool) := do
  let s : Sink := ⟨← IO.mkRef #[]⟩
  let threw ← tryCatch (act s.stream *> pure false) (fun _ => pure true)
  let calls ← s.calls.get
  let bytes := calls.foldl (fun acc c => acc ++ c.2) ByteArray.empty
  return (bytes.toList, threw, calls.all fun c => c.1 || Nat.ble c.2.size DevProtocol.blockBytes)

/-- 32 lowercase hex digits of `2⁴⁰ + i`. -/
def ticket (i : Nat) : String :=
  let digits := Nat.toDigits 16 (1099511627776 + i)
  String.ofList (List.replicate (32 - digits.length) '0' ++ digits)

def stepE (t : ModelTables.Tables) (op : PersistenceOp) : Except String ModelTables.Tables :=
  match t.step op with
  | .ok t' => .ok t'
  | .error _ => .error "fixture step refused"

/-- The chunk size: a 10-byte image = 3 parts. -/
def chunk : Nat := 4

/-- Directory 5's pending op `j` of `n`: n0 n1 n2 re-edited, all three erased mid-history, then
re-added. -/
def dirOp (n j : Nat) : PersistenceOp :=
  let mid := n / 2
  if mid ≤ j ∧ j < mid + 3 then .namespace 5 s!"n{j - mid}" none
  else if mid + 3 ≤ j ∧ j < mid + 6 then .namespace 5 s!"n{j - mid - 3}" (some 100)
  else .namespace 5 s!"n{j % 3}" (some 100)

/-- The page source: directory 5 = a synced stable version (n0 n1 n2), then `n` pending versions;
directory 7 = a synced stable version + two pending ones; file 10 = `n` pending images; file 12 = a
synced stable image + two pending ones; `n` acknowledgments, accepted tickets + events; 3
counters. -/
def build (n : Nat) : Except String DevTransfer.ObsSource := do
  let node (id i : Nat) : Inode :=
    ⟨id, 1, .regular, ⟨Array.replicate 10 (UInt8.ofNat (i % 251 + 1))⟩⟩
  let mut t := ModelTables.Tables.ofPersistence ModelIO.freshParent
  t ← stepE t (.createDirectory 5)
  for name in ["n0", "n1", "n2"] do
    t ← stepE t (.namespace 5 name (some 100))
  t ← stepE t (.syncDirectory 5)
  for j in List.range n do
    t ← stepE t (dirOp n j)
  t ← stepE t (.createDirectory 7)
  t ← stepE t (.namespace 7 "s0" (some 100))
  t ← stepE t (.syncDirectory 7)
  t ← stepE t (.namespace 7 "n0" (some 100))
  t ← stepE t (.namespace 7 "n1" (some 100))
  t ← stepE t (.create (node 10 0))
  for i in List.range (n - 1) do
    t ← stepE t (.mutate (node 10 (i + 1)))
  t ← stepE t (.create (node 12 7))
  t ← stepE t (.syncFile 12)
  t ← stepE t (.mutate (node 12 8))
  t ← stepE t (.mutate (node 12 9))
  let counts : List ModelIO.Count :=
    [⟨"read", "data", 1, 1, 0⟩, ⟨"write", "data", 1, 1, 0⟩, ⟨"fsync", "data", 1, 1, 0⟩]
  let events : Array Value := ((List.range n).map fun (i : Nat) => Value.int (Int.ofNat i)).toArray
  let machine : ModelIO.Machine :=
    { (ModelIO.fresh 0 0 0 [] : ModelIO.Machine) with persistence := t, counts, events }
  let regions := ObservePages.regionsOf t.core chunk
  return {
    machine := some machine
    acks := Hist.ofList ((List.range n).map fun i => (⟨ticket i, i + 1⟩ : Acknowledgment))
    accepted := (List.range n).map ticket
    live := regions.live
    stable := regions.stable
    liveParts := regions.liveParts
    stableParts := regions.stableParts }

def names : List String :=
  ["model", "counts", "events", "inodes", "bindings", "file_windows", "file_pending",
    "directory_windows", "directory_stable", "directory_pending", "directory_pending_bindings",
    "files", "data", "acknowledgments", "accepted"]

/-- A section's item count: its rows from 0 (the oracle and the batched plan share it). -/
def totalOf (s : DevTransfer.ObsSource) (name : String) : Nat :=
  (ObserveRows.sectionRows s.machine s.acks s.accepted chunk
    ⟨s.live, s.stable, s.liveParts, s.stableParts⟩ name 0 1000000).length

/-- The oracle's data bytes: the first `count` rows' part lengths. -/
def dataOf (pp : ObserveEmit.PagePlan) : Nat :=
  (((pp.rows.take pp.count).filterMap ObserveRows.Row.part?).map Prod.snd).sum

structure Tally where
  cases : Nat := 0
  failed : Nat := 0
  none : Nat := 0
  uncached : Nat := 0
  uncachedParts : Nat := 0

/-- One (section, position, limit) cell: the wide plan + its frozen reply bytes, then every b. -/
def cell (t : IO.Ref Tally) (s : DevTransfer.ObsSource) (name : String) (total p c : Nat) :
    IO Unit := do
  let id := DevTransfer.hex32 1
  let w := min (total - p) DevTransfer.pageItems
  let wide := ObservePage.sourceRowsPlan s id name chunk total p c
  let frozen ← match wide with
    | none => pure []
    | some pp => do
      let (h, a) := (ObservePage.FramePlan.page pp).denote
      let (bytes, _, _) ← capture fun o => DevProtocol.writeFrame o h a
      pure bytes
  for b in [0, 1, 2, 3, 16, 128, w - 1, w, DevTransfer.pageItems].eraseDups do
    let tag := s!"{name}-p{p}-c{c}-b{b}"
    let batched := ObservePage.sourceBatchPlan s id name chunk total p c b
    let problems : Array String ← match wide, batched with
      | none, none => do
        t.modify fun x => { x with none := x.none + 1 }
        pure #[]
      | some pp, some bp => do
        if bp.cache.isNone then
          t.modify fun x => { x with
            uncached := x.uncached + 1
            uncachedParts := x.uncachedParts + (if bp.atts == 0 then 0 else 1) }
        let H := (ObservePage.pageFrame pp).1
        let m := (ObserveEmit.partSums pp.count (pp.position + 1) pp.rows).1
        let D := dataOf pp
        let mut out := #[]
        unless bp.count == pp.count && bp.hdr == H && bp.atts == m && bp.dat == D do
          out := out.push s!"k {bp.count}/{pp.count} H {bp.hdr}/{H} m {bp.atts}/{m} D {bp.dat}/{D}"
        let (bytes, threw, blocks) ← capture fun o => ObservePage.write o (.batch bp)
        unless !threw && bytes == frozen && blocks do
          out := out.push s!"write threw={threw} equal={bytes == frozen} blocks={blocks}"
        let (h, a) := (ObservePage.FramePlan.batch bp).denote
        let (denoted, _, _) ← capture fun o => DevProtocol.writeFrame o h a
        unless denoted == frozen do out := out.push "denoted reply differs"
        pure out
      | some _, none => pure #["batched plan none, wide some"]
      | none, some _ => pure #["batched plan some, wide none"]
    t.modify fun x => { x with
      cases := x.cases + 1
      failed := x.failed + (if problems.isEmpty then 0 else 1) }
    unless problems.isEmpty do
      IO.println s!"n26-batch FAIL {tag}: {String.intercalate "; " problems.toList}"

def main (args : List String) : IO UInt32 := do
  let n := match args with
    | [a] => a.toNat?.getD 1100
    | _ => 1100
  let .ok s := build n | do
    IO.eprintln "n26-batch: fixture"
    return 2
  let t ← IO.mkRef ({} : Tally)
  for name in names do
    let total := totalOf s name
    for p in [0, 1, total / 2, DevTransfer.pageItems, total - 1, total].eraseDups do
      if p ≤ total then
        for c in [16777216, 32768, 4096, 300] do
          cell t s name total p c
  let x ← t.get
  IO.println (s!"n26-batch n={n} cases={x.cases} none={x.none} uncached={x.uncached} " ++
    s!"uncached_parts={x.uncachedParts} failed={x.failed}")
  return if x.failed == 0 then 0 else 1

end N26BatchProbe

def main (args : List String) : IO UInt32 := N26BatchProbe.main args
