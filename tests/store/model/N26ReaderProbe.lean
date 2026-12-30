import Fvapi.Store.ObserveRows
import FvapiRef.Store.ObserveRows

/-! SW-N26s c2b observable v2 (design `.scratch/u4/w3/n26/n26c2b-observable.md`, runner
`tests/store/model/n26-readers.py`): every observation section's page rows through the shipped
entry `ObserveRows.sectionRows`, then the count pass's widths (`ObserveRows.widthSum`: each row's
item built + measured), over tables built by `ModelTables.Tables.step` (well-formed by
construction) whose histories hold `n` entries. One `fresh-observe.py` region per section, called
twice (cold, then warm) through ref'd closures; it returns its rows, which the caller keeps until
both passes end (live at return = the rows). Every input is built before the regions; the rows are
checked against the frozen windows outside them. Directory 5 + file 10 = the long buckets;
directory 7 + file 12 = short ones after them; both directories and file 12 hold a synced stable
version. Controls: a held history copy, per-entry transients, none. -/

open Fvapi.Store Fvapi.Json

namespace N26ReaderProbe

/-- 32 lowercase hex digits of `2⁴⁰ + i`: one width for every `i < 2⁴⁰`. -/
def ticket (i : Nat) : String :=
  let digits := Nat.toDigits 16 (1099511627776 + i)
  String.ofList (List.replicate (32 - digits.length) '0' ++ digits)

/-- The page source every region reads (built before the regions). -/
structure Env where
  machine : ModelIO.Machine
  acks : Hist Acknowledgment
  accepted : List String
  size : Nat
  regions : ObservePages.Regions

/-- Section `name`'s page rows `[p, p + k)` + their count-pass widths. -/
@[inline] def rows (e : Env) (name : String) (p k : Nat) : List ObserveRows.Row × Nat :=
  let rs := ObserveRows.sectionRows (some e.machine) e.acks e.accepted e.size e.regions name p k
  (rs, ObserveRows.widthSum rs.length rs)

@[noinline, export n26_rd_model]
def rdModel (e : Env) (p k : Nat) : List ObserveRows.Row × Nat := rows e "model" p k
@[noinline, export n26_rd_counts]
def rdCounts (e : Env) (p k : Nat) : List ObserveRows.Row × Nat := rows e "counts" p k
@[noinline, export n26_rd_events]
def rdEvents (e : Env) (p k : Nat) : List ObserveRows.Row × Nat := rows e "events" p k
@[noinline, export n26_rd_inodes]
def rdInodes (e : Env) (p k : Nat) : List ObserveRows.Row × Nat := rows e "inodes" p k
@[noinline, export n26_rd_bindings]
def rdBindings (e : Env) (p k : Nat) : List ObserveRows.Row × Nat := rows e "bindings" p k
@[noinline, export n26_rd_fwin]
def rdFileWindows (e : Env) (p k : Nat) : List ObserveRows.Row × Nat :=
  rows e "file_windows" p k
@[noinline, export n26_rd_fpend]
def rdFilePending (e : Env) (p k : Nat) : List ObserveRows.Row × Nat :=
  rows e "file_pending" p k
@[noinline, export n26_rd_dwin]
def rdDirWindows (e : Env) (p k : Nat) : List ObserveRows.Row × Nat :=
  rows e "directory_windows" p k
@[noinline, export n26_rd_dstab]
def rdDirStable (e : Env) (p k : Nat) : List ObserveRows.Row × Nat :=
  rows e "directory_stable" p k
@[noinline, export n26_rd_dpend]
def rdDirPending (e : Env) (p k : Nat) : List ObserveRows.Row × Nat :=
  rows e "directory_pending" p k
@[noinline, export n26_rd_dpb]
def rdDirPendingBindings (e : Env) (p k : Nat) : List ObserveRows.Row × Nat :=
  rows e "directory_pending_bindings" p k
@[noinline, export n26_rd_files]
def rdFiles (e : Env) (p k : Nat) : List ObserveRows.Row × Nat := rows e "files" p k
@[noinline, export n26_rd_data]
def rdData (e : Env) (p k : Nat) : List ObserveRows.Row × Nat := rows e "data" p k
@[noinline, export n26_rd_acks]
def rdAcks (e : Env) (p k : Nat) : List ObserveRows.Row × Nat := rows e "acknowledgments" p k
@[noinline, export n26_rd_accepted]
def rdAccepted (e : Env) (p k : Nat) : List ObserveRows.Row × Nat := rows e "accepted" p k

/-- Control: the acknowledgment history copied + held while measured (peak ∝ n). -/
@[noinline, export n26_ctl_copy]
def ctlCopy (e : Env) : Nat := (e.acks.map id).length

/-- Control: one transient string per acknowledgment, each dropped at once (alloc ∝ n, flat
peak). -/
@[noinline, export n26_ctl_churn]
def ctlChurn (e : Env) : Nat := e.acks.newest.foldl (fun c a => c + (a.ticket ++ "!").length) 0

/-- Control: the cached size (no allocation). -/
@[noinline, export n26_ctl_none]
def ctlNone (e : Env) : Nat := e.acks.size

/-- Every section, in the descriptor's order, with its region function. -/
def sections : List (String × (Env → Nat → Nat → List ObserveRows.Row × Nat)) :=
  [("model", rdModel), ("counts", rdCounts), ("events", rdEvents), ("inodes", rdInodes),
    ("bindings", rdBindings), ("file_windows", rdFileWindows), ("file_pending", rdFilePending),
    ("directory_windows", rdDirWindows), ("directory_stable", rdDirStable),
    ("directory_pending", rdDirPending), ("directory_pending_bindings", rdDirPendingBindings),
    ("files", rdFiles), ("data", rdData), ("acknowledgments", rdAcks), ("accepted", rdAccepted)]

/-- One tables step; a refused step = a fixture defect. -/
def stepE (t : ModelTables.Tables) (op : PersistenceOp) : Except String ModelTables.Tables :=
  match t.step op with
  | .ok t' => .ok t'
  | .error _ => .error "fixture step refused"

/-- Directory 5's pending op `j` of `n`. Shape `a`: one binding per version (n0 re-edited).
Shape `b`: n0 n1 n2 re-edited (three bindings per version), all three erased mid-history (versions
of 2, 1, 0 bindings), then re-added. -/
def dirOp (shape : String) (n j : Nat) : PersistenceOp :=
  if shape == "a" then .namespace 5 "n0" (some 100)
  else
    let mid := n / 2
    if mid ≤ j ∧ j < mid + 3 then .namespace 5 s!"n{j - mid}" none
    else if mid + 3 ≤ j ∧ j < mid + 6 then .namespace 5 s!"n{j - mid - 3}" (some 100)
    else .namespace 5 s!"n{j % 3}" (some 100)

/-- The page source. Directory 5: a synced stable version (n0 | n0 n1 n2), then `n` pending
versions; directory 7: a synced stable version (s0), then two pending versions (2 + 3 bindings).
File 10: `n` pending images; file 12: a synced stable image + two pending images. Image `i`:
1 byte (shape `a`) | 10 bytes (`b`), every byte `i % 251 + 1` (distinct neighbours), chunk size
4 (1 | 3 parts). `n` acknowledgments, accepted tickets + events (distinct values); 3 counters. -/
def build (shape : String) (n : Nat) : Except String Env := do
  let size := 4
  let width := if shape == "a" then 1 else 10
  let node (id i : Nat) : Inode :=
    ⟨id, 1, .regular, ⟨Array.replicate width (UInt8.ofNat (i % 251 + 1))⟩⟩
  let mut t := ModelTables.Tables.ofPersistence ModelIO.freshParent
  t ← stepE t (.createDirectory 5)
  for name in (if shape == "a" then ["n0"] else ["n0", "n1", "n2"]) do
    t ← stepE t (.namespace 5 name (some 100))
  t ← stepE t (.syncDirectory 5)
  for j in List.range n do
    t ← stepE t (dirOp shape n j)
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
  let acks := Hist.ofList ((List.range n).map fun i => (⟨ticket i, i + 1⟩ : Acknowledgment))
  return ⟨machine, acks, (List.range n).map ticket, size, ObservePages.regionsOf t.core size⟩

/-- The short bucket's item count (directory 7 | file 12, after the long bucket). -/
def otherCount (shape name : String) : Option Nat :=
  match name with
  | "directory_pending" => some 2
  | "directory_pending_bindings" => some 5
  | "file_pending" => some 2
  | "files" => some 2
  | "data" => some (if shape == "a" then 2 else 6)
  | _ => none

/-- The long bucket's first item in its section (live + stable regions before the pending ones). -/
def longStart (e : Env) (name : String) : Nat :=
  match name with
  | "files" => e.regions.live + e.regions.stable
  | "data" => e.regions.liveParts + e.regions.stableParts
  | _ => 0

/-- The slice's first item: oldest 0, long+1 = the long bucket's second item, middle total / 2
(+ 1 | + 2: every part offset of a 3-part image under shape `b`), newest total − k, other = the
short bucket's first item (the long bucket skipped whole; a section without one = newest), end =
total (the terminal read). -/
def position (e : Env) (target shape name : String) (total k : Nat) : Nat :=
  match target with
  | "oldest" => 0
  | "long+1" => longStart e name + 1
  | "middle" => total / 2
  | "middle+1" => total / 2 + 1
  | "middle+2" => total / 2 + 2
  | "other" =>
    match otherCount shape name with
    | some c => total - c
    | none => total - k
  | "end" => total
  | _ => total - k

/-- A row's shape without its absolute ordinals (equal across `n` on a matched slice). -/
def mark : ObserveRows.Row → String
  | .model _ => "m"
  | .count _ => "c"
  | .event _ => "e"
  | .image _ _ => "i"
  | .window _ key slot => s!"w{key}{if slot.stable.isSome then "s" else ""}"
  | .pending _ _ _ img => s!"p{img.bytes.size}"
  | .dirWindow d _ => s!"dw{d}"
  | .dirStable d name _ j => s!"ds{d}{name}{j}"
  | .version d _ v => s!"v{d}.{ObservePages.nameCount v}"
  | .dirBinding d _ name _ i => s!"db{d}{name}{i}"
  | .binding parent name _ => s!"b{parent}{name}"
  | .ack _ => "a"
  | .accepted _ _ => "t"
  | .file _ inode => s!"f{inode.bytes.size}"
  | .data _ offset _ part => s!"d{offset}/{part.2}"

/-- A borrowed part as comparable data: its buffer, start + length. -/
def partKey (part : DevTransfer.Part) : Bytes × Nat × Nat := (part.1.source, part.1.start, part.2)

/-- Outside the regions: the rows' items = the frozen window's (`ObservePages.sectionWindow`) and,
for `data`, the rows' parts = the frozen parts (`ObservePages.dataParts`). -/
def identical (e : Env) (name : String) (p k : Nat) (rs : List ObserveRows.Row) : Bool :=
  rs.map ObserveRows.Row.build ==
      ObservePages.sectionWindow (some e.machine) e.acks e.accepted e.size e.regions name p k &&
    (name != "data" ||
      (rs.filterMap ObserveRows.Row.part?).map partKey ==
        (ObservePages.dataParts (some e.machine) e.size e.regions p k).map partKey)

/-- The control regions, each called twice; their report line. -/
def controls (e : Env) : IO String := do
  let copy ← IO.mkRef ctlCopy
  let churn ← IO.mkRef ctlChurn
  let zero ← IO.mkRef ctlNone
  let mut seen : Array String := #[]
  for pass in [0, 1] do
    seen := seen.push s!"copy:{pass}:{(← copy.get) e}"
    seen := seen.push s!"churn:{pass}:{(← churn.get) e}"
    seen := seen.push s!"none:{pass}:{(← zero.get) e}"
  return s!"n26-rd-ctl: {" ".intercalate seen.toList}"

/-- The report: stdout, and the file `report` when given (the observer keeps its own trace alone,
so the runner reads the child's lines from that file). -/
def emit (report : Option String) (lines : List String) : IO Unit := do
  for line in lines do
    IO.println line
  if let some path := report then
    IO.FS.writeFile path (String.join (lines.map (· ++ "\n")))

/-- Arguments: n, shape `a` | `b`, then `controls` | target (`oldest` `long+1` `middle`
`middle+1` `middle+2` `newest` `other` `end`), k, a comma list of sections; then optionally a
report file. Reports `n26-rd: … name:pass:total:p:rows:width …`, then (outside the regions)
`n26-rd-ident:` + `n26-rd-mark:`, and `n26-rd-done kept=0` once the kept rows are released. -/
def main (args : List String) : IO UInt32 := do
  let usage := "usage: N a|b (controls | TARGET K SECTION,…) [REPORT]"
  let targets := ["oldest", "long+1", "middle", "middle+1", "middle+2", "newest", "other", "end"]
  let count :: shape :: rest := args | do IO.eprintln usage; return 2
  let some n := count.toNat? | do IO.eprintln usage; return 2
  unless shape == "a" || shape == "b" do IO.eprintln usage; return 2
  let env ← match build shape n with
    | .ok e => pure e
    | .error msg => do IO.eprintln s!"n26-rd: {msg}"; return 1
  if rest.head? == some "controls" then
    unless rest.length ≤ 2 do IO.eprintln usage; return 2
    let line ← controls env
    emit (rest.drop 1).head? [line, "n26-rd-done kept=0"]
    return 0
  let target :: kText :: names :: report := rest | do IO.eprintln usage; return 2
  unless report.length ≤ 1 do IO.eprintln usage; return 2
  let some k := kText.toNat? | do IO.eprintln usage; return 2
  unless targets.contains target do IO.eprintln usage; return 2
  let wanted := names.splitOn ","
  unless wanted.all (fun w => sections.any (·.1 == w)) do IO.eprintln usage; return 2
  let calls ← (sections.filter fun s => wanted.contains s.1).mapM fun s => do
    let total := ObservePages.sectionTotal (some env.machine) env.acks env.accepted env.size
      env.regions s.1
    return (s.1, total, position env target shape s.1 total k, ← IO.mkRef s.2)
  let mut seen : Array String := #[]
  let mut kept : Array (String × Nat × List ObserveRows.Row) := #[]
  for pass in [0, 1] do
    for (name, total, p, f) in calls do
      let (rs, w) := (← f.get) env p k
      seen := seen.push s!"{name}:{pass}:{total}:{p}:{rs.length}:{w}"
      kept := kept.push (name, p, rs)
  let main := s!"n26-rd: n={n} shape={shape} target={target} k={k} {" ".intercalate seen.toList}"
  let last := kept.toList.drop calls.length
  let ident := last.map fun (name, p, rs) =>
    s!"{name}:{if identical env name p k rs then "ok" else "BAD"}"
  let marks := last.map fun (name, _, rs) => s!"{name}:{",".intercalate (rs.map mark)}"
  kept := #[]
  emit report.head? [main, s!"n26-rd-ident: {" ".intercalate ident}",
    s!"n26-rd-mark: {" ".intercalate marks}", s!"n26-rd-done kept={kept.size}"]
  return 0

end N26ReaderProbe

def main (args : List String) : IO UInt32 := N26ReaderProbe.main args
