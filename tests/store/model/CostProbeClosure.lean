import FvapiRef.Store.CostBound

/-! E-A40 slice 2a probe (closures): compiled allocation of `visitListFast` as
`decidePreparedFast` calls it (fresh cache, data shared) over record closures: every record of a
store image (`cost-corpus.py` → DIR, default `.lake/cost-corpus`) staged through `putRecord` +
`putBlob`, and synthetic shapes built from its records — a 64-deep history-node chain and a row
origin carrying a 64 KiB statement. Heartbeats here; `alloc-observe.sh` sees every window in
order and `alloc-pair.py` grades each row's model. -/

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost

/-- Heartbeats spent by `f x`; `x` comes from a ref read after the first counter read. -/
private def window {α β : Type} (x : α) (f : α → β) (consume : β → Nat) : IO Nat := do
  let cell ← IO.mkRef x
  let before ← IO.getNumHeartbeats
  let input ← cell.get
  if consume (f input) == 7777777 then IO.println "cost-probe-closure: unreachable"
  let after ← IO.getNumHeartbeats
  return after - before

/-- One flushed write per row: bpftrace shares the pipe, so a row split across buffer flushes
interleaves with its window lines. -/
private def row (label : String) (observed : Nat) (model : Charge) (bound : Option Charge := none) :
    IO Unit := do
  let charge := s!"{model.objects}/{model.others}/{model.bytes}"
  let b := match bound with
    | some c => s!" bound={c.objects}/{c.others}/{c.bytes}"
    | none => ""
  let out ← IO.getStdout
  out.putStr s!"cost-probe-closure: {label} heartbeats={observed} model={charge}{b}\n"
  out.flush

private def fail {α : Type} (what : String) : IO α :=
  throw (IO.userError s!"cost-probe-closure: {what}")

/-- A store envelope's kind + payload, when `bytes` decode to one. -/
private def envelope (bytes : ByteArray) : Option (Kind × Value) :=
  match Fvapi.Json.decode bytes with
  | .ok v => if textAt v "format" = "fvapi.store.v1" then (kindOfName (textAt v "kind")).map
      (fun k => (k, field v "payload")) else none
  | .error _ => none

/-- A staged record: file name, kind, payload, reference. -/
private abbrev Staged := String × Kind × Value × AnyRecordRef

/-- The image staged as the store holds it: `records/**` through `putRecord` (the payload
re-encoded; its reference must name the file), `blobs/**` through `putBlob`. -/
private def stage (dir : System.FilePath) : IO (CandidateData × List Staged) := do
  let mut data : CandidateData := {}
  let mut records : Array Staged := #[]
  for path in (← dir.walkDir).qsort (fun a b => a.toString < b.toString) do
    if ← path.isDir then continue
    let parts := path.toString.splitOn "/"
    -- Store paths split the digest: `<first 2 hex>/<rest>`.
    let name := ((path.parent.bind (·.fileName)).getD "") ++ path.fileName.getD "?"
    let raw ← IO.FS.readBinFile path
    if parts.contains "blobs" then
      match data.putBlob sha256 raw with
      | .ok (next, r) =>
        unless r.digest.hex == name do fail s!"blob {name} staged as {r.digest.hex}"
        data := next
      | .error _ => fail s!"putBlob {name}"
    else if parts.contains "records" then
      let some (kind, payload) := envelope raw | fail s!"envelope {name}"
      match data.putRecord sha256 kind payload with
      | .ok (next, r) =>
        unless r.digest.hex == name do fail s!"record {name} staged as {r.digest.hex}"
        data := next
        records := records.push (name, kind, payload, r)
      | .error _ => fail s!"putRecord {name}"
  return (data, records.toList)

/-- `v` with member `k` set to `x` (added when absent), members re-sorted. -/
private def withMember (v : Value) (k : String) (x : Value) : Value :=
  match v with
  | .obj ms => Value.object ((k, x) :: ms.filter (·.1 != k))
  | _ => v

private def refJson (r : AnyRecordRef) : Value :=
  Value.object [("kind", .str (kindName r.kind)), ("sha256", .str r.digest.hex),
    ("bytes", .int r.bytes)]

/-- `template` (a leaf) as a node of level 1 over one edge to `child`; the edge copies the node's
own counters, so `PayloadLocal .historyNode` holds (a last child may be of any size). -/
private def chainNode (template : Value) (child : AnyRecordRef) : Value :=
  let edge := Value.object [("first", field template "first"), ("last", field template "last"),
    ("count", field template "count"), ("blocks", field template "blocks"),
    ("object", refJson child)]
  withMember (withMember template "level" (.int 1)) "children" (.arr [edge])

private def put (data : CandidateData) (kind : Kind) (payload : Value) (what : String) :
    IO (CandidateData × AnyRecordRef) :=
  match data.putRecord sha256 kind payload with
  | .ok staged => pure staged
  | .error _ => fail s!"putRecord {what}"

private def visited : Except ReadError ReadCache × List ObjectKey → Nat
  | (.ok cache, reads) => cache.length + reads.length
  | (.error _, reads) => 1000000 + reads.length

def main (args : List String) : IO UInt32 := do
  let (corpus, records) ← stage (args.headD ".lake/cost-corpus")
  IO.println s!"cost-probe-closure: records={records.length} objects={corpus.objectCount}"
  let some (_, _, node, leaf) := records.find? (fun (_, k, _, _) => k == .historyNode)
    | fail "no history node"
  let some (_, _, origin, _) := records.find?
      (fun (_, k, p, _) => k == .rowOrigin && textAt p "origin" == "request")
    | fail "no request row origin"
  let mut data := corpus
  let mut tip := leaf
  for i in [0:64] do
    let (next, r) ← put data .historyNode (chainNode node tip) s!"chain {i}"
    data := next
    tip := r
  let statement := Value.str ("".pushn 'a' 65536)
  let (staged, big) ← put data .rowOrigin (withMember origin "statement" statement) "big statement"
  let observed := staged.observe
  let model := visitListCharge sha256 observed (observeCharge staged)
    (readObjectCharge payloadAdmissibleCharge) valueEdgesCharge readFresh
  let bound := visitListBound sha256 observed (observeCharge staged)
  let roots := records.map (fun (_, _, _, r) => ObjectRef.record r) ++ [.record tip, .record big]
  -- Lazy closed terms (schemas, `addressKeyBudget`, `payloadEdges`' kind index): one warm-up walk.
  let warm := roots.foldl (fun n r => n + visited (visitListFast sha256 observed [] [r])) 0
  IO.println s!"cost-probe-closure: warm={warm}"
  for (name, kind, _, r) in records do
    let refs := [ObjectRef.record r]
    row s!"dfs.{kindName kind}.{name.take 12}"
      (← window refs (visitListFast sha256 observed []) visited) (model refs) (bound refs)
  let chain := [ObjectRef.record tip]
  row "dfs.chain.64" (← window chain (visitListFast sha256 observed []) visited) (model chain)
    (bound chain)
  let large := [ObjectRef.record big]
  row "dfs.big.64k" (← window large (visitListFast sha256 observed []) visited) (model large)
    (bound large)
  row s!"dfs.all.{roots.length}" (← window roots (visitListFast sha256 observed []) visited)
    (model roots) (bound roots)
  -- Keeps `data` + every root shared through the windows above.
  IO.println s!"cost-probe-closure: kept={staged.objectCount + roots.length + chain.length}"
  return 0
