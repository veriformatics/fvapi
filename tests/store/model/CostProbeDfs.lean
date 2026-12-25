import Fvapi.Store.CostBound

/-! E-A40 slice 2a probe (DFS seam): compiled allocation of `visitListFast` over staged blob
closures (fan-out past each map `expand`, duplicates = cache hits, a missing blob, an invalid
reference) and of its runtime primitives (`lean_string_data`, `List.toByteArray`, the store digest,
reference validity, `CandidateData.observe`). Heartbeats here; `alloc-observe.sh` sees every
window in order and `alloc-pair.py` grades each row's model. -/

open Fvapi.Store Fvapi.Store.Cost

/-- Heartbeats spent by `f x`; `x` comes from a ref read after the first counter read. -/
private def window {α β : Type} (x : α) (f : α → β) (consume : β → Nat) : IO Nat := do
  let cell ← IO.mkRef x
  let before ← IO.getNumHeartbeats
  let input ← cell.get
  if consume (f input) == 7777777 then IO.println "cost-probe-dfs: unreachable"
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
  out.putStr s!"cost-probe-dfs: {label} heartbeats={observed} model={charge}{b}\n"
  out.flush

private def blob (i : Nat) : Bytes := (toString (i + 1000)).toUTF8.data.toList

private def stage (n : Nat) : IO (CandidateData × List ObjectRef) := do
  let mut data : CandidateData := {}
  let mut refs : Array ObjectRef := #[]
  for i in [0:n] do
    match data.putBlob sha256 (blob i) with
    | .ok (next, r) =>
      data := next
      refs := refs.push (.blob r)
    | .error _ => throw (IO.userError "cost-probe-dfs: putBlob")
  return (data, refs.toList)

private def visited : Except ReadError ReadCache × List ObjectKey → Nat
  | (.ok cache, reads) => cache.length + reads.length
  | (.error _, reads) => 1000000 + reads.length

private def tag : SourceRead → Nat
  | .missing => 0 | .wrongNode => 1 | .io .. => 2 | .bytes b => 3 + b.length

private def readTag : Except ReadError ObjectValue → Nat
  | .ok _ => 1
  | .error _ => 2

def main (args : List String) : IO UInt32 := do
  let sizes := if args.isEmpty then [1, 2, 12, 13, 25, 64, 1024] else args.filterMap String.toNat?
  -- Primitives.
  let texts := [1, 22, 23, 24, 64, 65, 100, 1000].map (fun k => (s!"ascii.{k}", "".pushn 'a' k)) ++
    [("utf8.30x2", "".pushn 'é' 30), ("utf8.3x3", "".pushn '✓' 3)]
  for (label, s) in texts do
    row s!"stringData.{label}" (← window s String.toList List.length) (stringData s)
  for n in [0, 1, 2, 3, 6, 7, 64, 1000] do
    let bytes := List.replicate n (7 : UInt8)
    row s!"toByteArray.{n}" (← window bytes List.toByteArray ByteArray.size) (toByteArrayCharge n)
    row s!"sha256.{n}" (← window bytes sha256 (fun d => d.hex.length)) (sha256Charge n)
  let (data, refs) ← stage 4
  let observed := data.observe
  match refs with
  | first :: _ =>
    row "refValid.blob" (← window first (fun r => if r.Valid then 1 else 0) id)
      (refValidCharge first)
    let key := objectKey first
    row "observe.hit" (← window key observed tag) (observeCharge data key)
    let absent : ObjectRef := .blob ⟨sha256 (blob 999), 4⟩
    row "observe.miss" (← window (objectKey absent) observed tag)
      (observeCharge data (objectKey absent))
    let source := observed key
    row "readBlob.ok" (← window (first, source) (fun (r, s) => readObject sha256 r s) readTag)
      (readObjectCharge payloadAdmissibleCharge first source true)
  | [] => throw (IO.userError "cost-probe-dfs: no refs")
  -- The walk's fuel (`addressKeyBudget` = 2^513 + 1) is a GMP number: each fresh key decrements it.
  row "bigNat.sub" (← window addressKeyBudget (fun n => n - 1) (fun m => if m == 0 then 0 else 1))
    (predCharge addressKeyBudget)
  let twoLimbs := 2 ^ 64 + 5
  row "bigNat.sub.2limbs" (← window twoLimbs (fun n => n - 1) (fun m => if m == 0 then 0 else 1))
    (predCharge twoLimbs)
  -- Lazy closed terms (`visitListFast`'s empty cache, `addressKeyBudget`): one warm-up walk.
  IO.println s!"cost-probe-dfs: warm={visited (visitListFast sha256 observed [] refs)}"
  -- DFS over staged blob closures.
  for n in sizes do
    let (data, refs) ← stage n
    let observed := data.observe
    let model := visitListCharge sha256 observed (observeCharge data)
      (readObjectCharge payloadAdmissibleCharge) valueEdgesCharge readFresh
    let bound := visitListBound sha256 observed (observeCharge data)
    row s!"dfs.fanout.{n}" (← window refs (visitListFast sha256 observed []) visited) (model refs)
      (bound refs)
    let doubled := refs ++ refs.take 8
    row s!"dfs.duplicates.{n}" (← window doubled (visitListFast sha256 observed []) visited)
      (model doubled) (bound doubled)
    let missing := refs.take 3 ++ [.blob ⟨sha256 (blob 999999), 7⟩]
    row s!"dfs.missing.{n}" (← window missing (visitListFast sha256 observed []) visited)
      (model missing) (bound missing)
    let invalid := refs.take 3 ++ [.blob ⟨⟨"xyz"⟩, 7⟩]
    row s!"dfs.invalid.{n}" (← window invalid (visitListFast sha256 observed []) visited)
      (model invalid) (bound invalid)
    -- Keeps `data` + `refs` shared through every window above.
    IO.println s!"cost-probe-dfs: n={n} kept={data.objectCount + refs.length}"
  IO.println s!"cost-probe-dfs: kept={data.objectCount + refs.length}"
  return 0
