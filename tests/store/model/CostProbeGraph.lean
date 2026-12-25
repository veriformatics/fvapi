import Fvapi.Store.Candidates
import Fvapi.Store.CostJson
import Fvapi.Store.CostTree
import Fvapi.Store.CostPut

/-! E-A40 slice 2a probe (graph seam): compiled allocation of the store's TreeMap inserts on a
shared CandidateData (n staged objects), the JSON decoder by input shape + size, and record
decoding, observed by heartbeats here and by `alloc-observe.sh` (every window, in order).
Mode `tree [n…]`: tree-map insert nodes (heartbeat delta − calibrated base) vs `insertTwin`
on a mirror tree (same keys + order ⇒ same shape) + its two plants; rc 1 on a criterion
breach (sheet: TreeMap insert slice). Mode `put [DIR[,DIR…] [n…]]`: `putRecord` on every record
of the store images (later images = held-out rows) + a statement ladder + a size-only adversary
per kind, on shared maps (sheet: putRecord slice). -/

open Fvapi.Store Fvapi.Store.Cost Fvapi.Json

/-- Heartbeats spent by `f x`; `x` comes from a ref read after the first counter read. -/
private def window {α β : Type} (x : α) (f : α → β) (consume : β → Nat) : IO Nat := do
  let cell ← IO.mkRef x
  let before ← IO.getNumHeartbeats
  let input ← cell.get
  if consume (f input) == 7777777 then IO.println "cost-probe-graph: unreachable"
  let after ← IO.getNumHeartbeats
  return after - before

/-- One window's row; `model` = the charge's objects/others/bytes (`alloc-pair.py` grades it
against the paired observer window). -/
private def row (label : String) (observed : Nat) (model : Option Charge := none) : IO Unit :=
  let modelled := match model with
    | some c => s!" model={c.objects}/{c.others}/{c.bytes}"
    | none => ""
  -- One flushed write per row: bpftrace's window lines share the observer's stdout.
  do
    let out ← IO.getStdout
    out.putStr s!"cost-probe-graph: {label} heartbeats={observed}{modelled}\n"
    out.flush

private def blob (i : Nat) : Bytes := (toString i).toUTF8.data.toList

private def staged (n : Nat) : IO CandidateData := do
  let mut data : CandidateData := {}
  for i in [0:n] do
    match data.putBlob sha256 (blob i) with
    | .ok (next, _) => data := next
    | .error _ => throw (IO.userError "cost-probe-graph: putBlob")
  return data

private def objects : Except ReadError (CandidateData × BlobRef) → Nat
  | .ok (data, _) => data.objectCount
  | .error _ => 0

private def decoded : Except DecodeError Value → Nat
  | .ok _ => 1
  | .error _ => 0

/-! ### Mode `tree` -/

private abbrev Tree (κ : Type) := Std.DTreeMap.Internal.Impl κ (fun _ => Unit)

/-- Plant: every level charged one node (the twin's rotation charge dropped). -/
private def flatNodes {κ : Type} [Ord κ] (k : κ) : Tree κ → Nat
  | .leaf => 1
  | .inner _ k' _ l r =>
    match compare k k' with
    | .lt => flatNodes k l + 1
    | .gt => flatNodes k r + 1
    | .eq => 1

open Std.DTreeMap.Internal in
/-- Probe-side exact model: `(insert!, nodes, result's left child fresh, right child fresh)`;
a double rotation / three-node case costs its inner grandchild's node only when that grandchild
is shared (not built by this insert). -/
private def exactNodes {κ : Type} [Ord κ] (k : κ) : Tree κ → Tree κ × Nat × Bool × Bool
  | .leaf => (.inner 1 k () .leaf .leaf, 1, false, false)
  | .inner sz k' v' l r =>
    match compare k k' with
    | .lt =>
      let (d, n, dl, dr) := exactNodes k l
      let res := Impl.balanceL! k' v' d r
      match d, r with
      | .inner _ _ _ .leaf (.inner ..), .leaf => (res, n + (if dr then 1 else 2), true, true)
      | .inner _ _ _ (.inner ..) .leaf, .leaf => (res, n + 1, dl, true)
      | .inner ls _ _ (.inner lls ..) (.inner lrs ..), .inner rs .. =>
        if delta * rs < ls then
          if lrs < ratio * lls then (res, n + 1, dl, true)
          else (res, n + (if dr then 1 else 2), true, true)
        else (res, n + 1, true, false)
      | _, _ => (res, n + 1, true, false)
    | .gt =>
      let (d, n, dl, dr) := exactNodes k r
      let res := Impl.balanceR! k' v' l d
      match l, d with
      | .leaf, .inner _ _ _ (.inner ..) .leaf => (res, n + (if dl then 1 else 2), true, true)
      | .leaf, .inner _ _ _ .leaf (.inner ..) => (res, n + 1, true, dr)
      | .inner ls .., .inner rs _ _ (.inner rls ..) (.inner rrs ..) =>
        if delta * ls < rs then
          if rls < ratio * rrs then (res, n + 1, true, dr)
          else (res, n + (if dl then 1 else 2), true, true)
        else (res, n + 1, false, true)
      | _, _ => (res, n + 1, false, true)
    | .eq => (.inner sz k () l r, 1, false, false)

private def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- `0, 2, …, 2(n−1)` in `order` (shuffled = seeded Fisher–Yates). -/
private def orderedKeys (order : String) (n : Nat) (seed : Nat := 12345) : List Nat := Id.run do
  let keys := (List.range n).map (2 * ·)
  match order with
  | "ascending" => return keys
  | "descending" => return keys.reverse
  | _ =>
    let mut a := keys.toArray
    let mut s := seed
    for i in [0:n] do
      let j := n - 1 - i
      s := lcg s
      a := a.swapIfInBounds j (s % (j + 1))
    return a.toList

/-- Gaps {0, n/2, n} + 16 seeded. -/
private def probeGaps (n : Nat) : List Nat := Id.run do
  let mut s := n + 7
  let mut out := [0, n / 2, n]
  for _ in [0:16] do
    s := lcg s
    out := out ++ [s % (n + 1)]
  return out

private def recordRef : AnyRecordRef := ⟨.generation, ⟨""⟩, 0⟩

private def boundData (keys : List Nat) : IO CandidateData :=
  keys.foldlM (init := {}) fun data k =>
    match data.bind (.audit k) recordRef with
    | .ok next => pure next
    | .error _ => throw (IO.userError "cost-probe-graph: bind")

private def mirrorTree {κ : Type} [Ord κ] (keys : List κ) : Tree κ :=
  (keys.foldl (fun (m : Std.TreeMap κ Unit) k => m.insert k ()) {}).inner.inner

/-- Logical-map insert (`CandidateData.bind`); the input pair is built outside the window. -/
private def bindWindow (data : CandidateData) (key : Nat) : IO Nat :=
  window (data, LogicalRef.audit key) (fun (d, l) => d.bind l recordRef) fun
    | .ok _ => 1
    | .error _ => 0

/-- Object-map insert (`CandidateData.putBlob`). -/
private def blobWindow (data : CandidateData) (bytes : Bytes) : IO Nat :=
  window (data, bytes) (fun (d, b) => d.putBlob sha256 b) objects

private structure Tally where
  rows : Nat := 0
  exact : Nat := 0
  within : Nat := 0
  breach : Nat := 0
  below : Nat := 0
  plantPath : Nat := 0
  plantRotation : Nat := 0
  doubles : Nat := 0
  model : Nat := 0
  shared : Nat := 0

private def Tally.report (t : Tally) (label : String) : IO Unit :=
  IO.println (s!"cost-probe-graph: tree.{label} rows={t.rows} exact={t.exact} " ++
    s!"within={t.within} unsound={t.breach} below={t.below} plantPath={t.plantPath} " ++
    s!"plantRotation={t.plantRotation} doubles={t.doubles} modelMiss={t.model} " ++
    s!"sharedDoubleRows={t.shared}")

/-- One insert: observed nodes vs the twin (`flat` = rotation plant, 1 = path plant). -/
private def treeRow (t : Tally) (label : String) (heartbeats base twin flat exact bound : Nat)
    (loud : Bool) : IO Tally := do
  let obs := heartbeats - base
  let verdict :=
    if heartbeats ≤ base then "CALIBRATION"
    else if obs > twin then "UNSOUND"
    else if obs < flat then "BELOW"
    else if obs == twin then "exact" else "within"
  if loud || !(verdict == "exact" || verdict == "within") || obs != exact then
    IO.println (s!"cost-probe-graph: tree.{label} heartbeats={heartbeats} nodes={obs} " ++
      s!"twin={twin} flat={flat} exactModel={exact} bound={bound} {verdict}")
  let bad := verdict == "UNSOUND" || verdict == "CALIBRATION"
  return { t with
    rows := t.rows + 1
    exact := t.exact + (if verdict == "exact" then 1 else 0)
    within := t.within + (if verdict == "within" then 1 else 0)
    breach := t.breach + (if bad then 1 else 0)
    below := t.below + (if verdict == "BELOW" then 1 else 0)
    plantPath := t.plantPath + (if obs > 1 then 1 else 0)
    plantRotation := t.plantRotation + (if obs > flat then 1 else 0)
    doubles := t.doubles + (twin - flat)
    model := t.model + (if obs == exact then 0 else 1)
    shared := t.shared + (if exact > flat then 1 else 0) }

/-- Rows of one shared logical map (keys `2i` in `keys`' order) at the gaps `2g + 1`. -/
private def mapRows (t : Tally) (label : String) (base n : Nat) (keys gaps : List Nat)
    (loud : Bool) : IO Tally := do
  let data ← boundData keys
  let tree := mirrorTree keys
  let mut t := t
  for g in gaps do
    let key := 2 * g + 1
    t ← treeRow t s!"{label}.g{g}" (← bindWindow data key) base (insertTwin key () tree).2
      (flatNodes key tree) (exactNodes key tree).2.1 (2 * heightBound n + 1) loud
  if data.objectCount == 7777777 then IO.println "cost-probe-graph: unreachable"
  return t

/-- `tree [seeds] [n…]`: exhaustive small maps, `seeds` shuffled orders per size 8…48 (all
gaps), the large sizes, then object-map rows. -/
private def treeMode (seeds : Nat) (sizes : List Nat) : IO UInt32 := do
  let base := (← bindWindow {} 1) - 1
  IO.println s!"cost-probe-graph: tree.calibration bind base={base}"
  let mut bad := 0
  for order in ["ascending", "descending", "shuffled"] do
    let mut t : Tally := {}
    for n in [1:49] do
      t ← mapRows t s!"{order}.n{n}" base n (orderedKeys order n) (List.range (n + 1)) false
    t.report s!"{order}.small"
    bad := bad + t.breach + t.below + t.model
  let mut search : Tally := {}
  for seed in [1:seeds + 1] do
    for n in [8:49] do
      search ← mapRows search s!"seed{seed}.n{n}" base n (orderedKeys "shuffled" n seed)
        (List.range (n + 1)) false
  search.report s!"search.seeds{seeds}"
  bad := bad + search.breach + search.below + search.model
  for n in sizes do
    for order in ["ascending", "shuffled"] do
      let large ← mapRows {} s!"{order}.n{n}" base n (orderedKeys order n) (probeGaps n) true
      large.report s!"{order}.n{n}"
      bad := bad + large.breach + large.below + large.model
  let probeBlob (j : Nat) : Bytes := blob (10000000 + j)
  let blobBase := (← blobWindow {} (probeBlob 99)) - 1
  IO.println s!"cost-probe-graph: tree.calibration putBlob base={blobBase}"
  for n in sizes do
    let data ← staged n
    let tree := mirrorTree ((List.range n).map fun i => (sha256 (blob i)).hex)
    let mut t : Tally := {}
    for j in [0:4] do
      let bytes := probeBlob j
      let key := (sha256 bytes).hex
      t ← treeRow t s!"putBlob.n{n}.b{j}" (← blobWindow data bytes) blobBase
        (insertTwin key () tree).2 (flatNodes key tree) (exactNodes key tree).2.1
        (2 * heightBound n + 1) true
    IO.println s!"cost-probe-graph: n={n} kept={data.objectCount}"
    t.report s!"putBlob.n{n}"
    bad := bad + t.breach + t.below + t.model
  return if bad == 0 then 0 else 1

/-- Shapes the store reaches: one long `source`-sized string, a wide object, a long array. -/
private def shapes : List (String × Value) :=
  [64, 1024, 16384, 65536].map (fun k => (s!"string.{k}",
    Value.object [("s", .str ("".pushn 'a' k))])) ++
  [16, 256].map (fun k => (s!"object.{k}",
    Value.object ((List.range k).map fun i => (s!"k{i + 1000}", Value.int (Int.ofNat i))))) ++
  [16, 1024].map (fun k => (s!"array.{k}",
    Value.arr ((List.range k).map fun i => Value.object [("n", .int (Int.ofNat i))])))

/-- Raw JSON texts: escapes, scalars, nesting, whitespace, unsorted keys and every error class. -/
private def texts : List (String × String) :=
  [("numbers", "[1,-23,0,456789]"), ("literals", "{\"t\":true,\"f\":false,\"n\":null}"),
   ("escapes", "{\"e\":\"a\\\"b\\\\c\\nd\\u00e9\"}"),
   ("surrogate", "{\"p\":\"\\ud83d\\ude00\"}"),
   ("nested", "[[],{},[[1]],{\"a\":{\"b\":[]}}]"),
   ("spaces", " {\"a\" : 1 , \"b\":[ 2 ,3 ] } "), ("unsorted", "{\"b\":1,\"a\":2,\"c\":3}"),
   ("utf8", "\"h\u00e9llo w\u00f6rld \u2713\""), ("duplicate", "{\"a\":1,\"a\":2}"),
   ("badLiteral", "{\"a\":tru}"), ("truncated", "[1,2"), ("badEscape", "\"\\u12\""),
   -- `Int.ofNat` past `LEAN_MAX_SMALL_INT` (2^31 - 1) allocates a GMP-backed big integer.
   ("int.2147483647", "2147483647"), ("int.2147483648", "2147483648"),
   ("int.-2147483647", "-2147483647"), ("int.-2147483648", "-2147483648"),
   ("int.-2147483649", "-2147483649"), ("int.4294967295", "4294967295"),
   ("int.4294967296", "4294967296"), ("int.-4294967296", "-4294967296"),
   ("int.9007199254740991", "9007199254740991"), ("int.-9007199254740991", "-9007199254740991"),
   ("int.9007199254740992", "9007199254740992"), ("int.ints", "[2147483648,-3,-2147483648,7]")]

/-! ### Mode `put` -/

/-- Every record file of a store image directory as (file name, kind, payload). -/
private def corpusRecords (dir : System.FilePath) : IO (List (String × Kind × Value)) := do
  let mut out : Array (String × Kind × Value) := #[]
  for path in (← dir.walkDir).qsort (fun a b => a.toString < b.toString) do
    if ← path.isDir then continue
    unless (path.toString.splitOn "/").contains "records" do continue
    let name := ((path.parent.bind (·.fileName)).getD "") ++ path.fileName.getD "?"
    let .ok v := Fvapi.Json.decode (← IO.FS.readBinFile path) | continue
    let some kind := kindOfName (textAt v "kind") | continue
    out := out.push (name, kind, field v "payload")
  return out.toList

/-- `v` with member `k` set to `x` (added when absent), members re-sorted. -/
private def withMember (v : Value) (k : String) (x : Value) : Value :=
  match v with
  | .obj ms => Value.object ((k, x) :: ms.filter (·.1 != k))
  | _ => v

private def putResult : Except ReadError (CandidateData × AnyRecordRef) → Nat
  | .ok (data, r) => data.objectCount + r.bytes
  | .error _ => 0

/-- Record insert (`CandidateData.putRecord`, payload re-encoded). -/
private def putWindow (data : CandidateData) (kind : Kind) (payload : Value) : IO Nat :=
  window (data, kind, payload) (fun (d, k, p) => d.putRecord sha256 k p) putResult

/-- `objectCompare` (Candidates.lean, private) on the mirror's (record?, hex) keys. -/
private def addressCompare (a b : Bool × String) : Ordering :=
  if a.1 = b.1 then compare a.2 b.2 else if a.1 then .gt else .lt

private structure PutTally where
  rows : Nat := 0
  exact : Nat := 0
  unsound : Nat := 0
  uncovered : Nat := 0
  plantList : Nat := 0
  plantDecode : Nat := 0
  decodeVacuous : Nat := 0
  vacuousOutside : Nat := 0
  plantPath : Nat := 0
  modelExact : Nat := 0
  inserted : Nat := 0
  plantPathExact : Nat := 0
  heldOut : Nat := 0
  heldOutUnsound : Nat := 0
  slack : Nat := 0
  worst : Nat := 0
  worstLabel : String := ""

/-- Mode `put [DIR[,DIR…] [n…]]`: putRecord on every corpus record (records of the later images =
held-out rows, minus addresses the first image holds) + a request-origin statement ladder
(64 B…64 KiB) + the size-only adversary on every kind, each on a shared map of n staged blobs, vs
`putRecordCharge` (insert path from a mirror tree: `insertTwin` = the charge, the probe's
`exactNodes` = the exact count) and `putRecordBound`. Objects graded here (heartbeats); others +
bytes by `alloc-pair.py`. Plants (objects): the encoded list's cells fire on every row; the decode
re-read on every row whose decode allocates small objects (a payload deeper than `maxDepth` fails
the byte scan before any parse: its re-read = the byte-array copy alone, so only adversary rows
may lack it); the insert path on every row whose model is exact (elsewhere 2a's sound-not-exact
decode charges mask it). -/
private def putMode (dirs : List System.FilePath) (sizes : List Nat) : IO UInt32 := do
  let corpus ← corpusRecords (dirs.headD ".lake/cost-corpus")
  let mut heldOut : Array (String × Kind × Value) := #[]
  for dir in dirs.drop 1 do
    for (name, kind, payload) in ← corpusRecords dir do
      let label := s!"held.{name}"
      unless corpus.any (·.1 == name) || heldOut.any (·.1 == label) do
        heldOut := heldOut.push (label, kind, payload)
  IO.println s!"cost-probe-graph: put.corpus records={corpus.length} heldOut={heldOut.size}"
  let some (_, _, origin) := corpus.find?
      (fun (_, k, p) => k == .rowOrigin && textAt p "origin" == "request")
    | throw (IO.userError "cost-probe-graph: no request row origin")
  let ladder := [64, 1024, 16384, 65536].map fun m =>
    (s!"ladder{m}", Kind.rowOrigin, withMember origin "statement" (.str ("".pushn 'a' m)))
  -- Size-only adversary on every kind: printer escapes + multi-byte scalars in a `statement`
  -- member (the accepted path on a request origin; elsewhere decoded up to the kind's rejection),
  -- then generic shapes a payload decode rejects (encode + digest + decode up to the failure).
  let base (k : Kind) : Value := if k == .rowOrigin then origin else
    ((corpus.find? (·.2.1 == k)).map (·.2.2)).getD (Value.object [])
  let nest (d : Nat) : Value := (List.range d).foldl (fun v _ => .arr [v]) (.int 0)
  let many (k : Nat) (v : Value) : Value := .arr (List.replicate k v)
  let escapes := [("del", '\x7f', 16384), ("quote", '"', 16384), ("newline", '\n', 16384),
    ("e-acute", 'é', 8192), ("euro", '€', 8192), ("emoji", '😀', 4096)]
  -- 2a's 12 decode shapes (`CostAdversary.lean`) at 4–20 KiB + 13-digit ints + the deepest
  -- nesting the byte scan accepts (the envelope object adds one level; `maxDepth` 32).
  let generic : List (String × Value) :=
    [("ones", many 4096 (.int 1)), ("zeros", many 4096 (.int 0)),
     ("empties", many 4096 (.arr [])), ("objects", many 4096 (.obj [])),
     ("nulls", many 4096 .null), ("trues", many 4096 (.bool true)),
     ("strings", many 4096 (.str "")),
     ("members", Value.object ((List.range 1024).map fun i => (toString (10000 + i), .int 0))),
     ("dupMembers", .obj (List.replicate 2048 ("", .int 0))),
     ("nested", nest 200), ("nested31", nest 31),
     ("ints", many 2048 (.int 123456789)), ("negs", many 1024 (.int (-2147483648))),
     ("bigints", .arr ((List.range 1024).map fun i => .int (Int.ofNat (2 ^ 40 + i))))]
  let adversary := kinds.flatMap fun k =>
    escapes.map (fun (label, c, m) =>
      (s!"adv.{label}", k, withMember (base k) "statement" (.str ("".pushn c m)))) ++
    generic.map (fun (label, v) => (s!"adv.{label}", k, v))
  let rows := corpus ++ heldOut.toList ++ ladder ++ adversary
  -- First use initializes closed terms behind `lean_obj_once` once: warm up outside any window.
  for (_, kind, payload) in rows do
    if putResult (({} : CandidateData).putRecord sha256 kind payload) == 7777777 then
      IO.println "cost-probe-graph: unreachable"
  let mut t : PutTally := {}
  for n in sizes do
    let data ← staged n
    let mirror := @mirrorTree (Bool × String) ⟨addressCompare⟩
      ((List.range n).map fun i => (false, (sha256 (blob i)).hex))
    for (name, kind, payload) in rows do
      let observed ← putWindow data kind payload
      let bytes := encodeRecord kind payload
      let key : Bool × String := (true, (sha256 bytes).hex)
      let twinNodes := (@insertTwin (Bool × String) (fun _ => Unit) ⟨addressCompare⟩ key ()
        mirror).2
      let exactCount := (@exactNodes (Bool × String) ⟨addressCompare⟩ key mirror).2.1
      let model := putRecordCharge twinNodes data kind payload
      let exactObjects := (putRecordCharge exactCount data kind payload).objects
      let bound := putRecordBound kind bytes.length data.objectCount
      let decodeObjects := (decodeRecordCharge payloadAdmissibleCharge kind bytes).objects
      let fires (planted : Nat) : Nat := if observed > planted then 1 else 0
      -- The insert path exists on the accepted path alone (a rejected payload never inserts).
      let inserted := match data.putRecord sha256 kind payload with
        | .ok _ => true
        | .error _ => false
      let label := s!"put.{kindName kind}.{name}.n{n} encoded={bytes.length} " ++
        s!"bound={bound.objects}/{bound.others}/{bound.bytes} exactObjects={exactObjects} " ++
        s!"nodes={twinNodes}/{exactCount} decode={decodeObjects}"
      row label observed (some model)
      let ratio := bound.objects * 100 / max observed 1
      let held := name.startsWith "held."
      t := { t with
        rows := t.rows + 1
        exact := t.exact + (if observed == exactObjects then 1 else 0)
        unsound := t.unsound + (if observed > model.objects then 1 else 0)
        uncovered := t.uncovered + (if model.objects > bound.objects then 1 else 0)
        plantList := t.plantList + fires (model.objects - bytes.length)
        plantDecode := t.plantDecode + fires (model.objects - decodeObjects)
        decodeVacuous := t.decodeVacuous + (if decodeObjects == 0 then 1 else 0)
        vacuousOutside := t.vacuousOutside +
          (if decodeObjects == 0 && !name.startsWith "adv." then 1 else 0)
        plantPath := t.plantPath + fires (model.objects - twinNodes)
        modelExact := t.modelExact + (if observed == model.objects then 1 else 0)
        inserted := t.inserted + (if inserted && observed == model.objects then 1 else 0)
        plantPathExact := t.plantPathExact +
          (if inserted && observed == model.objects then fires (model.objects - twinNodes) else 0)
        slack := max t.slack (model.objects - observed)
        worst := max t.worst ratio
        worstLabel := if ratio > t.worst then label else t.worstLabel
        heldOut := t.heldOut + (if held then 1 else 0)
        heldOutUnsound := t.heldOutUnsound + (if held && observed > model.objects then 1 else 0) }
    -- Keeps `data` shared through every window above (the window's ref dies after its read).
    IO.println s!"cost-probe-graph: n={n} kept={data.objectCount}"
  IO.println (s!"cost-probe-graph: put.summary rows={t.rows} exactObjects={t.exact} " ++
    s!"unsound={t.unsound} boundBelowModel={t.uncovered} plantList={t.plantList} " ++
    s!"plantDecode={t.plantDecode} decodeVacuous={t.decodeVacuous} " ++
    s!"vacuousOutsideAdversary={t.vacuousOutside} " ++
    s!"plantPath={t.plantPath} modelExact={t.modelExact} " ++
    s!"insertedExact={t.inserted} plantPathOnInsertedExact={t.plantPathExact} " ++
    s!"maxSlack={t.slack} heldOut={t.heldOut} heldOutUnsound={t.heldOutUnsound} " ++
    s!"worstBoundObjectsPct={t.worst} worst={t.worstLabel}")
  return if t.unsound == 0 && t.uncovered == 0 && t.plantList == t.rows &&
    t.plantDecode + t.decodeVacuous == t.rows && t.vacuousOutside == 0 &&
    t.plantPathExact == t.inserted && 0 < t.inserted && (dirs.length ≤ 1 || 0 < t.heldOut)
    then 0 else 1

def main (args : List String) : IO UInt32 := do
  if args.head? == some "put" then
    let sizes := (args.drop 2).filterMap String.toNat?
    let dirs := ((args.drop 1).headD ".lake/cost-corpus").splitOn ","
    return ← putMode (dirs.map System.FilePath.mk)
      (if sizes.isEmpty then [0, 1024, 65536] else sizes)
  if args.head? == some "tree" then
    let nums := (args.drop 1).filterMap String.toNat?
    let sizes := nums.drop 1
    return ← treeMode (nums.head?.getD 200) (if sizes.isEmpty then [1024, 8192, 65536] else sizes)
  let sizes := if args.isEmpty then [1024, 8192, 65536] else args.filterMap String.toNat?
  for n in sizes do
    let data ← staged n
    IO.println s!"cost-probe-graph: n={n} objects={data.objectCount}"
    row s!"sha256.n{n}" (← window (blob n) sha256 (fun digest => digest.hex.length))
    row s!"putBlob.n{n}" (← window data (fun d => d.putBlob sha256 (blob (n + 1))) objects)
    row s!"putBlob.again.n{n}" (← window data (fun d => d.putBlob sha256 (blob (n + 2))) objects)
    -- Keeps `data` shared through every window above (the window's ref dies after its read).
    IO.println s!"cost-probe-graph: n={n} kept={data.objectCount}"
  let decodeRow (label : String) (bytes : ByteArray) : IO Unit := do
    row s!"decode.{label} bytes={bytes.size}" (← window bytes decode decoded) (decodeCharge bytes)
  for (label, value) in shapes do
    decodeRow label (print value)
  for (label, text) in texts do
    decodeRow label text.toUTF8
  return 0
