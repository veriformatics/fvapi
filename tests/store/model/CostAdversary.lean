import Fvapi.Store.CostBound

/-! E-A40 slice 2a, model-only: the record read charge (`readObjectCharge`) on adversarial
record bytes of ≈ 64 KiB, per stored byte — the floor any bound that sees only an object's declared
size + kind must clear. Shapes: raw DEL in a string (canonical print 6×), `[1,1,…]`, `[[],[],…]`,
many members, colon runs in a digest scalar, a 1,024-item segment whose items take the last union
branch. Prints `label n model=O/X/B per-byte=…`; no observer (the model is graded elsewhere). -/

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost

private def envelope (kind : Kind) (payload : Value) : Value :=
  Value.object [("format", .str "fvapi.store.v1"), ("kind", .str (kindName kind)),
    ("payload", payload), ("requires", .arr []), ("version", .int 1)]

private def report (label : String) (kind : Kind) (bytes : Bytes) : IO Unit := do
  let ref : ObjectRef := .record ⟨kind, sha256 bytes, bytes.length⟩
  let c := readObjectCharge payloadAdmissibleCharge ref (.bytes bytes) false
  let n := bytes.length
  let per (x : Nat) : String := toString (x * 100 / n)
  let decoded := match decodeRecord kind bytes with
    | .ok _ => "ok"
    | .error _ => "error"
  let b := readBound ref
  let covers := c.objects ≤ b.objects && c.others ≤ b.others && c.bytes ≤ b.bytes
  IO.println (s!"cost-adversary: {label} n={n} model={c.objects}/{c.others}/{c.bytes} " ++
    s!"per-byte×100={per c.objects}/{per c.others}/{per c.bytes} decoded={decoded} " ++
    s!"bound={b.objects}/{b.others}/{b.bytes} {if covers then "covers" else "BOUND<MODEL"}")

private def canonical (kind : Kind) (payload : Value) : Bytes :=
  (print (envelope kind payload)).data.toList

private def cols (b m : Charge) : String := s!"{b.objects}:{m.objects}:{b.bytes}:{m.bytes}"

/-- Each bound term of a record read against the model term it covers (`bound:model` objects,
then bytes), to locate the bound's slack. -/
private def breakdownLine (label : String) (raw : ByteArray) : IO Unit := do
  let .ok v := Fvapi.Json.decode raw | return
  let some kind := kindOfName (textAt v "kind") | return
  let bytes := raw.toList
  let n := bytes.length
  let p := field v "payload"
  let ref : ObjectRef := .record ⟨kind, sha256 bytes, n⟩
  let total := readObjectCharge payloadAdmissibleCharge ref (.bytes bytes) false +
    valueEdgesCharge (.record kind p)
  let schema := denotesCharge (envelopeSchema .object) v + denotesCharge (payloadSchema kind) p
  let admissible := Decidable.decide (PayloadAdmissible kind p)
  IO.println (s!"cost-adversary: {label} n={n} admissible={admissible} " ++
      s!"decode={cols (decodeRate.at n) (decodeCharge raw)} " ++
      s!"print={cols (printBound n) (printCharge v)} " ++
      s!"schema={cols ((schemaRate (envelopeSchema (payloadSchema kind))).at n) schema} " ++
      s!"local={cols (localBound kind n) (payloadLocalCharge kind p)} " ++
      s!"edges={cols (edgesBound ref) (valueEdgesCharge (.record kind p))} " ++
      s!"total={cols (readBound ref + edgesBound ref) total}")

/-- `corpus DIR`: `breakdownLine` per stored record. -/
private def breakdown (dir : System.FilePath) : IO Unit := do
  for path in (← dir.walkDir).qsort (fun a b => a.toString < b.toString) do
    if ← path.isDir then continue
    let raw ← IO.FS.readBinFile path
    let .ok v := Fvapi.Json.decode raw | continue
    let some kind := kindOfName (textAt v "kind") | continue
    let name := (path.parent.bind (·.fileName)).getD "" ++ (path.fileName.getD "?")
    breakdownLine s!"corpus.{kindName kind}.{name.take 12}" raw

/-- `valueEdgesCharge` of a payload of dense reference-shaped objects against `edgesBound` of its
record (the edge rate's adversary: the corpus sits ≥ 6× below it). -/
private def edgesReport (label : String) (kind : Kind) (p : Value) : IO Unit := do
  let bytes := canonical kind p
  let ref : ObjectRef := .record ⟨kind, sha256 bytes, bytes.length⟩
  let c := valueEdgesCharge (.record kind p)
  let b := edgesBound ref
  let covers := c.objects ≤ b.objects && c.others ≤ b.others && c.bytes ≤ b.bytes
  IO.println (s!"cost-adversary: edges.{label} n={bytes.length} payload={(print p).size} " ++
    s!"model={c.objects}/{c.others}/{c.bytes} bound={b.objects}/{b.others}/{b.bytes} " ++
    s!"{if covers then "covers" else "BOUND<MODEL"}")

def main (args : List String) : IO UInt32 := do
  if let ["corpus", dir] := args then
    breakdown dir
    return 0
  let n := (args.head? >>= String.toNat?).getD 65536
  -- Raw DEL bytes in a string: decodes, prints as `\u007f` (6×), fails `bytes = print`.
  let del := "{\"format\":\"" ++ "".pushn '\x7f' n ++ "\"}"
  report "del" .rowOrigin del.toUTF8.data.toList
  let ones := Value.arr (List.replicate (n / 2) (.int 1))
  report "ones" .rowOrigin (canonical .rowOrigin (Value.object [("x", ones)]))
  let empties := Value.arr (List.replicate (n / 3) (.arr []))
  report "empties" .rowOrigin (canonical .rowOrigin (Value.object [("x", empties)]))
  let objs := Value.arr (List.replicate (n / 3) (.obj []))
  report "emptyObjects" .rowOrigin (canonical .rowOrigin (Value.object [("x", objs)]))
  let members := Value.object ((List.range (n / 9)).map fun i => (toString (100000 + i), .int 0))
  report "members" .rowOrigin (canonical .rowOrigin members)
  let ints := Value.arr (List.replicate (n / 17) (.int 9007199254740991))
  report "maxInts" .rowOrigin (canonical .rowOrigin (Value.object [("x", ints)]))
  let escapes := "{\"format\":\"" ++ String.join (List.replicate (n / 6) "\\u0041") ++ "\"}"
  report "escapes" .rowOrigin escapes.toUTF8.data.toList
  -- A corpus-free row origin reaching its `statement_digest` with a colon run (splitOn parts).
  let keys := Value.object [("statement_digest", .str ("".pushn ':' n))]
  let origin := Value.object [("caller_id", .str "founder"),
    ("id", .str "0123456789abcdef0123456789abcdef"), ("origin", .str "miss"), ("keys", keys)]
  report "digestColons" .rowOrigin (canonical .rowOrigin origin)
  -- A segment whose 1,024 items all take the last union branch (evidence refs).
  let h64 := "".pushn 'a' 64
  let item := Value.object [("bytes", .int 7), ("kind", .str "evidence"), ("sha256", .str h64)]
  let stream := Value.object [("name", .str "requests")]
  let segment := Value.object [("caller_id", .str "founder"), ("stream", stream),
    ("generation", .int 1), ("first", .int 1), ("last", .int 1024), ("count", .int 1024),
    ("items", .arr (List.replicate 1024 item))]
  report "segmentUnion" .segment (canonical .segment segment)
  -- Reference-shaped objects at the edge rate's floor: blob refs (23 B), record refs (39 B),
  -- near misses, and a generation's filtered members.
  let h0 : Value := .str ""
  let blobRef := Value.object [("bytes", .int 0), ("sha256", h0)]
  let recRef := Value.object [("bytes", .int 0), ("kind", .str "answer"), ("sha256", h0)]
  let miss := Value.object [("bytes", .str ""), ("sha256", h0)]
  edgesReport "blobRefs" .rowOrigin (Value.object [("x", .arr (List.replicate (n / 24) blobRef))])
  edgesReport "recordRefs" .rowOrigin
    (Value.object [("x", .arr (List.replicate (n / 40) recRef))])
  edgesReport "misses" .rowOrigin (Value.object [("x", .arr (List.replicate (n / 25) miss))])
  edgesReport "generationMembers" .generation
    (Value.object ((List.range (n / 32)).map fun i => (toString (100000 + i), blobRef)))
  edgesReport "generationScalars" .generation
    (Value.object ((List.range (n / 10)).map fun i => (toString (100000 + i), .int 0)))
  -- `idempotency` index chunks (last of 8 tagged branches; discriminator after `caller_id`): the
  -- union cost the corpus lacks. `v1-historical` = the pre-E-A56 layout sample, kept as recorded
  -- evidence: invalid (P21 v2 extra members; its v1 source head + operation already failed the v1
  -- local rule). `v2` = admissible; `v2-order-late` = the same items with the last two keys
  -- swapped, so the order rule fails at the final comparison.
  let hex (c : Char) (k : Nat) : Value := .str ("".pushn c k)
  let chunkItem (i : Nat) : Value := Value.object [("caller_id", .str "founder"),
    ("key", .str s!"key-{i}"), ("origin", Value.object [("bytes", .int 300),
      ("kind", .str "row-origin"), ("sha256", hex 'a' 64)]), ("row", hex 'b' 32)]
  let v1Chunk := Value.object [("caller_id", .str "founder"), ("first", .int 1),
    ("index", .str "idempotency"), ("items", .arr ((List.range 8).map chunkItem)),
    ("last", .int 8), ("source", Value.object [("authority",
      Value.object [("blocks", .int 1), ("count", .int 8)]), ("operation", .int 9)])]
  let v2Chunk (order : List Nat) := Value.object [("caller_id", .str "founder"),
    ("index", .str "idempotency"), ("items", .arr (order.map chunkItem))]
  for (label, chunk) in [("v1-historical", v1Chunk), ("v2", v2Chunk (List.range 8)),
      ("v2-order-late", v2Chunk ([0, 1, 2, 3, 4, 5, 7, 6]))] do
    let bytes := canonical .indexChunk chunk
    breakdownLine s!"synthetic.index-chunk.idempotency.{label}" bytes.toByteArray
    report s!"synthetic.index-chunk.idempotency.{label}" .indexChunk bytes
  -- Each kind's schema rate (envelope + payload) + local bound at 1 KiB: what dominates B.
  for kind in [Kind.entryRevision, .rowOrigin, .rowRevision, .rowAttempt, .requestContent,
      .requestRecord, .answer, .verificationProfile, .challenge, .evidence, .admissionReceipt,
      .deliveryReceipt, .segment, .historyNode, .indexChunk, .indexCheckpoint, .generation] do
    let r := schemaRate (envelopeSchema (payloadSchema kind))
    let l := localBound kind 1024
    let c (x : Nat) : String := toString (x * 100 / scale)
    IO.println (s!"cost-adversary: rate.{kindName kind} per×100={c r.per.objects}/" ++
      s!"{c r.per.others}/{c r.per.bytes} base={r.base.objects}/{r.base.others}/{r.base.bytes} " ++
      s!"local@1KiB={l.objects}/{l.others}/{l.bytes}")
  -- `decodeRate` against the decoder model over sizes 1…600 of dense shapes.
  let shapes : List (String × (Nat → String)) := [
    ("ones", fun k => "[" ++ ",".intercalate (List.replicate k "1") ++ "]"),
    ("zeros", fun k => "[" ++ ",".intercalate (List.replicate k "0") ++ "]"),
    ("empties", fun k => "[" ++ ",".intercalate (List.replicate k "[]") ++ "]"),
    ("objects", fun k => "[" ++ ",".intercalate (List.replicate k "{}") ++ "]"),
    ("nulls", fun k => "[" ++ ",".intercalate (List.replicate k "null") ++ "]"),
    ("trues", fun k => "[" ++ ",".intercalate (List.replicate k "true") ++ "]"),
    ("strings", fun k => "[" ++ ",".intercalate (List.replicate k "\"\"") ++ "]"),
    ("members", fun k => "{" ++ ",".intercalate ((List.range k).map
      fun i => "\"" ++ toString (10000 + i) ++ "\":0") ++ "}"),
    ("dupMembers", fun k => "{" ++ ",".intercalate (List.replicate k "\"\":0") ++ "}"),
    ("nested", fun k => "".pushn '[' (Nat.min k 60) ++ "".pushn ']' (Nat.min k 60)),
    ("ints", fun k => "[" ++ ",".intercalate (List.replicate k "123456789") ++ "]"),
    ("negs", fun k => "[" ++ ",".intercalate (List.replicate k "-2147483648") ++ "]")]
  for (name, make) in shapes do
    let mut worst := (0, 0, 0, 0)
    let mut over := 0
    for k in [1:601] do
      let raw := (make k).toUTF8
      let c := decodeCharge raw
      let r := decodeRate.at raw.size
      if !(c.objects ≤ r.objects && c.others ≤ r.others && c.bytes ≤ r.bytes) then over := over + 1
      let n := raw.size
      if c.bytes * 100 / n > worst.2.2.2 then
        worst := (k, c.objects * 100 / n, c.others * 100 / n, c.bytes * 100 / n)
    let (k, o, x, b) := worst
    IO.println s!"cost-adversary: decode.{name} worst k={k} per-byte×100={o}/{x}/{b} over={over}"
  return 0
