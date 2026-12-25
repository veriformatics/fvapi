import Fvapi.Store.CostRecord

/-! E-A40 slice 2a probe (record seam): compiled allocation of the record read path, layer by
layer: scalar checks (`scalarDecidable`), library controls, then every record of a store image
(`cost-corpus.py` → DIR, default `.lake/cost-corpus`): the whole `decodeRecord` and each layer
(print, `GenericValue`, `decodePayload`, payload schema, local rule). Heartbeats here;
`alloc-observe.sh` sees every window in order and `alloc-pair.py` grades each row's model. -/

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost

/-- Heartbeats spent by `f x`; `x` comes from a ref read after the first counter read. -/
private def window {α β : Type} (x : α) (f : α → β) (consume : β → Nat) : IO Nat := do
  let cell ← IO.mkRef x
  let before ← IO.getNumHeartbeats
  let input ← cell.get
  if consume (f input) == 7777777 then IO.println "cost-probe-record: unreachable"
  let after ← IO.getNumHeartbeats
  return after - before

/-- One flushed write per row: bpftrace shares the pipe, so a row split across buffer flushes
interleaves with its window lines. -/
private def row (label : String) (observed : Nat) (model : Charge) : IO Unit := do
  let charge := s!"{model.objects}/{model.others}/{model.bytes}"
  let out ← IO.getStdout
  out.putStr s!"cost-probe-record: {label} heartbeats={observed} model={charge}\n"
  out.flush

private def hexOf (n : Nat) (c : Char := 'a') : String := "".pushn c n

private def scalarCases : List (String × Scalar × Value) :=
  let h64 := hexOf 32 'a' ++ hexOf 32 '7'
  [("number.5", .number, .int 5), ("number.neg", .number, .int (-1)),
   ("number.max", .number, .int 9007199254740991), ("number.over", .number, .int 9007199254740992),
   ("number.str", .number, .str "x"), ("positive.0", .positive, .int 0),
   ("positive.1", .positive, .int 1), ("boolean.t", .boolean, .bool true),
   ("boolean.int", .boolean, .int 1),
   ("ident.abc", .ident, .str "abc"), ("ident.mixed", .ident, .str "a.b-c_d"),
   ("ident.empty", .ident, .str ""), ("ident.upper", .ident, .str "Abc"),
   ("ident.128", .ident, .str (hexOf 128)), ("ident.129", .ident, .str (hexOf 129)),
   ("ident.lastDash", .ident, .str "abc-"), ("ident.headDash", .ident, .str "-abc"),
   ("token.ok", .token, .str "AZaz09._~-"), ("token.space", .token, .str "a b"),
   ("token.empty", .token, .str ""), ("token.24", .token, .str (hexOf 24 'Q')),
   ("id128.ok", .id128, .str (hexOf 32)), ("id128.31", .id128, .str (hexOf 31)),
   ("id128.upper", .id128, .str (hexOf 32 'A')),
   ("sha256.ok", .sha256, .str h64), ("sha256.63", .sha256, .str (hexOf 63)),
   ("sha256.g", .sha256, .str (hexOf 63 ++ "g")),
   ("profileId.ok", .profileId, .str ("sha256:" ++ h64)),
   ("profileId.tag", .profileId, .str ("sha257:" ++ h64)),
   ("profileId.nocolon", .profileId, .str "sha256"),
   ("profileId.three", .profileId, .str "sha256:x:y"),
   ("digest.ok", .digest, .str ("sd1:" ++ h64)), ("digest.upper", .digest, .str ("SD1:" ++ h64)),
   ("digest.emptyTag", .digest, .str (":" ++ h64)),
   ("digest.longTag", .digest, .str (hexOf 17 ++ ":" ++ h64)),
   ("label.ok", .label, .str "fvapi.store.v1"), ("label.space", .label, .str "a b"),
   ("label.256", .label, .str (hexOf 256)), ("label.257", .label, .str (hexOf 257)),
   ("spdx.ok", .spdx, .str "Apache-2.0"), ("spdx.lead", .spdx, .str " x"),
   ("spdx.trail", .spdx, .str "x "), ("spdx.ctrl", .spdx, .str "\x01"),
   ("source.ok", .source, .str "theorem t : True := trivial"),
   ("source.nul", .source, .str "a\x00b"), ("source.blank", .source, .str "   "),
   ("source.64k", .source, .str (hexOf 65536)), ("source.over", .source, .str (hexOf 65537)),
   ("leanName.ok", .leanName, .str "Foo.bar"), ("leanName.del", .leanName, .str "a\x7f"),
   ("leanName.1024", .leanName, .str (hexOf 1024)),
   ("text.ok", .text 1 256, .str "x"), ("text.empty", .text 1 256, .str ""),
   ("integer.in", .integer (-5) 5, .int 3), ("integer.out", .integer (-5) 5, .int 6),
   ("literal.eq", .literal "x", .str "x"), ("literal.ne", .literal "x", .str "y")]

private def bit (b : Bool) : Nat := if b then 1 else 0

private def decoded : Except ReadError Value → Nat
  | .ok _ => 1
  | .error _ => 2

/-- A store envelope's kind, when `bytes` decode to one. -/
private def recordKind (bytes : ByteArray) : Option (Kind × Value) :=
  match Fvapi.Json.decode bytes with
  | .ok v => if textAt v "format" = "fvapi.store.v1" then (kindOfName (textAt v "kind")).map
      (fun k => (k, v)) else none
  | .error _ => none

private def records (dir : System.FilePath) : IO (List (String × Kind × Bytes × Value)) := do
  let files ← dir.walkDir
  let mut out := []
  for path in files.qsort (fun a b => a.toString < b.toString) do
    if ← path.isDir then continue
    let raw ← IO.FS.readBinFile path
    if let some (kind, v) := recordKind raw then
      out := out ++ [(path.fileName.getD "?", kind, raw.toList, v)]
  return out

def main (args : List String) : IO UInt32 := do
  -- Lazy closed terms (`maxNumber` as `Int`, `some ' '`, schema constants): one warm-up pass.
  let warm := scalarCases.foldl (fun n (_, k, v) => n + bit (decide (ScalarDenotes k v))) 0
  IO.println s!"cost-probe-record: warm={warm + (refSchema .answer |> fun _ => 1)}"
  for (label, kind, value) in scalarCases do
    row s!"scalar.{label}" (← window (kind, value)
      (fun (k, v) => if ScalarDenotes k v then 1 else 0) id) (scalarCharge kind value)
  for e in [1, 2, 3, 4, 5, 6] do
    row s!"control.pow.1024^{e}" (← window e (fun e => 1024 ^ e) (fun n => n % 7)) powCharge
  for n in [0, 1, 5, 64] do
    let xs := List.replicate n (Value.int 1)
    row s!"control.zipIdx.{n}" (← window xs (fun xs => xs.zipIdx) List.length) (zipIdxCharge n)
  row "control.refSchema" (← window Kind.answer refSchema (fun s => match s with
    | .record fs => fs.length | _ => 0)) refSchemaCharge
  for n in [0, 1, 4] do
    let names := (List.range n).map toString
    row s!"control.nodup.{n}" (← window names (fun xs => bit (decide xs.Nodup)) id)
      (closure 0 + nodupCharge n)
  for n in [0, 1, 64] do
    let bytes := List.replicate n (7 : UInt8)
    row s!"control.listEq.{n}" (← window (bytes, bytes.map id)
      (fun (a, b) => bit (decide (a = b))) id) (closure 0 + if n = 0 then {} else closure 1)
  -- `printIntCharge`: Nat.toDigits cells, + `natAbs`' GMP temporary past [-2^31, 2^31 - 1].
  for n in ([0, 2147483647, 2147483648, -2147483648, 9007199254740991, -9007199254740991] :
      List Int) do
    let v := Value.int n
    row s!"control.printInt.{n}" (← window v print ByteArray.size) (printCharge v)
  let dir := args.headD ".lake/cost-corpus"
  let corpus ← records dir
  IO.println s!"cost-probe-record: corpus={corpus.length} dir={dir}"
  -- Lazy closed terms on the record path (envelope + payload schemas, `AuditAllowed`'s name
  -- lists): one unmeasured decode of every record first.
  let warmed := corpus.foldl (fun n (_, kind, bytes, _) => n + decoded (decodeRecord kind bytes)) 0
  IO.println s!"cost-probe-record: warmRecords={warmed}"
  for (name, kind, bytes, v) in corpus do
    let label := s!"{kindName kind}.{name.take 12}"
    let p := field v "payload"
    row s!"decodeRecord.{label}" (← window bytes (decodeRecord kind) decoded)
      (decodeRecordCharge payloadAdmissibleCharge kind bytes)
    let raw := bytes.toByteArray
    row s!"decode.{label}" (← window raw Fvapi.Json.decode (fun r => match r with
      | .ok _ => 1 | .error _ => 2)) (decodeCharge raw)
    row s!"print.{label}" (← window v print ByteArray.size) (printCharge v)
    row s!"generic.{label}" (← window (bytes, v) (fun (b, v) => bit (decide (GenericValue b v))) id)
      (genericValueCharge bytes v)
    row s!"decodePayload.{label}" (← window v (decodePayload kind) decoded)
      (decodePayloadCharge payloadAdmissibleCharge kind v)
    row s!"schema.{label}" (← window p (fun p => bit (decide (Denotes (payloadSchema kind) p))) id)
      (denotesCharge (payloadSchema kind) p)
    row s!"local.{label}" (← window p (fun p => bit (decide (PayloadLocal kind p))) id)
      (payloadLocalCharge kind p)
  IO.println s!"cost-probe-record: kept={scalarCases.length + corpus.length}"
  return 0
