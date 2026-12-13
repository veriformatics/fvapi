import FvaRecheck.Outcome
import FvaRecheck.Cache

/-! The failure bundle (contract C10 + v2.1): written when the caller asks and its verdict is not
a PASS, or on infrastructure. fva's manifest columns first (`kernel config limit_s status ms
first_named`: `config` = the identity), then `end total complete mode`; the kept output per proof
attempt; `canaries.tsv`; `infra.txt`; `context.tsv` per launched attempt (pins, limits, env,
symbolic argv, tools, the raw records, per-stream counts, provenance); the caller's files. Every
text is scrubbed (each root → its name, longest first); TSV fields escape control characters. -/

namespace FvaRecheck.Bundle

/-- Write a bundle: the caller asked, and its verdict is not a PASS or the re-check failed. -/
def wanted (requested pass infra : Bool) : Bool := requested && (!pass || infra)

/-- Every occurrence of `pat` in `b` replaced by `rep`, left to right. -/
def replaceAll (b pat rep : ByteArray) : ByteArray := Id.run do
  if pat.isEmpty then return b
  let mut out := ByteArray.empty
  let mut i := 0
  while i < b.size do
    let mut hit := decide (i + pat.size ≤ b.size)
    let mut j := 0
    while hit && j < pat.size do
      if b[i + j]! != pat[j]! then hit := false
      j := j + 1
    if hit then
      out := out ++ rep
      i := i + pat.size
    else
      out := out.push b[i]!
      i := i + 1
  return out

/-- `b` with each root (path, name) replaced by its name, the longest paths first. -/
def scrub (roots : List (String × String)) (b : ByteArray) : ByteArray :=
  let rs := (roots.filter (!·.1.isEmpty)).toArray.qsort (fun x y => y.1.length < x.1.length)
  rs.foldl (fun acc (p, n) => replaceAll acc p.toUTF8 n.toUTF8) b

private def hex2 (n : Nat) : String :=
  let d := "0123456789abcdef".toList.toArray
  String.ofList [d[n / 16 % 16]!, d[n % 16]!]

/-- A TSV field: backslash, tab, line feed, carriage return + other control characters escaped,
so a field never spans rows or columns. -/
def esc (s : String) : String := String.join <| s.toList.map fun c =>
  if c == '\\' then "\\\\" else if c == '\t' then "\\t" else if c == '\n' then "\\n"
  else if c == '\r' then "\\r" else if c.toNat < 32 || c.toNat == 127 then "\\x" ++ hex2 c.toNat
  else c.toString

/-- What a bundle holds. -/
structure Input where
  attempts : List Attempt
  causes : List Cause
  /-- Canary pairs (kernel, canary) without an attempt. -/
  missing : List (String × String)
  /-- The caller's own files (name, bytes). -/
  callerFiles : List (String × ByteArray)
  /-- Paths to scrub (path, name). -/
  roots : List (String × String)
  /-- fva's `first_named` column: the declaration a proof attempt's output names (`-`: none). -/
  firstNamed : Attempt → String := fun _ => "-"

/-- A stack limit's name. -/
def stackName : Stack → String
  | .default => "default"
  | .unlimited => "unlimited"

/-- A phase's name. -/
def phaseName : Phase → String
  | .proof => "proof"
  | .canary n => s!"canary:{n}"

/-- A status as fva's words name it (`-`: none). -/
def statusWord : Option Status → String
  | some s => Cache.word s
  | none => "-"

/-- Bytes as text (UTF-8, else each byte as its code point). -/
def bytesText (b : ByteArray) : String := FvaRecheck.text b.toList

/-- Write the bundle into `dir` (created; files replaced). -/
def write (dir : System.FilePath) (i : Input) : IO Unit := do
  let sc (s : String) : String := bytesText (scrub i.roots s.toUTF8)
  let field (s : String) : String := esc (sc s)
  let row (fs : List String) : String := "\t".intercalate (fs.map field) ++ "\n"
  let put (name : String) (b : ByteArray) : IO Unit := do
    let p := dir / name
    if let some d := p.parent then IO.FS.createDirAll d
    IO.FS.writeBinFile p (scrub i.roots b)
  IO.FS.createDirAll dir
  let proof := i.attempts.filter (·.phase == .proof)
  let mut manifest := row ["kernel", "config", "limit_s", "status", "ms", "first_named", "end",
    "total", "complete", "mode"]
  for a in proof do
    let (ms, total, complete) := match a.origin with
      | .run o => (toString o.wallMs, toString (o.out.total + o.err.total),
          toString (o.out.complete && o.err.complete))
      | _ => ("-", "-", "-")
    let limit := toString (a.prepared.limits.deadlineMs / 1000)
    manifest := manifest ++ row [a.kernel, a.identity, limit,
      statusWord a.status, ms, i.firstNamed a, (a.endWord).getD "-", total, complete,
      a.prepared.mode.name]
    if let .run o := a.origin then
      match a.prepared.capture with
      | .merged => put s!"kernels/{a.kernel}.out" o.out.bytes
      | .split =>
        put s!"kernels/{a.kernel}.stdout" o.out.bytes
        put s!"kernels/{a.kernel}.stderr" o.err.bytes
  put "manifest.tsv" manifest.toUTF8
  let mut canaries := row ["kernel", "canary", "source", "status", "end"]
  for a in i.attempts do
    if let .canary n := a.phase then
      let source := match a.origin with
        | .cached => "cached"
        | _ => "run"
      canaries := canaries ++ row [a.kernel, n, source, statusWord a.status, a.endWord.getD "-"]
  for (k, n) in i.missing do
    canaries := canaries ++ row [k, n, "missing", "-", "-"]
  put "canaries.tsv" canaries.toUTF8
  unless i.causes.isEmpty do
    let line (c : Cause) : String :=
      row [c.kind.name, c.kernel.getD "-", (c.phase.map phaseName).getD "-", c.path.getD "-", c.msg]
    put "infra.txt" (String.join (i.causes.map line)).toUTF8
  let mut ctx := row ["attempt", "key", "value"]
  for (a, n) in i.attempts.zipIdx do
    let .run o := a.origin | continue
    let p := a.prepared
    let l := p.limits
    let kv (key value : String) := row [toString n, key, value]
    ctx := ctx ++ kv "phase" (phaseName a.phase) ++ kv "kernel" a.kernel ++
      kv "lineage" a.lineage ++
      kv "identity" a.identity ++ kv "input.sha256" a.inputSha ++ kv "mode" p.mode.name ++
      kv "capture" p.capture.name ++ kv "end" (a.endWord.getD "-") ++
      kv "provenance" (match a.provenance with
        | some (.rule k) => s!"rule {k}"
        | some .noRule => "no rule"
        | some .above128 => "above 128"
        | some (.ended e) => s!"end {e}"
        | none => "-") ++
      kv "limits" (s!"deadlineMs={l.deadlineMs} graceMs={(l.graceMs.map toString).getD "-"} " ++
        s!"asBytes={l.asBytes} stack={stackName l.stack} outputBytes={l.outputBytes} " ++
        s!"keepBytes={l.keepBytes} tmpBytes={l.tmpBytes}") ++
      kv "configSha256" (a.configSha.getD "-") ++
      String.join (a.pins.map fun (path, e, ob) =>
        kv "pins.path" path ++ kv "pins.expected" e ++ kv "pins.observed" ob) ++
      (if p.env.isEmpty then kv "env" "" else
        String.join (p.env.map fun (key, v) => kv "env" s!"{key}={v}")) ++
      String.join (p.argv.map (kv "symbolicArgv" ·)) ++
      String.join (p.launcher.map fun t =>
        kv "tools.path" s!"{t.name} {t.path}" ++ kv "tools.version" s!"{t.name} {t.version}" ++
          kv "tools.sha256" s!"{t.name} {t.sha256}") ++
      kv "STATUS" (bytesText o.statusRecords) ++ kv "SUP" (bytesText o.supRecords) ++
      kv "out.kept" (toString o.out.bytes.size) ++ kv "out.total" (toString o.out.total) ++
      kv "out.complete" (toString o.out.complete) ++ kv "err.kept" (toString o.err.bytes.size) ++
      kv "err.total" (toString o.err.total) ++ kv "err.complete" (toString o.err.complete)
  put "context.tsv" ctx.toUTF8
  for (name, b) in i.callerFiles do
    put name b

end FvaRecheck.Bundle
