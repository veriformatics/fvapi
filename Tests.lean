import Fvapi
import Fvapi.Verify.Replay.Decision

open Fvapi.Cli
open Fvapi.Verify
open Fvapi.Hash
open Fvapi.Json

/-- One case: its name, whether it held, and its wall-clock in milliseconds. -/
structure Outcome where
  name : String
  ok : Bool
  ms : Nat

/-- The decode error of `t`, `none` on success. -/
def errorOf (t : String) : Option DecodeError :=
  match decode t.toUTF8 with
  | .ok _ => none
  | .error e => some e

def check (name : String) (ok : Unit → Bool) : IO Outcome := do
  let t0 ← IO.monoMsNow
  let held := ok ()
  let t1 ← IO.monoMsNow
  IO.println s!"{if held then "PASS" else "FAIL"} {name}"
  return ⟨name, held, t1 - t0⟩

def mappedKernel : KernelSpec := {
  id := .conRon, pinned := ⟨"fixture", ""⟩, args := ["{export}"], timeoutMs := 1
  statusMap := [(0, .accept), (3, .reject), (4, .decline)]
  declinePattern := some "^UNSUPPORTED:(.*)$"
  crashPatterns := ["deep recursion detected"], configTemplate := none }

def kernelValue (args : List String) (template : Option Value := none) : Value :=
  .object <| [("name", .str "nanoda"), ("executable", .str "/fixture"),
    ("sha256", .str (String.ofList (List.replicate 64 '0'))),
    ("args", .arr (args.map .str)), ("env", .object []), ("timeout_ms", .int 1),
    ("status_map", .object [("0", .str "accept")])] ++
    template.toList.map (fun v => ("config_template", v))

def hexRun (n : Nat) (c : Char) : Value := .str (String.ofList (List.replicate n c))

def baseCaps : List (String × Value) := [("export_ms", .int 1), ("comparator_ms", .int 1),
  ("memory_bytes", .int 1), ("keep_bytes", .int 1), ("output_bytes", .int 1), ("tmp_bytes", .int 1)]

def baseRecheck : List (String × Value) := [("package", .str "fvaRecheck"),
  ("version", .str "0.1.0"), ("tag", .str "fvaRecheck-v0.1.0"), ("commit", hexRun 40 'a'),
  ("tree", hexRun 40 'b'), ("source_key", hexRun 64 'c'), ("files_sha256", hexRun 64 'd'),
  ("mode", .str "off")]

/-- A minimal schema-2 profile (parse-level; host identity is `checkHost`'s). -/
def baseProfile : List (String × Value) := [
  ("version", .int 2), ("toolchain", .str "leanprover/lean4:v4.35.0"),
  ("runtime", .object [("sha256", hexRun 64 'a')]), ("export_format", .str "fvapi.export.v1"),
  ("exporter", .object [("executable", .str "{lean_prefix}/bin/leanexport"),
    ("sha256", hexRun 64 'b')]),
  ("comparator", .object [("executable", .str "{lean_prefix}/bin/lake"), ("sha256", hexRun 64 'c'),
    ("source", .str "src/Check.lean"), ("source_sha256", hexRun 64 'd'), ("targets", .arr [])]),
  ("canaries", .object [("source_repo", .str "repo"), ("source_commit", hexRun 40 'e'),
    ("set_sha256", hexRun 64 'f'), ("known_sha256", hexRun 64 '0'), ("files", .object [])]),
  ("policy_version", .int 1),
  ("caps", .object baseCaps), ("recheck", .object baseRecheck),
  ("kernels", .arr [kernelValue ["{export}"]])]

/-- The field `parseProfile` names for `ms` (its id recomputed), `ok` when it parses. -/
def profileField (ms : List (String × Value)) : String :=
  let id := .str (profileId sha256Hex (.object ms))
  match parseProfile sha256Hex (.object (("id", id) :: ms)) with
  | .ok _ => "ok"
  | .error p => p.field

def setField (k : String) (v : Value) (ms : List (String × Value)) : List (String × Value) :=
  ms.map fun m => if m.1 == k then (k, v) else m

def kernelField (v : Value) : String :=
  match Read.kernel "kernels[0]" v with
  | .ok _ => "ok"
  | .error p => p.field

def kernelSet (key : String) (value : Value) (v : Value) : Value :=
  match v with
  | .obj ms => .object (if ms.any (·.1 == key) then setField key value ms else (key, value) :: ms)
  | other => other

/-! D131 differential: the pre-package status mapping + argv/config substitution (2b5a9525
`Replay/Decision.lean` `adaptStatus`, `Replay.lean` `substitute`/`template`: same bodies,
public, local names shortened; the status mapping with U2 L2–L4: crash words of a list, in either
stream, a feature on the first line of a whole stderr alone) against the package path, over inputs
generated from fixed seeds. Paths: the package's own (ASCII, no placeholder text) + one with a space
+ a non-ASCII letter (wider than the package renders). -/
namespace Pre131

def adaptStatus (spec : KernelSpec) (rc : Option Nat) (timedOut : Bool)
    (out err : FvaRecheck.Stream) : KernelStatus × Option String :=
  let text (stream : FvaRecheck.Stream) := String.fromUTF8? ⟨stream.bytes.toArray⟩
  let limit := spec.crashPatterns.any fun words =>
    [out, err].any fun stream => (Regex.search words ((text stream).getD "")).isSome
  if timedOut then (.timeout, none)
  else match rc with
  | none => (.crash, none)
  | some rc =>
    if rc > 128 then (.crash, none)
    else match spec.statusMap.lookup rc with
    | some .accept => (.accept, none)
    | some .reject => (if limit then .crash else .reject, none)
    | some .decline =>
      if limit then (.crash, none)
      else match (if err.complete then text err else none).bind fun told =>
          spec.declinePattern.bind (Regex.search · ((told.splitOn "\n").headD "")) with
      | none => (.crash, some "unnamed_unsupported")
      | some feature => (.decline feature,
          if feature.trimAscii.isEmpty then some "unnamed_unsupported" else none)
    | none => (.crash, none)

def substitute (exportPath configPath : String) (axioms : List String) (s : String) : String :=
  s.replace "{export}" exportPath |>.replace "{config}" configPath
    |>.replace "{axioms}" (",".intercalate axioms)

mutual
def template (e c : String) (axioms : List String) : Value → Value
  | .str "{axioms}" => .arr (axioms.map .str)
  | .str s => .str (substitute e c axioms s)
  | .arr xs => .arr (templateList e c axioms xs)
  | .obj ms => .obj (templateMembers e c axioms ms)
  | v => v
def templateList (e c : String) (a : List String) : List Value → List Value
  | [] => []
  | v :: vs => template e c a v :: templateList e c a vs
def templateMembers (e c : String) (a : List String) :
    List (String × Value) → List (String × Value)
  | [] => []
  | (k, v) :: ms => (k, template e c a v) :: templateMembers e c a ms
end

def argv (e c : String) (axioms args : List String) : List String :=
  args.flatMap fun arg => if arg == "{axioms}" then axioms else [substitute e c axioms arg]

end Pre131

/-- A 64-bit LCG (MMIX constants): the generator state. -/
structure Gen where
  s : Nat
  deriving Inhabited

def Gen.next (g : Gen) : Nat × Gen :=
  let s := (g.s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  (s / 65536, ⟨s⟩)

/-- One of `x :: xs`. -/
def Gen.pick {α : Type} (g : Gen) (x : α) (xs : List α) : α × Gen :=
  let (n, g) := g.next
  ((x :: xs)[n % (xs.length + 1)]?.getD x, g)

/-- Fewer than `bound` picks of `x :: xs`. -/
def Gen.many {α : Type} (g : Gen) (bound : Nat) (x : α) (xs : List α) : List α × Gen := Id.run do
  let (n, g0) := g.next
  let mut g := g0
  let mut out : Array α := #[]
  for _ in [0:n % bound] do
    let (v, g') := g.pick x xs
    g := g'
    out := out.push v
  return (out.toList, g)

def streamPool : List String := ["UNSUPPORTED:", "UNSUPPORTED: ", "deep recursion detected",
  "unknown constant 'Nat.foo'", "unknown constant Bar.baz", "\n", "aab", "b", "", "é", "xyyy",
  "\r\n", "unknown constant '"]

/-- One in eight is cut, one in eight holds a byte that no text has. -/
def Gen.stream (g : Gen) : FvaRecheck.Stream × Gen :=
  let (n, g) := g.next
  let (parts, g) := g.many 4 "UNSUPPORTED:x" streamPool
  let bytes := (String.join parts).toUTF8.toList
  ({ bytes := if n % 8 == 1 then bytes ++ [0xFF] else bytes, complete := n % 8 != 0 }, g)

structure StatusCase where
  spec : KernelSpec
  rc : Option Nat
  timedOut : Bool
  out : FvaRecheck.Stream
  err : FvaRecheck.Stream

def statusCase (g : Gen) : StatusCase × Gen := Id.run do
  let (codes, g0) := g.many 5 0 [1, 2, 3, 4, 127, 128]
  let mut g := g0
  let mut statusMap : List (Nat × Mapped) := []
  for c in codes do
    let (m, g') := g.pick Mapped.accept [.reject, .decline]
    g := g'
    unless statusMap.any (·.1 == c) do statusMap := statusMap ++ [(c, m)]
  let (decline, g1) := g.pick none [some "^UNSUPPORTED:(.*)$",
    some "unknown constant '?([A-Za-z0-9_.']+)", some "^a*a*(b?)$", some "x(y*)"]
  let (crash, g2) := g1.many 3 "deep recursion detected" ["^a*a*(b?)$", "UNSUP", "xyy"]
  -- Mostly a code of the map: what an unmapped one gives is one case.
  let (rc, g3) := g2.pick none ([0, 1, 2, 3, 4, 127, 128, 129, 137, 255].map some ++
    (List.replicate 8 (statusMap.map (some ·.1))).flatten)
  let (t, g4) := g3.next
  let (out, g5) := g4.stream
  let (err, g6) := g5.stream
  let spec := { mappedKernel with statusMap, declinePattern := decline, crashPatterns := crash }
  return ({ spec, rc, timedOut := t % 8 == 0, out, err }, g6)

/-- How `n` generated runs end, each way once per run; none where the two readings differ. -/
def statusEnds (n : Nat) : Option (List String) := do
  let mut g : Gen := ⟨131⟩
  let mut ends : List String := []
  for _ in [0:n] do
    let (one, g') := statusCase g
    g := g'
    let (status, cause) := Pre131.adaptStatus one.spec one.rc one.timedOut one.out one.err
    guard (Recheck.statusOf one.spec one.rc one.timedOut one.out one.err == (status, cause))
    let name := match status with
      | .accept => "accept"
      | .reject => "reject"
      | .decline _ => "decline"
      | .crash => "crash"
      | .timeout => "timeout"
    ends := (name ++ if cause.isSome then ", unnamed" else "") :: ends
  return ends

def axiomPool : List String :=
  ["Classical.choice", "Quot.sound", "{export}", "{config}", "", "a,b", "{axioms}", "é"]

def textPool : List String := ["{config}", "{axioms}", "pre:{export}:post", "{export}|{config}",
  "inline:{axioms}", "{conf{axioms}ig}", "lit", "", "{ex{config}port}", "{export}{export}",
  "\"q\\", "tab\tnl\n", "\u007f"]

def pathPool : List String := ["con-ron.config", "/fvaRecheck/src/export",
  "/fvaRecheck/src/nanoda.config", "/tmp/x y/é"]

def argvAgrees (n : Nat) : Bool := Id.run do
  let mut g : Gen := ⟨977⟩
  for _ in [0:n] do
    let (axioms, g1) := g.many 4 "propext" axiomPool
    let (args, g2) := g1.many 5 "{export}" textPool
    let (e, g3) := g2.pick "export" pathPool
    let (c, g4) := g3.pick "export" pathPool
    g := g4
    let rendered := (Recheck.argPieces axioms args).map (FvaRecheck.render e c)
    if rendered != Pre131.argv e c axioms args then return false
  return true

partial def genValue (depth : Nat) (g : Gen) : Value × Gen := Id.run do
  let (k, g0) := g.next
  let r := k % 8
  if depth == 0 || r < 3 then
    return (Value.str (g0.pick "{export}" textPool).1, (g0.pick "{export}" textPool).2)
  if r == 3 then return (.int (Int.ofNat (k % 97)), g0)
  if r == 4 then return (if k % 16 < 8 then .bool true else .null, g0)
  let (len, g1) := g0.next
  let mut g := g1
  if r == 5 then
    let mut xs : Array Value := #[]
    for _ in [0:len % 4] do
      let (v, g') := genValue (depth - 1) g
      g := g'
      xs := xs.push v
    return (.arr xs.toList, g)
  let mut ms : Array (String × Value) := #[]
  for _ in [0:len % 4] do
    let (key, g') := g.pick "export" ["{export}", "a", "b", "{config}"]
    let (v, g'') := genValue (depth - 1) g'
    g := g''
    ms := ms.push (key, v)
  return (.obj ms.toList, g)

def configAgrees (n : Nat) : Bool := Id.run do
  let mut g : Gen := ⟨4049⟩
  for _ in [0:n] do
    let (axioms, g1) := g.many 4 "propext" axiomPool
    let (v, g2) := genValue 3 g1
    let (e, g3) := g2.pick "export" pathPool
    let (c, g4) := g3.pick "export" pathPool
    g := g4
    if (FvaRecheck.render e c (Recheck.templatePieces axioms v)).toUTF8.data.toList !=
        (print (Pre131.template e c axioms v)).data.toList then
      return false
  return true

/-- Prints PASS|FAIL per case, then the slowest case; exits with the failure count. -/
def main : IO UInt32 := do
  let results ← [
    check "cli: --version prints the version on stdout, rc 0" fun _ =>
      dispatch ["--version"] == ⟨.stdout, s!"fvapi {Fvapi.version}\n", 0⟩,
    check "cli: help + --help print usage on stdout, rc 0" fun _ =>
      dispatch ["help"] == ⟨.stdout, usage, 0⟩ && dispatch ["--help"] == ⟨.stdout, usage, 0⟩,
    check "cli: no argument prints usage on stderr, rc 2" fun _ =>
      dispatch [] == ⟨.stderr, usage, 2⟩,
    check "cli: an unknown command prints usage on stderr, rc 2" fun _ =>
      dispatch ["frobnicate"] == ⟨.stderr, usage, 2⟩ &&
        dispatch ["--version", "x"] == ⟨.stderr, usage, 2⟩
  , check "dev: replay rejects an unknown option pair before IO" fun _ =>
      let valid := ["--package", "package", "--inventory", "package/verify/claims.json",
        "--profile", "profile.json", "--expected-source", "expected-source", "--axioms", ""]
      (Fvapi.Dev.replayFlags valid).isSome &&
        (Fvapi.Dev.replayFlags (valid ++ ["--unexpected", "value"])).isNone
    -- Kernel policy controls (docs/contracts/U2-trust.md P1).
  , check "policy: leanchecker accept + five valid declines fails (no independent accept)" fun _ =>
      verdict [⟨.leanchecker, .accept⟩, ⟨.leancheckerParanoid, .decline "f"⟩,
        ⟨.lean4lean, .decline "f"⟩, ⟨.nanoda, .decline "f"⟩, ⟨.conLeche, .decline "f"⟩,
        ⟨.conRon, .decline "f"⟩] == .fail,
    check "policy: the three lean-lineage kernels accept + three valid declines fails" fun _ =>
      verdict [⟨.leanchecker, .accept⟩, ⟨.leancheckerParanoid, .accept⟩, ⟨.lean4lean, .accept⟩,
        ⟨.nanoda, .decline "f"⟩, ⟨.conLeche, .decline "f"⟩, ⟨.conRon, .decline "f"⟩] == .fail,
    check "policy: leanchecker accept + nanoda accept passes" fun _ =>
      verdict [⟨.leanchecker, .accept⟩, ⟨.nanoda, .accept⟩] == .pass,
    check "policy: missing leanchecker fails" fun _ =>
      verdict [⟨.nanoda, .accept⟩, ⟨.conLeche, .accept⟩] == .fail,
    check "policy: any timeout, crash or reject fails" fun _ =>
      [KernelStatus.timeout, .crash, .reject].all fun s =>
        verdict [⟨.leanchecker, .accept⟩, ⟨.nanoda, .accept⟩, ⟨.conRon, s⟩] == .fail,
    check "policy: empty result list fails" fun _ => verdict [] == .fail,
    check "policy: a blank or whitespace decline feature fails" fun _ =>
      ["", " ", "\t "].all fun f =>
        verdict [⟨.leanchecker, .accept⟩, ⟨.nanoda, .accept⟩, ⟨.conRon, .decline f⟩] == .fail,
    check "policy: accepting lists accepting kernels once each, in profile order" fun _ =>
      accepting [.conRon, .leanchecker, .nanoda]
        [⟨.nanoda, .accept⟩, ⟨.leanchecker, .accept⟩, ⟨.conRon, .decline "x"⟩] ==
        [.leanchecker, .nanoda]
    -- Replay's pure adapters: exit maps decide accept/reject; stderr only names mapped declines.
  , check "regex: fixture anchors, exact capture, empty/space declines, per-line matching" fun _ =>
      Regex.search "^UNSUPPORTED:(.*)$" "noise\nUNSUPPORTED:x\n" == some "x" &&
        Regex.search "^UNSUPPORTED:(.*)$" "UNSUPPORTED:" == some "" &&
        Regex.search "^UNSUPPORTED:(.*)$" "UNSUPPORTED: \t" == some " \t" &&
        Regex.search "^UNSUPPORTED:(.*)$" "prefix UNSUPPORTED:x" == none,
    check "regex: lean4lean optional quote, ranges + greedy capture, crash literal" fun _ =>
      Regex.search "unknown constant '?([A-Za-z0-9_.']+)" "error: unknown constant 'Nat.missing" ==
        some "Nat.missing" &&
        Regex.search "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant Foo_2" ==
          some "Foo_2" &&
        Regex.search "deep recursion detected" "error: deep recursion detected" == some "",
    check "regex: quantified groups, negated classes, escaped literals + malformed subset" fun _ =>
      Regex.search "^(ab)+$" "abab" == some "ab" &&
        Regex.search "^([a-c]*[^0-9]?)\\.$" "abcx." == some "abcx" &&
        ["(", "[", "[z-a]", "(a)(b)", "*x", "a|b", "\\"].all fun s =>
          (Regex.compile s).toOption.isNone,
    check "regex G1: greedy tied parse gives the first star its repetitions" fun _ =>
      Regex.search "^a*(a*)$" "aaa" == some "",
    check "regex G1: nullable repeat captures its last empty iteration" fun _ =>
      Regex.search "^(a*)*$" "a" == some "",
    check "regex: repetition stays in its own atom, never re-enters an earlier piece" fun _ =>
      Regex.search "(a*b+)" "bab" == some "b" &&
        Regex.search "(b+a*)" "bab" == some "ba",
    check "regex G1: first line, leftmost start, longest whole span" fun _ =>
      Regex.search "^U:(.*)$" "noise\nU: \t\nU:named" == some " \t" &&
        Regex.search "U:([a-z]+)" "U:a U:longer" == some "a" &&
        Regex.search "a?(ab)?" "ab" == some "ab" &&
        Regex.search "^U:(.*)$" "U:\nU:named" == some "",
    check "regex Rescape: CR/TAB, literal escaped hyphen, inclusive equal range" fun _ =>
      Regex.search "^(\\r)$" "\r" == some "\r" &&
        Regex.search "^(\\t)$" "\t" == some "\t" &&
        Regex.search "^([a\\-z])$" "-" == some "-" &&
        Regex.search "^([a\\-z])$" "b" == none &&
        Regex.search "^([a-a])$" "a" == some "a" &&
        Regex.search "^([a-a])$" "b" == none &&
        Regex.search "^(\\n)$" "\n" == none,
    check "regex S6: plus needs one repetition" fun _ =>
      Regex.search "^(a+)$" "" == none && Regex.search "^(a+)$" "a" == some "a",
    check "regex S7/S10: terminal positive and negative classes compile and match" fun _ =>
      (Regex.compile "(x)[^a]").toOption.isSome &&
        Regex.search "(x)[^a]" "xb" == some "x" && Regex.search "(x)[^a]" "xa" == none &&
        (Regex.compile "(x)[a]").toOption.isSome &&
        Regex.search "(x)[a]" "xa" == some "x" && Regex.search "(x)[a]" "xb" == none,
    check "regex S17/S19: nullable closure is matched-empty, not absent" fun _ =>
      Regex.search "^a*a*(b?)$" "aa" == some "" &&
        Regex.search "a*a*a*a*(b?)$" "" == some "" &&
        Replay.adaptStatus { mappedKernel with declinePattern := some "^a*a*(b?)$" }
          (some 4) false "aa" == (.decline "", some "unnamed_unsupported"),
    check "regex S21/S22: last scalar and end boundary starts" fun _ =>
      Regex.search "(b)" "ab" == some "b" && Regex.search "(a*)$" "b" == some "" &&
        Regex.search "^(a*)$" "" == some "",
    check "replay status: accept/reject mappings ignore a decline-looking line" fun _ =>
      Replay.mapStatus mappedKernel (some 0) false "UNSUPPORTED:x" == .accept &&
        Replay.mapStatus mappedKernel (some 3) false "UNSUPPORTED:x" == .reject &&
        Replay.mapStatus mappedKernel (some 4) false "UNSUPPORTED:x" == .decline "x",
    check "replay T128: normal mapped exit 128 accepts, higher signal encodings crash" fun _ =>
      let k := { mappedKernel with statusMap := [(128, .accept), (129, .accept)] }
      Replay.adaptStatus k (some 128) false "" == (.accept, none) &&
        Replay.adaptStatus k (some 129) false "" == (.crash, none) &&
        Replay.adaptStatus k (some 128) true "" == (.timeout, none),
    check "replay status: missing/unmapped/signal exits crash; deadline flag wins" fun _ =>
      [none, some 9, some 124, some 137, some 143].all (fun rc =>
        Replay.mapStatus mappedKernel rc false "UNSUPPORTED:x" == .crash) &&
        Replay.mapStatus mappedKernel (some 0) true "" == .timeout &&
        Replay.mapStatus mappedKernel (some 137) true "" == .timeout,
    check "replay status: unnamed decline fails policy; pinned crash pattern overrides rejection"
        fun _ =>
      ["no feature mapping", "UNSUPPORTED:", "UNSUPPORTED: "].all (fun s =>
        !(Replay.mapStatus mappedKernel (some 4) false s).admissible) &&
        Replay.mapStatus mappedKernel (some 3) false "deep recursion detected" == .crash &&
        Replay.mapStatus mappedKernel (some 4) false "deep recursion detected" == .crash &&
        Replay.mapStatus { mappedKernel with declinePattern := none }
          (some 4) false "UNSUPPORTED:x" == .crash &&
        Replay.mapStatus mappedKernel (some 0) false "deep recursion detected" == .accept,
    check "replay status: no decline capture is a crash + unnamed_unsupported" fun _ =>
      Replay.adaptStatus mappedKernel (some 4) false "no feature mapping" ==
        (.crash, some "unnamed_unsupported") &&
        Replay.adaptStatus { mappedKernel with declinePattern := none }
          (some 4) false "UNSUPPORTED:x" == (.crash, some "unnamed_unsupported"),
    check "replay status: matched blank capture stays a decline + unnamed_unsupported" fun _ =>
      ["", " ", "\t\r"].all fun feature =>
        Replay.adaptStatus mappedKernel (some 4) false ("UNSUPPORTED:" ++ feature) ==
          (.decline feature, some "unnamed_unsupported"),
    check "replay verdict: complete unique runs pass; duplicate/extra/missing fail" fun _ =>
      let rs := [⟨.leanchecker, .accept⟩, ⟨.nanoda, .accept⟩]
      let expected := [KernelId.leanchecker, .nanoda]
      Replay.judge expected {} rs == ([], .pass) &&
        [rs ++ rs, rs ++ [⟨.conRon, .accept⟩], rs.drop 1].all fun bad =>
          let (causes, v) := Replay.judge expected {} bad
          causes.contains "kernel_missing" && v == .fail,
    check "replay Tcoverage: two accepts do not cover three expected kernels" fun _ =>
      let expected := [KernelId.leanchecker, .nanoda, .conRon]
      let rs := [⟨KernelId.leanchecker, KernelStatus.accept⟩, ⟨.nanoda, .accept⟩]
      !Replay.complete expected rs && verdict rs == .pass &&
        Replay.judge expected {} rs == (["kernel_missing"], .fail),
    check "replay C2: every applicable cause once, independent of order" fun _ =>
      let l := KernelId.leanchecker
      let n := KernelId.nanoda
      let c := KernelId.conLeche
      let r := KernelId.conRon
      let accepts := [⟨l, KernelStatus.accept⟩, ⟨n, .accept⟩]
      let cases : List (List KernelId × Replay.Facts × List KernelResult × List String) := [
        ([l, n, r], ⟨["kernel_identity_mismatch"], false, true, none⟩, accepts,
          ["kernel_identity_mismatch", "challenge_mismatch", "kernel_missing"]),
        ([l, n], ⟨[], false, false, none⟩, [], ["challenge_mismatch", "export_failed",
          "kernel_missing", "insufficient_independent_kernels"]),
        ([l, n], ⟨[], false, true, some "forbidden_axiom"⟩, [], ["challenge_mismatch",
          "forbidden_axiom", "kernel_missing", "insufficient_independent_kernels"]),
        ([l, n, c, r], {}, accepts ++ [⟨c, .crash⟩, ⟨r, .reject⟩],
          ["kernel_crashed", "kernel_rejected"]),
        ([l, n, c, r], {}, accepts ++ [⟨c, .reject⟩, ⟨r, .timeout⟩],
          ["kernel_rejected", "kernel_timeout"]),
        ([l, n, c, r], {}, accepts ++ [⟨c, .reject⟩, ⟨r, .decline " \t"⟩],
          ["kernel_rejected", "unnamed_unsupported"]),
        ([l, n], ⟨["challenge_mismatch", "challenge_mismatch"], false, true,
          some "challenge_mismatch"⟩, accepts, ["challenge_mismatch"])]
      cases.all fun (expected, facts, rs, wanted) =>
        let (causes, v) := Replay.judge expected facts rs
        v == .fail && decide causes.Nodup &&
          causes.all wanted.contains && wanted.all causes.contains,
    check "replay verdict: snapshot/export/comparator/setup failures defeat acceptance" fun _ =>
      let rs := [⟨.leanchecker, .accept⟩, ⟨.nanoda, .accept⟩]
      let expected := [KernelId.leanchecker, .nanoda]
      let cases : List (Replay.Facts × String) := [
        (⟨[], false, true, none⟩, "challenge_mismatch"),
        (⟨[], true, false, none⟩, "export_failed"),
        (⟨[], true, true, some "comparator_error"⟩, "comparator_error"),
        (⟨["profile_mismatch"], true, true, none⟩, "profile_mismatch")]
      cases.all fun (facts, cause) =>
        let (causes, v) := Replay.judge expected facts rs
        causes.contains cause && v == .fail,
    check "replay verdict: each kernel failure cause + insufficient independence" fun _ =>
      let expected := [KernelId.leanchecker, .nanoda, .conRon]
      let cases : List (KernelStatus × String) := [(.reject, "kernel_rejected"),
        (.crash, "kernel_crashed"), (.timeout, "kernel_timeout"),
        (.decline " \t", "unnamed_unsupported")]
      cases.all (fun (status, cause) =>
        let (causes, v) := Replay.judge expected {}
          [⟨.leanchecker, .accept⟩, ⟨.nanoda, .accept⟩, ⟨.conRon, status⟩]
        causes.contains cause && v == .fail) &&
        (Replay.judge [.leanchecker, .nanoda] {}
          [⟨.leanchecker, .accept⟩, ⟨.nanoda, .decline "x"⟩]).1.contains
            "insufficient_independent_kernels" &&
        (Replay.judge [.leanchecker, .nanoda] {}
          [⟨.leanchecker, .decline "x"⟩, ⟨.nanoda, .accept⟩]).1.contains
            "insufficient_independent_kernels",
    check "replay comparator: pinned diagnostics; setup/signal/deadline remain errors" fun _ =>
      Replay.comparatorCause (some 1) false "error: Illegal axiom detected: 'sorryAx'" ==
          some "forbidden_axiom" &&
        Replay.comparatorCause (some 1) false
          "error: Const does not match between challenge and target 'Fvapi.Subject.double'" ==
            some "challenge_mismatch" &&
        Replay.comparatorCause (some 1) false
          "Challenge and solution theorem statement do not match: 'claim'" ==
            some "challenge_mismatch" &&
        Replay.comparatorCause (some 1) false
          "Challenge and solution constant kind don't match: 'claim'" ==
            some "challenge_mismatch" &&
        [none, some 2, some 143].all (fun rc =>
          Replay.comparatorCause rc false "parse failure" == some "comparator_error") &&
        Replay.comparatorCause (some 0) true "" == some "comparator_error" &&
        Replay.comparatorCause (some 0) false "Illegal axiom detected:" == none,
    check "replay C1: comparator terminal facts precede semantic stderr" fun _ =>
      let markers := ["Illegal axiom detected: 'sorryAx'",
        "Challenge and solution theorem statement do not match: 'claim'"]
      let terminal := [(some 1, true), (none, false), (some 143, false), (some 128, false)]
      terminal.all (fun (rc, expired) => markers.all fun stderr =>
        Replay.comparatorCause rc expired stderr == some "comparator_error") &&
        markers.all (fun stderr => Replay.comparatorCause (some 0) false stderr == none) &&
        Replay.comparatorCause (some 1) false markers.head! == some "forbidden_axiom" &&
        Replay.comparatorCause (some 1) false markers[1]! == some "challenge_mismatch",
    check "profile: argv reaches export directly or via a config value, not a config key" fun _ =>
      (Read.kernel "kernels[0]" (kernelValue ["{export}"])).toOption.isSome &&
        (Read.kernel "kernels[0]" (kernelValue ["{config}"]
          (some (.object [("export_file_path", .str "{export}")])))).toOption.isSome &&
        [kernelValue [], kernelValue ["file"], kernelValue ["{config}"],
          kernelValue ["{config}"] (some (.object [("{export}", .str "file")]))].all fun v =>
            match Read.kernel "kernels[0]" v with
            | .error p => p.field == "kernels[0].args"
            | .ok _ => false
  , check "replay D131: package status = the 2b5a9525 mapping + U2 L2-L4 over 20,000 generated runs"
      fun _ => (statusEnds 20000).any fun ends =>
        ["accept", "reject", "decline", "decline, unnamed", "crash", "crash, unnamed",
          "timeout"].all fun name => ends.count name ≥ 100
  , check "replay L3: a kernel's own limit is a crash in either stream, whichever words name it"
      fun _ =>
      let k := { mappedKernel with crashPatterns := ["^PANIC", "[(]kernel[)] deep recursion"] }
      let told := "at x: (kernel) deep recursion: loop"
      [3, 4].all (fun rc => Replay.adaptStatus k (some rc) false told == (.crash, none) &&
          Replay.adaptStatus k (some rc) false "" (stdout := told) == (.crash, none) &&
          Replay.adaptStatus k (some rc) false "UNSUPPORTED:x" (stdout := "a\nPANIC") ==
            (.crash, none)) &&
        Replay.adaptStatus k (some 0) false told (stdout := told) == (.accept, none) &&
        Replay.adaptStatus k (some 3) false "(kernel) type mismatch" == (.reject, none)
  , check "replay L4: a decline names its feature on the first line of stderr alone" fun _ =>
      let unnamed : KernelStatus × Option String := (.crash, some "unnamed_unsupported")
      Replay.adaptStatus mappedKernel (some 4) false "UNSUPPORTED:x\nmore" ==
          (.decline "x", none) &&
        Replay.adaptStatus mappedKernel (some 4) false "fuel [at def d\nUNSUPPORTED:x" == unnamed &&
        Replay.adaptStatus mappedKernel (some 4) false "\nUNSUPPORTED:x" == unnamed &&
        Replay.adaptStatus mappedKernel (some 4) false "" (stdout := "UNSUPPORTED:x") == unnamed
  , check "replay D131: package argv + config bytes = 2b5a9525's substitution (5,000 each)"
      fun _ => argvAgrees 5000 && configAgrees 5000
    -- SHA-256 known answers (FIPS 180-2 examples) through HACL* (docs/contracts/U3-codecs.md S3).
  , check "sha256: FIPS 180-2 'abc', empty, 448-bit message" fun _ =>
      hex (sha256 "abc".toUTF8) ==
          "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
        hex (sha256 .empty) ==
          "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
        hex (sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8) ==
          "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
    check "sha256: streaming over uneven chunks = one-shot" fun _ =>
      let data := ByteArray.mk ((List.range 1000).map (·.toUInt8)).toArray
      let chunked := (List.range 143).foldl
        (fun s i => Sha256.update s (data.extract (7 * i) (7 * i + 7))) Sha256.init
      Sha256.finish chunked == sha256 data &&
        Sha256.finish (Sha256.update (Sha256.update Sha256.init "ab".toUTF8) "c".toUTF8) ==
          sha256 "abc".toUTF8
    -- Profile values the pinned tools implement + executable identity (U2 P2).
  , check "profile: export_format, policy_version, canaries shape, absolute executables" fun _ =>
      profileField baseProfile == "ok" &&
        profileField (setField "export_format" (.str "fvapi.export.v2") baseProfile) ==
          "export_format" &&
        profileField (setField "policy_version" (.int 2) baseProfile) == "policy_version" &&
        profileField (setField "canaries" (.object [("source_repo", .str "repo"),
          ("source_commit", hexRun 40 'e'), ("set_sha256", hexRun 64 'f'),
          ("known_sha256", hexRun 64 '0')]) baseProfile) == "canaries.files" &&
        profileField (setField "canaries" (.object [("source_repo", .str "repo"),
          ("source_commit", .str "abc"), ("set_sha256", hexRun 64 'f'),
          ("known_sha256", hexRun 64 '0'), ("files", .object [])]) baseProfile) ==
          "canaries.source_commit" &&
        profileField (setField "exporter" (.object [("executable", .str "bin/leanexport"),
          ("sha256", hexRun 64 'b')]) baseProfile) == "exporter.executable"
  , check "profile T128: status maps admit 128 and reject ambiguous higher exits" fun _ =>
      let k := kernelValue ["{export}"]
      kernelField (kernelSet "status_map" (.object [("128", .str "accept")]) k) == "ok" &&
        ["129", "255", "256"].all fun code =>
          kernelField (kernelSet "status_map" (.object [(code, .str "reject")]) k) ==
            "kernels[0].status_map",
    check "profile C1: every cap and kernel deadline is positive" fun _ =>
      ["export_ms", "comparator_ms", "memory_bytes", "keep_bytes", "output_bytes",
          "tmp_bytes"].all (fun name =>
        let caps := .object (setField name (.int 0) baseCaps)
        profileField (setField "caps" caps baseProfile) == "caps." ++ name) &&
        kernelField (kernelSet "timeout_ms" (.int 0) (kernelValue ["{export}"])) ==
          "kernels[0].timeout_ms",
    check "profile C2: exporter pin diagnostics name the absent or malformed field" fun _ =>
      profileField (setField "exporter" (.object [("executable", .str "/fixture")])
        baseProfile) == "exporter.sha256" &&
        [(64, 'g'), (63, 'a')].all fun (width, c) =>
          profileField (setField "exporter" (.object [("executable", .str "/fixture"),
            ("sha256", hexRun width c)]) baseProfile) == "exporter.sha256",
    check "profile C3: nested config needs an export value, not scalar or empty array" fun _ =>
      [.object [("debug", .bool false)], .object [("files", .arr [])]].all (fun config =>
        kernelField (kernelValue ["{config}"] (some config)) == "kernels[0].args") &&
        kernelField (kernelValue ["{config}"] (some (.object [("files",
          .arr [.str "literal", .str "{export}"])]))) == "ok",
    check "profile C4: decoded mapped statuses retain all three meanings" fun _ =>
      [("accept", Mapped.accept), ("reject", .reject), ("decline", .decline)].all fun (s, m) =>
        match Read.mapped "mapping" (.str s) with
        | .ok got => got == m
        | .error _ => false,
    check "profile S9: canary commit is hex, not only the correct width" fun _ =>
      profileField (setField "canaries" (.object [("source_repo", .str "repo"),
        ("source_commit", hexRun 40 'g'), ("set_sha256", hexRun 64 'f'),
        ("known_sha256", hexRun 64 '0'), ("files", .object [])]) baseProfile) ==
          "canaries.source_commit",
    check "profile D131: schema 2 alone, recheck pin shape, kept stream within the output cap"
        fun _ =>
      profileField (setField "version" (.int 1) baseProfile) == "version" &&
        profileField (setField "version" (.int 3) baseProfile) == "version" &&
        profileField (setField "caps" (.object (setField "keep_bytes" (.int 2) baseCaps))
          baseProfile) == "caps.keep_bytes" &&
        [("package", .str "fva"), ("mode", .str "nested"), ("commit", hexRun 40 'g'),
            ("tree", hexRun 39 'a'), ("source_key", hexRun 64 'A'),
            ("files_sha256", .int 0)].all (fun (key, v) =>
          profileField (setField "recheck" (.object (setField key v baseRecheck)) baseProfile) ==
            "recheck." ++ key) &&
        profileField (setField "recheck" (.object (baseRecheck.filter (·.1 != "tag")))
          baseProfile) == "recheck.tag",
    check "profile D131: kernel env names + library pins" fun _ =>
      let k := kernelValue ["{export}"]
      kernelField (kernelSet "env" (.object [("LC_ALL", .str "C")]) k) == "ok" &&
        [("A=B", .str "x"), ("", .str "x"), ("X", .int 1)].all (fun (name, v) =>
          (kernelField (kernelSet "env" (.object [(name, v)]) k)).startsWith "kernels[0].env") &&
        kernelField (kernelSet "libraries" (.arr [.object [("path", .str "/lib.so"),
          ("sha256", hexRun 64 'e')]]) k) == "ok" &&
        kernelField (kernelSet "libraries" (.arr [.object [("path", .str "/lib.so"),
          ("sha256", hexRun 63 'e')]]) k) == "kernels[0].libraries[0].sha256" &&
        kernelField (kernelSet "libraries" (.object []) k) == "kernels[0].libraries",
    check "profile D131: {lean_prefix} only as a path's first component" fun _ =>
      let k := kernelValue ["{export}"]
      let lib (path : String) := kernelSet "libraries"
        (.arr [.object [("path", .str path), ("sha256", hexRun 64 'e')]]) k
      kernelField (lib "{lean_prefix}/lib/lean/libx.so") == "ok" &&
        kernelField (lib "/opt/libx.so") == "ok" &&
        kernelField (lib "/local/{lean_prefix}/libx.so") == "kernels[0].libraries[0].path" &&
        kernelField (lib "{lean_prefix}/a/{lean_prefix}/b") == "kernels[0].libraries[0].path" &&
        kernelField (kernelSet "executable" (.str "/x/{lean_prefix}/k") k) ==
          "kernels[0].executable",
    check "profile S19: decline requires a capture; literal crash pattern remains valid" fun _ =>
      let k := kernelValue ["{export}"]
      kernelField (kernelSet "decline_pattern" (.str "^UNSUPPORTED:x$") k) ==
          "kernels[0].decline_pattern" &&
        kernelField (kernelSet "crash_pattern" (.str "deep recursion detected")
          (kernelSet "decline_pattern" (.str "^UNSUPPORTED:(.*)$") k)) == "ok",
    check "profile L1/L2: a stack is unlimited or not told; crash patterns = one or a nonempty list"
        fun _ =>
      let plain := kernelValue ["{export}"]
      let field (key : String) (v : Value) := kernelField (kernelSet key v plain)
      let crash (vs : List Value) := field "crash_pattern" (.arr vs)
      field "stack" (.str "unlimited") == "ok" &&
        [Value.str "default", .str "", .int 0, .null].all
          (field "stack" · == "kernels[0].stack") &&
        crash [.str "^A"] == "ok" && crash [.str "^A", .str "(b)"] == "ok" &&
        [Value.arr [], .int 1, .null, .str "("].all
          (field "crash_pattern" · == "kernels[0].crash_pattern") &&
        [Value.int 1, .null, .str "("].all
          (crash [.str "^A", ·] == "kernels[0].crash_pattern[1]") &&
        match Read.kernel "k" (kernelSet "stack" (.str "unlimited")
            (kernelSet "crash_pattern" (.arr [.str "^A", .str "^B"]) plain)) with
        | .ok k => k.unlimitedStack && k.crashPatterns == ["^A", "^B"]
        | .error _ => false
    -- JSON profile controls (docs/contracts/U3-codecs.md J3–J4; the blind suite is TestsU3).
  , check "json: members sorted, canonical text, jq escapes" fun _ =>
      (match decode "{\"b\":1,\"a\":[true,null,\"\\u007f/\\ud83d\\ude00\"]}".toUTF8 with
        | .ok v => (print v).data.toList ==
            "{\"a\":[true,null,\"\\u007f/😀\"],\"b\":1}".toUTF8.data.toList
        | .error _ => false),
    check "json: precedence — depth before syntax, syntax before caps + duplicates" fun _ =>
      let rep (n : Nat) (s : String) := String.join (List.replicate n s)
      errorOf ("x" ++ rep 33 "[") == some .tooLarge &&
        errorOf ("\"" ++ rep 33 "[") == some .malformed &&
        errorOf ("\"" ++ rep 65537 "a" ++ "\"x") == some .malformed &&
        errorOf ("{\"a\":\"" ++ rep 65537 "a" ++ "\",\"a\":1}") == some .tooLarge &&
        errorOf "{\"a\":1,\"\\u0061\":2}" == some .duplicateKey,
    check "json: integers ±(2^53 − 1) only, no -0 / 01 / 1.0 / 1e0" fun _ =>
      (match decode "-9007199254740991".toUTF8 with
        | .ok v => v == .int (-9007199254740991)
        | .error _ => false) &&
        ["9007199254740992", "-0", "01", "1.0", "1e0", "+1"].all fun t =>
          errorOf t == some .malformed
    -- What the client tells of another's words (docs/contracts/U9-client.md B3).
  , check "client B3: of the service's words nothing is told that holds the key" fun _ =>
      let key := "fvapi_" ++ String.ofList (List.replicate 12 'a') ++ "_" ++
        String.ofList (List.replicate 64 'b')
      let service : Fvapi.Client.Service := ⟨⟨"https://a.example", true⟩, key, none⟩
      let told (status : Nat) (members : List (String × Value)) : Fvapi.Client.Told :=
        (Fvapi.Client.Heard.read service { route := .lookup, path := "/v1/lookup" } {
          exit := 0
          out := print (.object members) ++ (toString status).toUTF8
          more := false
          why := "" }).told service
      [told 200 [("required_features", .arr [.str key])],
        told 400 [("error", .str "unsupported"), ("detail", .str s!"not with {key}")],
        told 400 [("error", .str "malformed"), ("detail", .str key)]].all fun
          | .unsupported why | .refused _ why => (why.splitOn key).length == 1
          | _ => false
    -- What the founder hears of a check (docs/contracts/U10-check.md D4).
  , check "check D4: no answer without a certificate is silent where one was wanted" fun _ =>
      let line := "{\"output\":null,\"verdict\":\"accept\"}\n".toUTF8
      let hex := String.ofList (List.replicate 64 'a')
      let heard (wanted : Bool) (why : Option String) (tried : Option Fvapi.Check.Tried) :=
        Fvapi.Serve.Checking.heard wanted (.ran ⟨why, line.size, 1⟩ line tried)
      let none_ (why : String) (causes : List String) : List (String × List (String × Value)) :=
        [("certificate", [("why", .str why), ("causes", .arr (causes.map .str))])]
      heard true none (some ⟨[], some hex, 1⟩) == [] && heard false none none == [] &&
        heard true none none == none_ "none" ["lost"] &&
        heard true none (some ⟨["late"], none, 1⟩) == none_ "none" ["late"] &&
        heard true none (some ⟨["late", "kernel_rejected"], some hex, 1⟩) ==
          none_ "refused" ["late", "kernel_rejected"] &&
        [none, some "", some (hex ++ "a"), some (hex.map Char.toUpper)].all (fun name =>
          heard true none (some ⟨[], name, 1⟩) == none_ "none" ["nameless"]) &&
        heard true (some "time") none == [("checker", [("why", .str "time")])]
  ].mapM id
  let failed := (results.filter (!·.ok)).length
  match results.foldl (fun acc r => if r.ms ≥ acc.ms then r else acc) ⟨"", true, 0⟩ with
  | slowest => IO.println s!"slowest: {slowest.name} ({slowest.ms} ms)"
  IO.println s!"tests: {results.length - failed} passed, {failed} failed"
  return failed.toUInt32

