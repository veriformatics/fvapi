import tests.unit.Harness
import Fvapi.Verify.Replay.Decision

open Fvapi.Verify
open Fvapi.Json

def mappedKernel : KernelSpec := {
  id := .conRon, pinned := ⟨"fixture", ""⟩, args := ["{export}"], timeoutMs := 1
  statusMap := [(0, .accept), (3, .reject), (4, .decline)]
  declinePattern := some "^UNSUPPORTED:(.*)$"
  crashPattern := some "deep recursion detected", configTemplate := none }

/-! D131 differential: the pre-package status mapping + argv/config substitution (2b5a9525
`Replay/Decision.lean` `adaptStatus`, `Replay.lean` `substitute`/`template`: same bodies,
public, local names shortened) against the package path, over inputs generated from fixed
seeds. Paths: the package's own (ASCII, no placeholder text) + one with a space + a non-ASCII
letter (wider than the package renders). Stderr is always whole here: the cut boundary =
`tests/replay/bindings.py decline-cut`. -/
namespace Pre131

def adaptStatus (spec : KernelSpec) (rc : Option Nat) (timedOut : Bool)
    (stderr : String) : KernelStatus × Option String :=
  if timedOut then (.timeout, none)
  else match rc with
  | none => (.crash, none)
  | some rc =>
    if rc > 128 then (.crash, none)
    else match spec.statusMap.lookup rc with
    | some .accept => (.accept, none)
    | some .reject =>
      if (spec.crashPattern.bind (Regex.search · stderr)).isSome then (.crash, none)
      else (.reject, none)
    | some .decline =>
      if (spec.crashPattern.bind (Regex.search · stderr)).isSome then (.crash, none)
      else match spec.declinePattern.bind (Regex.search · stderr) with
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

def stderrPool : List String := ["UNSUPPORTED:", "UNSUPPORTED: ", "deep recursion detected",
  "unknown constant 'Nat.foo'", "unknown constant Bar.baz", "\n", "aab", "b", "", "é", "xyyy",
  "\r\n", "unknown constant '"]

def statusCase (g : Gen) : (KernelSpec × Option Nat × Bool × String) × Gen := Id.run do
  let (codes, g0) := g.many 5 0 [1, 2, 3, 4, 127, 128]
  let mut g := g0
  let mut statusMap : List (Nat × Mapped) := []
  for c in codes do
    let (m, g') := g.pick Mapped.accept [.reject, .decline]
    g := g'
    unless statusMap.any (·.1 == c) do statusMap := statusMap ++ [(c, m)]
  let (decline, g1) := g.pick none [some "^UNSUPPORTED:(.*)$",
    some "unknown constant '?([A-Za-z0-9_.']+)", some "^a*a*(b?)$", some "x(y*)"]
  let (crash, g2) := g1.pick none [some "deep recursion detected", some "^a*a*(b?)$",
    some "UNSUP"]
  let (rc, g3) := g2.pick none [some 0, some 1, some 2, some 3, some 4, some 127, some 128,
    some 129, some 137, some 255]
  let (t, g4) := g3.next
  let (parts, g5) := g4.many 4 "UNSUPPORTED:x" stderrPool
  let spec := { mappedKernel with statusMap, declinePattern := decline, crashPattern := crash }
  return ((spec, rc, t % 8 == 0, String.join parts), g5)

def statusAgrees (n : Nat) : Bool := Id.run do
  let mut g : Gen := ⟨131⟩
  for _ in [0:n] do
    let ((spec, rc, timedOut, stderr), g') := statusCase g
    g := g'
    if Recheck.statusOf spec rc timedOut stderr != Pre131.adaptStatus spec rc timedOut stderr then
      return false
  return true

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

def main : IO UInt32 := report [
    check "regex S17/S19: nullable closure is matched-empty, not absent" fun _ =>
      Regex.search "^a*a*(b?)$" "aa" == some "" &&
        Regex.search "a*a*a*a*(b?)$" "" == some "" &&
        Replay.adaptStatus { mappedKernel with declinePattern := some "^a*a*(b?)$" }
          (some 4) false "aa" == (.decline "", some "unnamed_unsupported"),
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
    check "replay D131: package status = the 2b5a9525 mapping over 20,000 generated runs" fun _ =>
      statusAgrees 20000,
    check "replay D131: package argv + config bytes = 2b5a9525's substitution (5,000 each)"
      fun _ => argvAgrees 5000 && configAgrees 5000]
