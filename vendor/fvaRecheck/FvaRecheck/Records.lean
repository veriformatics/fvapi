import FvaRecheck.Rules
import FvaRecheck.Json

/-! A kernel run's records → how it ended + what was kept of its output (contract C8), and which
rule gave its status (v2.1 provenance). The supervisor (`timeout --verbose`) writes its own stderr
(SUP); the sandbox writes JSON status records (STATUS: `bwrap --json-status-fd`, or the inner
shell under `off`). -/

namespace FvaRecheck

/-- A stream as read: its first `keepBytes` bytes, its file's size, and whether the bytes are all
of it. -/
structure Kept where
  bytes : ByteArray
  total : Nat
  complete : Bool

instance : Inhabited Kept := ⟨{ bytes := .empty, total := 0, complete := true }⟩

/-- The kept form of a stream file: complete = all of it kept and below the file cap (output
reaching the cap counts as cut, at exactly the cap too). -/
def Kept.of (bytes : ByteArray) (total keep cap : Nat) : Kept :=
 { bytes := bytes.extract 0 keep, total, complete := decide (total ≤ keep) && decide (total < cap) }

/-- An empty, complete stream (a merged capture's `err`). -/
def Kept.none : Kept := default

/-- The stream the rules read. -/
def Kept.stream (k : Kept) : Stream := { bytes := k.bytes.toList, complete := k.complete }

/-- A line `timeout --verbose` writes to its stderr when it signals at the deadline:
`<program>: sending signal …`, `<program>` = `timeout` (uutils) or the path the launcher ran it by
(GNU coreutils prints `argv[0]`: `/usr/bin/timeout: sending signal TERM to command …`). -/
def deadlineRecord (l : List UInt8) : Bool :=
  let sep : List UInt8 := ": ".toUTF8.toList
  match (List.range l.length).find? fun i => sep.isPrefixOf (l.drop i) with
  | some i =>
    let prog := l.take i
    let base := (prog.reverse.takeWhile (· != 47)).reverse
    base == "timeout".toUTF8.toList && "sending signal ".toUTF8.toList.isPrefixOf (l.drop (i + 2))
  | none => false

/-- The exit codes the status stream records, in order (other records ignored); `error` = an
unreadable stream. -/
def exitRecords (status : ByteArray) : Except String (List Nat) := do
  let some s := String.fromUTF8? status | throw "the status stream is not UTF-8"
  let vs ← Json.parseAll s
  vs.foldlM (init := []) fun acc v => do
    let .obj _ := v | throw "a status record that is not an object"
    match v.getAll "exit-code" with
    | [] => pure acc
    | [c] => match c.nat? with
      | some n => pure (acc ++ [n])
      | none => throw "an exit-code record that is not a natural number"
    | _ => throw "a record with two exit codes"

/-- The first line of `b` as text, when it is not empty. -/
private def firstLine (b : ByteArray) : Option String :=
  match linesTR b.toList with
  | l :: _ => if l.isEmpty then none else some (text l)
  | [] => none

/-- How a run ended: the supervisor's own deadline record first, whatever the status stream holds
(deadline precedence: a TERM-killed canary attempt stays a timeout); else exactly one exit-code
record, equal to the supervisor's exit status; no record → `setup` (the kernel never started:
`diag`'s first line, `diag` = the file holding the kernel's stderr); anything else → `protocol`. -/
def endOf (rc : Nat) (status sup diag : ByteArray) : End :=
  if (linesTR sup.toList).any deadlineRecord then
    if rc == 124 || rc == 137 then .timedOut
    else .protocol s!"a deadline record with supervisor exit status {rc}"
  else match exitRecords status with
    | .error e => .protocol e
    | .ok [] => .setup <| (firstLine diag).getD <| match firstLine sup with
      | some l => s!"{l} (supervisor exit status {rc})"
      | none => s!"no exit record (supervisor exit status {rc})"
    | .ok [n] =>
      if n == rc then .exited n else .protocol s!"exit record {n}, supervisor exit status {rc}"
    | .ok ns => .protocol s!"{ns.length} exit records"

/-- Which rule gave a status (v2.1): its index, none (→ crash), an exit code above 128 (→ crash),
or the end itself (`timedOut`, `setup`, `protocol`). -/
inductive Provenance where
  | rule (index : Nat)
  | noRule
  | above128
  | ended (kind : String)
deriving Repr, DecidableEq, Inhabited

/-- The first rule of `rs` matching the run that exited with `n`, with its index from `i`. -/
def firstMatch (re : Search) (o : Obs) (n : Nat) : List Rule → Nat → Option (Nat × Rule)
  | [], _ => none
  | r :: rs, i => if r.matches re o n then some (i, r) else firstMatch re o n rs (i + 1)

/-- `classify` + the provenance of its result (`FvaRecheck.Proof.Provenance`: the status component
= `classify`'s). -/
def classifyWhy (re : Search) (rules : List Rule) (o : Obs) : Option Status × Provenance :=
  match o.end with
  | .setup _ => (none, .ended "setup")
  | .protocol _ => (none, .ended "protocol")
  | .timedOut => (some .timeout, .ended "timedOut")
  | .exited n =>
    if 128 < n then (some .crash, .above128)
    else match firstMatch re o n rules 0 with
      | some (i, r) => (some (r.result re o), .rule i)
      | none => (some .crash, .noRule)

end FvaRecheck
