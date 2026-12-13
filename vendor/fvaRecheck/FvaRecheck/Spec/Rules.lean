import FvaRecheck.Spec

/-!
# Status rules: from a run's end and output to a status (reviewed once)

Contract `docs/contracts/U38-recheck.md` C4. A tool's profile gives each kernel an ordered list of
rules over its exit code and output bytes: the first rule that matches gives the status, and no
match is a crash. An exit code above 128 (a signal's) is a crash before any rule. A timeout comes
from the supervisor's deadline record, never from a rule. A run that could not start, or whose
supervisor record is unreadable, gets no status: the environment failed, not the kernel. The
regular-expression search is a parameter (its implementation, `FvaRecheck.Regex`, is tested glue).
-/

namespace FvaRecheck

/-- How a run ended, as its supervisor saw it. -/
inductive End where
  /-- The kernel exited with this code (killed by signal `s`: `128 + s`). -/
  | exited (code : Nat)
  /-- Its deadline passed first. -/
  | timedOut
  /-- It could not start (sandbox setup, a missing program). -/
  | setup (msg : String)
  /-- The supervisor's record of it is unreadable. -/
  | protocol (msg : String)
deriving Repr, DecidableEq, Inhabited

/-- An output stream as kept: its bytes, and whether they are all of it. -/
structure Stream where
  bytes : List UInt8
  complete : Bool
deriving Repr, DecidableEq, Inhabited

/-- What the rules read of a run (a merged capture keeps both streams in `out`). -/
structure Obs where
  «end» : End
  out : Stream
  err : Stream
deriving Repr, DecidableEq, Inhabited

/-- Which stream a test reads. -/
inductive Which where
  | out | err
deriving Repr, DecidableEq, Inhabited

/-- The stream `w` of `o`. -/
def Obs.stream (o : Obs) : Which → Stream
  | .out => o.out
  | .err => o.err

/-- A stream's lines: the pieces between line feeds (`k` line feeds make `k + 1` lines, so a final
line feed leaves an empty last line). -/
def lines (b : List UInt8) : List (List UInt8) := go b []
where
  go : List UInt8 → List UInt8 → List (List UInt8)
    | [], cur => [cur.reverse]
    | c :: rest, cur => if c = 10 then cur.reverse :: go rest [] else go rest (c :: cur)

/-- What follows the last place `m` occurs in `l`, when it occurs. -/
def afterLast (m l : List UInt8) : Option (List UInt8) :=
  ((List.range (l.length + 1)).reverse.find? fun i => m.isPrefixOf (l.drop i)).map
    fun i => l.drop (i + m.length)

/-- What a test reads of a stream. -/
inductive Select where
  /-- Every byte. -/
  | whole
  /-- The first line. -/
  | firstLine
  /-- The last line starting with `pre`: what follows the last `marker` in it when that occurs,
  else what follows `pre`. -/
  | lastWith (pre : List UInt8) (marker : Option (List UInt8))
deriving Repr, DecidableEq, Inhabited

/-- The selection from `b` (`none`: no such line). -/
def Select.apply : Select → List UInt8 → Option (List UInt8)
  | .whole, b => some b
  | .firstLine, b => (lines b).head?
  | .lastWith pre m, b => ((lines b).reverse.find? pre.isPrefixOf).map fun l =>
      (m.bind (afterLast · l)).getD (l.drop pre.length)

/-- A condition on a run's output. -/
inductive Test where
  /-- The selection is exactly `lit`. -/
  | eq (s : Which) (sel : Select) (lit : List UInt8)
  /-- The selection starts with one of `lits`. -/
  | prefixAny (s : Which) (sel : Select) (lits : List (List UInt8))
  /-- The selection is `pre`, one or more ASCII digits, then `suf`. -/
  | digitsBetween (s : Which) (sel : Select) (pre suf : List UInt8)
  /-- The kept bytes are the whole stream. -/
  | complete (s : Which)
  /-- The regular expression `pat` matches the stream. -/
  | regex (s : Which) (pat : String)
deriving Repr, DecidableEq, Inhabited

/-- A regular-expression search: the capture of the first match of a pattern in a stream's bytes
(`""` for a pattern without a group), `none` when nothing matches. -/
abbrev Search := String → List UInt8 → Option String

/-- `t` holds of the run. -/
def Test.Holds (re : Search) (o : Obs) : Test → Prop
  | .eq s sel lit => sel.apply (o.stream s).bytes = some lit
  | .prefixAny s sel lits => ∃ r, sel.apply (o.stream s).bytes = some r ∧ ∃ p ∈ lits, p <+: r
  | .digitsBetween s sel pre suf => ∃ ds, sel.apply (o.stream s).bytes = some (pre ++ ds ++ suf) ∧
      ds ≠ [] ∧ ∀ c ∈ ds, 48 ≤ c ∧ c ≤ 57
  | .complete s => (o.stream s).complete = true
  | .regex s pat => re pat (o.stream s).bytes ≠ none

/-- Where a decline's detail comes from. -/
inductive Source where
  /-- Nowhere: the detail is empty. -/
  | none
  /-- A selection, as text. -/
  | select (s : Which) (sel : Select)
  /-- The capture of `pat`'s first match in the stream (`""` when nothing matches). -/
  | capture (s : Which) (pat : String)
deriving Repr, DecidableEq, Inhabited

/-- A decline's detail: its source as text, cut before the last `cutLast` in it, at most `cap`
UTF-8 bytes when a cap is set. -/
structure Detail where
  source : Source
  cutLast : Option String := none
  cap : Option Nat := none
deriving Repr, DecidableEq, Inhabited

/-- Bytes as text: UTF-8 when valid, else each byte as the character of its value. -/
def text (b : List UInt8) : String :=
  match String.fromUTF8? ⟨b.toArray⟩ with
  | some s => s
  | none => String.ofList (b.map fun c => Char.ofNat c.toNat)

/-- The longest prefix of `cs` within `n` UTF-8 bytes. -/
def takeBytes : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: takeBytes (n - c.utf8Size) cs else []

/-- `s` within `n` UTF-8 bytes: unchanged when it fits, else its longest prefix of at most `n - 3`
bytes that ends on a character boundary, then `...`. -/
def capText (n : Nat) (s : String) : String :=
  if s.utf8ByteSize ≤ n then s else String.ofList (takeBytes (n - 3) s.toList) ++ "..."

/-- `s` before the last place `m` occurs in it (all of `s` when `m` does not occur). -/
def beforeLast (m s : String) : String :=
  let cs := s.toList
  match (List.range (cs.length + 1)).reverse.find? fun i => m.toList.isPrefixOf (cs.drop i) with
  | some i => String.ofList (cs.take i)
  | none => s

/-- A decline's detail text for the run. -/
def Detail.text (re : Search) (o : Obs) (d : Detail) : String :=
  let raw := match d.source with
    | .none => ""
    | .select s sel => ((sel.apply (o.stream s).bytes).map FvaRecheck.text).getD ""
    | .capture s pat => (re pat (o.stream s).bytes).getD ""
  let cut := (d.cutLast.map (beforeLast · raw)).getD raw
  (d.cap.map (capText · cut)).getD cut

/-- What a rule gives. -/
inductive Yield where
  | accept
  | reject
  | decline (detail : Detail)
  | crash
deriving Repr, DecidableEq, Inhabited

/-- A status rule: it matches an exit code it lists (an empty list = any code) when every test
holds. -/
structure Rule where
  exits : List Nat
  tests : List Test
  yields : Yield
deriving Repr, DecidableEq, Inhabited

/-- The status a matching rule gives. -/
def Rule.status (re : Search) (o : Obs) (r : Rule) : Status :=
  match r.yields with
  | .accept => .accept
  | .reject => .reject
  | .decline d => .decline (d.text re o)
  | .crash => .crash

/-- `r` matches the run that exited with `n`. -/
def Rule.Matches (re : Search) (o : Obs) (n : Nat) (r : Rule) : Prop :=
  (r.exits = [] ∨ n ∈ r.exits) ∧ ∀ t ∈ r.tests, t.Holds re o

/-- `s` is what `rules` give the run (`none`: the environment failed, no status). -/
def Classify (re : Search) (rules : List Rule) (o : Obs) (s : Option Status) : Prop :=
  match o.end with
  | .setup _ | .protocol _ => s = none
  | .timedOut => s = some .timeout
  | .exited n =>
    (128 < n ∧ s = some .crash) ∨
      (n ≤ 128 ∧
        ((∃ pre r post, rules = pre ++ r :: post ∧ (∀ q ∈ pre, ¬ q.Matches re o n) ∧
            r.Matches re o n ∧ s = some (r.status re o)) ∨
          ((∀ r ∈ rules, ¬ r.Matches re o n) ∧ s = some .crash)))

end FvaRecheck
