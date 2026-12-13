import FvaRecheck.Spec.Rules

/-! The status-rule evaluator (contract `docs/contracts/U38-recheck.md` C4): an exit code above
128 is a crash, else the first matching rule, none → crash; proven to give what `Classify`
specifies (`FvaRecheck.Proof.Rules`). Selections and cuts run in one pass each, as loops: a
kernel's output can hold millions of bytes on one line or hundreds of thousands of lines, where
the specification's readings (a recursion per line, a scan per position) stall or exhaust the
stack; each is proven equal to its specification. -/

namespace FvaRecheck

/-- `lines` as a loop. -/
def linesTR (b : List UInt8) : List (List UInt8) := go b [] []
where
  go : List UInt8 → List UInt8 → List (List UInt8) → List (List UInt8)
    | [], cur, acc => (cur.reverse :: acc).reverse
    | c :: rest, cur, acc =>
      if c = 10 then go rest [] (cur.reverse :: acc) else go rest (c :: cur) acc

/-- `k` plus the last `i ≤ l.length` with `m` a prefix of `l.drop i`, else `acc`: one pass. -/
def lastAt {α : Type} [BEq α] (m : List α) : List α → Nat → Option Nat → Option Nat
  | [], k, acc => if m.isPrefixOf [] then some k else acc
  | c :: t, k, acc => lastAt m t (k + 1) (if m.isPrefixOf (c :: t) then some k else acc)

/-- `afterLast` in one pass. -/
def afterLastTR (m l : List UInt8) : Option (List UInt8) :=
  (lastAt m l 0 none).map fun i => l.drop (i + m.length)

/-- `Select.apply` by `linesTR` + `afterLastTR`. -/
def Select.run : Select → List UInt8 → Option (List UInt8)
  | .whole, b => some b
  | .firstLine, b => (linesTR b).head?
  | .lastWith pre m, b => ((linesTR b).reverse.find? pre.isPrefixOf).map fun l =>
      (m.bind (afterLastTR · l)).getD (l.drop pre.length)

/-- `beforeLast` in one pass. -/
def beforeLastTR (m s : String) : String :=
  match lastAt m.toList s.toList 0 none with
  | some i => String.ofList (s.toList.take i)
  | none => s

/-- `Detail.text` by `Select.run` + `beforeLastTR`. -/
def Detail.render (re : Search) (o : Obs) (d : Detail) : String :=
  let raw := match d.source with
    | .none => ""
    | .select s sel => ((sel.run (o.stream s).bytes).map FvaRecheck.text).getD ""
    | .capture s pat => (re pat (o.stream s).bytes).getD ""
  let cut := (d.cutLast.map (beforeLastTR · raw)).getD raw
  (d.cap.map (capText · cut)).getD cut

/-- `Rule.status` by `Detail.render`. -/
def Rule.result (re : Search) (o : Obs) (r : Rule) : Status :=
  match r.yields with
  | .accept => .accept
  | .reject => .reject
  | .decline d => .decline (d.render re o)
  | .crash => .crash

/-- `r` is `pre`, one or more ASCII digits, then `suf`. -/
def isDigitsBetween (pre suf r : List UInt8) : Bool :=
  pre.isPrefixOf r &&
    let mid := r.drop pre.length
    suf.isSuffixOf mid &&
      let ds := mid.take (mid.length - suf.length)
      !ds.isEmpty && ds.all fun c => 48 ≤ c && c ≤ 57

/-- `t` holds of the run. -/
def Test.holds (re : Search) (o : Obs) : Test → Bool
  | .eq s sel lit => sel.run (o.stream s).bytes == some lit
  | .prefixAny s sel lits => match sel.run (o.stream s).bytes with
    | some r => lits.any (·.isPrefixOf r)
    | none => false
  | .digitsBetween s sel pre suf => match sel.run (o.stream s).bytes with
    | some r => isDigitsBetween pre suf r
    | none => false
  | .complete s => (o.stream s).complete
  | .regex s pat => (re pat (o.stream s).bytes).isSome

/-- `r` matches the run that exited with `n`. -/
def Rule.matches (re : Search) (o : Obs) (n : Nat) (r : Rule) : Bool :=
  (r.exits.isEmpty || r.exits.contains n) && r.tests.all (·.holds re o)

/-- The status `rules` give the run; `none` = the environment failed. -/
def classify (re : Search) (rules : List Rule) (o : Obs) : Option Status :=
  match o.end with
  | .setup _ | .protocol _ => none
  | .timedOut => some .timeout
  | .exited n =>
    if 128 < n then some .crash
    else some (((rules.find? (·.matches re o n)).map (·.result re o)).getD .crash)

end FvaRecheck
