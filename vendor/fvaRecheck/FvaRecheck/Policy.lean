import FvaRecheck.Spec

/-! The verdict evaluators (contract `docs/contracts/U38-recheck.md` C2 + C3): `Policy.eval`
decides `Pass` and `covered` decides `Covered`, each written apart from its specification and
proven equal to it (`FvaRecheck.Proof.Policy`). -/

namespace FvaRecheck

/-- `Status.Admissible`, decided. -/
def Status.admissible (d : Declines) : Status → Bool
  | .accept => true
  | .decline x => d == .allow || (d == .named && !x.trimAscii.isEmpty)
  | .reject | .crash | .timeout => false

/-- Exactly one run per selected kernel, and no other run. -/
def complete (sel : List String) (runs : List Run) : Bool :=
  !sel.isEmpty && decide sel.Nodup &&
    sel.all (fun k => (runs.map (·.kernel)).count k == 1) && runs.all (sel.contains ·.kernel)

/-- A kernel of a lineage other than `l` accepted. -/
def acceptedOutside (l : String) (runs : List Run) : Bool :=
  runs.any fun r => r.lineage != l && r.status == .accept

/-- `Pass`, decided. -/
def Policy.eval (p : Policy) (sel : List String) (runs : List Run) : Bool :=
  complete sel runs && runs.all (·.status.admissible p.declines) &&
    p.required.all (fun k => runs.any fun r => r.kernel == k && r.status == .accept) &&
    (p.independentOf.map (acceptedOutside · runs)).getD true

/-- Each selected kernel ran exactly once on each bad canary. -/
def oncePerPair (sel bad : List String) (runs : List CanaryRun) : Bool :=
  sel.all fun k => bad.all fun n =>
    (runs.filter fun c => decide (c.kernel = k ∧ c.canary = n)).length == 1

/-- A canary run's accept, if any, is a known defect of its kernel that a reject of the same
canary catches. -/
def acceptCaught (known : List (String × String)) (runs : List CanaryRun) (c : CanaryRun) :
    Bool :=
  c.status != .accept ||
    known.contains (c.kernel, c.canary) &&
      runs.any fun d => d.canary == c.canary && d.status == .reject

/-- `Covered`, decided. -/
def covered (sel bad : List String) (known : List (String × String)) (runs : List CanaryRun) :
    Bool :=
  !sel.isEmpty && decide sel.Nodup && !bad.isEmpty && decide bad.Nodup &&
    oncePerPair sel bad runs &&
    runs.all (fun c => sel.contains c.kernel && bad.contains c.canary) &&
    runs.all (·.status != .timeout) && runs.all (acceptCaught known runs)

end FvaRecheck
