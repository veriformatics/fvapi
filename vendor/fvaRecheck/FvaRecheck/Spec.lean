/-!
# Multi-kernel re-check: what a verdict means (reviewed once)

A tool hands one export to several proof checkers (kernels) and gets a status from each. A policy
(data each tool supplies) says which run lists pass; the canary check says the kernels refused
exports known to be false. Contract `docs/contracts/U38-recheck.md` C2 + C3. Names are plain
strings, so this file imports nothing.
-/

namespace FvaRecheck

/-- What a kernel said about an export. -/
inductive Status where
  /-- It checked every declaration and found no error. -/
  | accept
  /-- It found an error. -/
  | reject
  /-- It stopped without a decision (a resource limit, a feature it lacks), naming why. -/
  | decline (detail : String)
  /-- It ended in a way its status rules do not name. -/
  | crash
  /-- Its deadline passed first. -/
  | timeout
deriving Repr, DecidableEq, Inhabited

/-- One kernel run on the export. -/
structure Run where
  /-- Kernel id in the tool's profile. -/
  kernel : String
  /-- Implementation family (`"lean"` = Lean's own kernel and the ports of it). -/
  lineage : String
  /-- What it said. -/
  status : Status
deriving Repr, DecidableEq, Inhabited

/-- Which declines a policy admits. -/
inductive Declines where
  /-- Every decline. -/
  | allow
  /-- A decline whose detail is not blank. -/
  | named
  /-- None. -/
  | forbid
deriving Repr, DecidableEq, Inhabited

/-- An acceptance policy. -/
structure Policy where
  /-- Kernels that must accept. -/
  required : List String
  /-- When set, a kernel outside this lineage must accept. -/
  independentOf : Option String
  /-- Which declines pass. -/
  declines : Declines
deriving Repr, DecidableEq, Inhabited

/-- A status the policy admits: an accept, or a decline its rule allows. A reject, a crash and a
timeout never pass. -/
def Status.Admissible (d : Declines) : Status → Prop
  | .accept => True
  | .decline x => d = .allow ∨ (d = .named ∧ x.trimAscii.isEmpty = false)
  | .reject | .crash | .timeout => False

/-- Exactly one run per selected kernel, and no other run. -/
def Complete (selected : List String) (runs : List Run) : Prop :=
  selected ≠ [] ∧ selected.Nodup ∧ (∀ k ∈ selected, (runs.map (·.kernel)).count k = 1) ∧
    ∀ r ∈ runs, r.kernel ∈ selected

/-- The runs pass the policy. -/
def Pass (p : Policy) (selected : List String) (runs : List Run) : Prop :=
  Complete selected runs ∧ (∀ r ∈ runs, r.status.Admissible p.declines) ∧
    (∀ k ∈ p.required, ∃ r ∈ runs, r.kernel = k ∧ r.status = .accept) ∧
    ∀ l, p.independentOf = some l → ∃ r ∈ runs, r.lineage ≠ l ∧ r.status = .accept

/-- fva: a kernel outside Lean's family accepts; declines pass. -/
def Policy.fva : Policy := { required := [], independentOf := some "lean", declines := .allow }

/-- fvdep: its three kernels all accept. -/
def Policy.fvdep : Policy :=
  { required := ["leanchecker", "con-leche", "nanoda"], independentOf := none, declines := .forbid }

/-- fvapi: Lean's kernel and a kernel of another lineage accept; a decline must name its reason. -/
def Policy.fvapi : Policy :=
  { required := ["leanchecker"], independentOf := some "lean", declines := .named }

/-- One kernel run on a canary (an export known to be false). -/
structure CanaryRun where
  /-- Kernel id. -/
  kernel : String
  /-- Canary name. -/
  canary : String
  /-- What the kernel said. -/
  status : Status
deriving Repr, DecidableEq, Inhabited

/-- The canary check passes: each selected kernel ran exactly once on each known-false canary and
on nothing else, no run timed out (a timeout decides nothing), and each accept is a documented
defect of its kernel (`known`) that a reject of the same canary catches (another kernel's: each
pair runs once). -/
def Covered (selected bad : List String) (known : List (String × String))
    (runs : List CanaryRun) : Prop :=
  selected ≠ [] ∧ selected.Nodup ∧ bad ≠ [] ∧ bad.Nodup ∧
    (∀ k ∈ selected, ∀ n ∈ bad, (runs.filter fun c => c.kernel = k ∧ c.canary = n).length = 1) ∧
    (∀ c ∈ runs, c.kernel ∈ selected ∧ c.canary ∈ bad) ∧
    (∀ c ∈ runs, c.status ≠ .timeout) ∧
    ∀ c ∈ runs, c.status = .accept →
      (c.kernel, c.canary) ∈ known ∧ ∃ d ∈ runs, d.canary = c.canary ∧ d.status = .reject

end FvaRecheck
