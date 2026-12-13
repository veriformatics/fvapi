import FvaRecheck.Spec

/-! C2 bridges: each tool's own acceptance formula, transcribed from its pinned source apart from
the package's presets, against the preset. (a) fva's D122 formula; (b) fvapi 2b5a9525a8c6
(`FvapiSpec/Policy.lean` `Pass` over `Fvapi/Verify/Policy.lean`'s vocabulary); (c) fvdep
a69c26c77fd7 (`tool/FvdepCore/Evidence.lean` `kernelWalk`, `kernelReason`). Kernel ids: fvdep's
`lean` = `leanchecker`. -/

namespace FvaRecheck.Bridge

/-- (a) fva: complete, no reject, crash or timeout, and an accept outside Lean's lineage. -/
theorem fva_iff (sel : List String) (runs : List Run) :
    Pass .fva sel runs ↔ Complete sel runs ∧
      (∀ r ∈ runs, r.status ≠ .reject ∧ r.status ≠ .crash ∧ r.status ≠ .timeout) ∧
      ∃ r ∈ runs, r.status = .accept ∧ r.lineage ≠ "lean" := by
  have adm : ∀ s : Status, s.Admissible .allow ↔ s ≠ .reject ∧ s ≠ .crash ∧ s ≠ .timeout := by
    intro s; cases s <;> simp [Status.Admissible]
  simp only [Pass, Policy.fva, adm, List.not_mem_nil, false_implies, implies_true, true_and,
    Option.some.injEq, forall_eq']
  constructor
  · rintro ⟨hc, ha, r, hr, hl, hs⟩
    exact ⟨hc, ha, r, hr, hs, hl⟩
  · rintro ⟨hc, ha, r, hr, hs, hl⟩
    exact ⟨hc, ha, r, hr, hl, hs⟩

namespace Fvapi

/-- fvapi's kernels (`Fvapi/Verify/Policy.lean` `KernelId`). -/
inductive KernelId where
  | leanchecker
  | leancheckerParanoid
  | lean4lean
  | nanoda
  | conLeche
  | conRon
deriving DecidableEq, Repr

/-- fvapi's `Lineage`. -/
inductive Lineage where
  | lean
  | nanoda
  | con
deriving DecidableEq, Repr

/-- fvapi's `KernelId.lineage`. -/
def KernelId.lineage : KernelId → Lineage
  | .leanchecker | .leancheckerParanoid | .lean4lean => .lean
  | .nanoda => .nanoda
  | .conLeche | .conRon => .con

/-- fvapi's `KernelId.name`. -/
def KernelId.name : KernelId → String
  | .leanchecker => "leanchecker"
  | .leancheckerParanoid => "leanchecker-paranoid"
  | .lean4lean => "lean4lean"
  | .nanoda => "nanoda"
  | .conLeche => "con-leche"
  | .conRon => "con-ron"

/-- fvapi's `KernelStatus`. -/
inductive KernelStatus where
  | accept
  | reject
  | decline (feature : String)
  | crash
  | timeout
deriving DecidableEq, Repr

/-- fvapi's `KernelResult`. -/
structure KernelResult where
  kernel : KernelId
  status : KernelStatus
deriving DecidableEq, Repr

/-- fvapi's `FvapiSpec.Policy.Independent`. -/
def Independent : KernelId → Prop
  | .nanoda | .conLeche | .conRon => True
  | .leanchecker | .leancheckerParanoid | .lean4lean => False

/-- fvapi's `FvapiSpec.Policy.Pass`. -/
def Pass (rs : List KernelResult) : Prop :=
  (∃ r ∈ rs, r.kernel = .leanchecker ∧ r.status = .accept) ∧
  (∃ r ∈ rs, Independent r.kernel ∧ r.status = .accept) ∧
  (∀ r ∈ rs, r.status ≠ .reject ∧ r.status ≠ .crash ∧ r.status ≠ .timeout ∧
    ∀ feature, r.status = .decline feature → feature.trimAscii.isEmpty = false)

/-- A lineage as the package spells it. -/
def Lineage.name : Lineage → String
  | .lean => "lean"
  | .nanoda => "nanoda"
  | .con => "con"

/-- A status as the package's. -/
def KernelStatus.toStatus : KernelStatus → Status
  | .accept => .accept
  | .reject => .reject
  | .decline f => .decline f
  | .crash => .crash
  | .timeout => .timeout

/-- An fvapi result as a package run: fvapi's kernel name, its fvapi lineage, the same status (the
contract's premises: every kernel one of fvapi's six names, its lineage fvapi's). -/
def KernelResult.toRun (r : KernelResult) : Run :=
  { kernel := r.kernel.name, lineage := r.kernel.lineage.name, status := r.status.toStatus }

theorem name_leanchecker (k : KernelId) : k.name = "leanchecker" ↔ k = .leanchecker := by
  cases k <;> simp [KernelId.name]

theorem lineage_ne_lean (k : KernelId) : k.lineage.name ≠ "lean" ↔ Independent k := by
  cases k <;> simp [KernelId.lineage, Lineage.name, Independent]

theorem toStatus_accept (s : KernelStatus) : s.toStatus = .accept ↔ s = .accept := by
  cases s <;> simp [KernelStatus.toStatus]

theorem admissible_named (s : KernelStatus) :
    s.toStatus.Admissible .named ↔ s ≠ .reject ∧ s ≠ .crash ∧ s ≠ .timeout ∧
      ∀ feature, s = .decline feature → feature.trimAscii.isEmpty = false := by
  cases s <;> simp [KernelStatus.toStatus, Status.Admissible]

/-- (b) For a complete run set, fvapi's preset passes exactly when fvapi's own `Pass` does. -/
theorem pass_iff (sel : List String) (rs : List KernelResult)
    (h : Complete sel (rs.map (·.toRun))) :
    FvaRecheck.Pass .fvapi sel (rs.map (·.toRun)) ↔ Pass rs := by
  unfold FvaRecheck.Pass Pass
  simp only [Policy.fvapi]
  constructor
  · rintro ⟨-, hadm, hreq, hind⟩
    refine ⟨?_, ?_, fun x hx => (admissible_named _).1 (hadm _ (List.mem_map_of_mem hx))⟩
    · obtain ⟨r, hr, hk, hs⟩ := hreq "leanchecker" (List.mem_singleton_self _)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact ⟨x, hx, (name_leanchecker _).1 hk, (toStatus_accept _).1 hs⟩
    · obtain ⟨r, hr, hl, hs⟩ := hind "lean" rfl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact ⟨x, hx, (lineage_ne_lean _).1 hl, (toStatus_accept _).1 hs⟩
  · rintro ⟨⟨x, hx, hk, hs⟩, ⟨y, hy, hi, hs'⟩, hall⟩
    refine ⟨h, fun r hr => ?_, fun k hk' => ?_, fun l hl => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
      exact (admissible_named _).2 (hall z hz)
    · rw [List.mem_singleton] at hk'
      subst hk'
      exact ⟨x.toRun, List.mem_map_of_mem hx, (name_leanchecker _).2 hk, (toStatus_accept _).2 hs⟩
    · cases hl
      exact ⟨y.toRun, List.mem_map_of_mem hy, (lineage_ne_lean _).2 hi, (toStatus_accept _).2 hs'⟩

end Fvapi

namespace Fvdep

/-- fvdep's three kernels (`Kernel`), by the package's ids. -/
def ids : List String := ["leanchecker", "con-leche", "nanoda"]

/-- (c) For a selection of fvdep's three kernels in any order, fvdep's preset passes exactly when
each runs once and every run accepts. -/
theorem pass_iff (sel : List String) (runs : List Run) (hsel : sel.Perm ids) :
    FvaRecheck.Pass .fvdep sel runs ↔ Complete sel runs ∧ ∀ r ∈ runs, r.status = .accept := by
  have adm : ∀ s : Status, s.Admissible .forbid ↔ s = .accept := by
    intro s; cases s <;> simp [Status.Admissible]
  simp only [FvaRecheck.Pass, Policy.fvdep, adm, reduceCtorEq, false_implies, implies_true,
    and_true]
  constructor
  · rintro ⟨hc, ha, -⟩
    exact ⟨hc, ha⟩
  · rintro ⟨hc, ha⟩
    refine ⟨hc, ha, fun k hk => ?_⟩
    have hks : k ∈ sel := hsel.mem_iff.2 hk
    have hcount := hc.2.2.1 k hks
    have : k ∈ runs.map (·.kernel) := List.count_pos_iff.1 (by omega)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 this
    exact ⟨r, hr, rfl, ha r hr⟩

/-- fvdep's kernel status (`FvdepCore.Evidence.KernelStatus`): a timeout carries its seconds. -/
inductive KernelStatus where
  | accept
  | reject
  | crash
  | timeout (s : Nat)
  | decline (d : String)
deriving DecidableEq, Repr

/-- fvdep's `kernelReason` up to its text: `none` for an accept alone. -/
def reason : KernelStatus → Option String
  | .accept => none
  | .reject => some "kernel_reject"
  | .crash => some "kernel_crash"
  | .timeout _ => some "kernel_timeout"
  | .decline _ => some "kernel_decline"

/-- fvdep's `Walk` (reasons kept as their codes). -/
inductive Walk where
  | passed
  | failed (reasons : List String)
deriving DecidableEq, Repr

/-- fvdep's `kernelWalk` on three single statuses (its `One` projection + its conflict and
missing branches stay in fvdep). -/
def kernelWalk (a b c : KernelStatus) : Walk :=
  let seen := [reason a, reason b, reason c].filterMap id
  if seen.isEmpty then .passed else .failed seen

/-- A status as the package's. -/
def KernelStatus.toStatus : KernelStatus → Status
  | .accept => .accept
  | .reject => .reject
  | .crash => .crash
  | .timeout _ => .timeout
  | .decline d => .decline d

theorem reason_none (s : KernelStatus) : reason s = none ↔ s = .accept := by
  cases s <;> simp [reason]

theorem toStatus_accept (s : KernelStatus) : s.toStatus = .accept ↔ s = .accept := by
  cases s <;> simp [KernelStatus.toStatus]

/-- fvdep's three statuses as package runs (lineages: Lean, con, nanoda). -/
def runsOf (a b c : KernelStatus) : List Run :=
  [⟨"leanchecker", "lean", a.toStatus⟩, ⟨"con-leche", "con", b.toStatus⟩,
    ⟨"nanoda", "nanoda", c.toStatus⟩]

/-- (c) fvdep's walk over its three statuses passes exactly when the preset passes their runs,
whatever order the selection lists the kernels in. -/
theorem walk_iff (sel : List String) (hsel : sel.Perm ids) (a b c : KernelStatus) :
    kernelWalk a b c = .passed ↔ FvaRecheck.Pass .fvdep sel (runsOf a b c) := by
  have hcomp : Complete sel (runsOf a b c) := by
    refine ⟨?_, hsel.nodup_iff.2 (by decide), fun k hk => ?_, fun r hr => ?_⟩
    · intro h
      subst h
      exact absurd hsel.length_eq (by decide)
    · have := hsel.mem_iff.1 hk
      simp only [ids, List.mem_cons, List.mem_nil_iff, or_false] at this
      rcases this with rfl | rfl | rfl <;>
        (simp only [runsOf, List.map_cons, List.map_nil]; decide)
    · simp only [runsOf, List.mem_cons, List.mem_nil_iff, or_false] at hr
      apply hsel.mem_iff.2
      rcases hr with rfl | rfl | rfl <;> (simp only [ids]; decide)
  rw [pass_iff sel _ hsel, and_iff_right hcomp]
  simp only [kernelWalk, runsOf, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, toStatus_accept]
  cases a <;> cases b <;> cases c <;> simp [reason]

end Fvdep

end FvaRecheck.Bridge
