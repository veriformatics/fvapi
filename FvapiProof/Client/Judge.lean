import FvapiProof.Policy
import FvapiSelf.Client

/-! P3's judgement: no cause iff its facts hold. -/
namespace FvapiProof.Client

open Fvapi.Verify Fvapi.Verify.Replay FvapiSpec.Client

/-! ## The causes, one behind the other -/

theorem forIn_adds {α : Type} {body : α → List String → Id (ForInStep (List String))}
    {adds : α → List String} (step : ∀ one now, body one now = pure (.yield (now ++ adds one))) :
    ∀ (items : List α) (now : List String),
      (forIn items now body : Id (List String)) = pure (now ++ items.flatMap adds)
  | [], now => by simp
  | one :: items, now => by
    rw [List.forIn_cons, step]
    change (forIn items (now ++ adds one) body : Id _) = _
    rw [forIn_adds step items, List.flatMap_cons, List.append_assoc]

/-- What one kernel's run adds. -/
def runCauses (run : KernelResult) : List String :=
  match run.status with
  | .reject => ["kernel_rejected"]
  | .crash => ["kernel_crashed"]
  | .timeout => ["kernel_timeout"]
  | .decline feature => if feature.trimAscii.isEmpty then ["unnamed_unsupported"] else []
  | .accept => []

/-- Do Lean's own kernel + another one say yes? -/
def twoAccept (runs : List KernelResult) : Bool :=
  runs.any (fun run => run.kernel == .leanchecker && accepted run) &&
    runs.any (fun run => run.kernel.lineage != .lean && accepted run)

/-- All that is found. -/
def causesOf (expected : List KernelId) (facts : Facts) (runs : List KernelResult) : List String :=
  facts.setupCauses ++ (if facts.snapshotOk then [] else ["challenge_mismatch"]) ++
    (if facts.exportsOk then [] else ["export_failed"]) ++ facts.comparatorCause.toList ++
    (if complete expected runs then [] else ["kernel_missing"]) ++ runs.flatMap runCauses ++
    (if twoAccept runs then [] else ["insufficient_independent_kernels"])

theorem judge_causes (expected : List KernelId) (facts : Facts) (runs : List KernelResult) :
    judge expected facts runs = ((causesOf expected facts runs).eraseDups,
      if (causesOf expected facts runs).isEmpty && verdict runs == .pass then .pass
      else .fail) := by
  obtain ⟨setup, snapshot, exports, compared⟩ := facts
  unfold judge
  have loop : ∀ body : KernelResult → List String → Id (ForInStep (List String)),
      (∀ one now, body one now = pure (.yield (now ++ runCauses one))) → ∀ now,
        (forIn runs now body : Id (List String)) = pure (now ++ runs.flatMap runCauses) :=
    fun body step now => forIn_adds step runs now
  cases whole : complete expected runs <;> cases two : twoAccept runs <;>
    rw [twoAccept] at two <;>
    cases snapshot <;> cases exports <;> cases compared <;>
    simp only [Id.run, causesOf, whole, two, twoAccept, ↓reduceIte, Bool.false_eq_true,
      Option.toList, List.append_nil] <;>
    · rw [loop _ (by
        intro one now
        rw [runCauses]
        cases one.status with
        | decline feature => cases blank : feature.trimAscii.isEmpty <;> simp [blank]
        | _ => simp), pure_bind]
      change ((_ : List String), (_ : Verdict)) = _
      simp [List.append_assoc]

/-! ## None of them -/

theorem complete_once {expected : List KernelId} {runs : List KernelResult} :
    complete expected runs = true ↔ (runs.map (·.kernel)).Nodup ∧
      ∀ kernel, kernel ∈ runs.map (·.kernel) ↔ kernel ∈ expected := by
  simp only [complete, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨⟨once, there⟩, named⟩
    exact ⟨once, fun kernel => ⟨fun ⟨run, inside, same⟩ => same ▸ named run inside,
      there kernel⟩⟩
  · rintro ⟨once, same⟩
    exact ⟨⟨once, fun kernel inside => (same kernel).mpr inside⟩,
      fun run inside => (same run.kernel).mp ⟨run, inside, rfl⟩⟩

theorem runCauses_none {run : KernelResult} :
    runCauses run = [] ↔ run.status.admissible = true := by
  rw [runCauses, KernelStatus.admissible.eq_def]
  cases run.status with
  | decline feature => cases blank : feature.trimAscii.isEmpty <;> simp [blank]
  | _ => simp

theorem runs_pass {runs : List KernelResult} :
    runs.flatMap runCauses = [] ∧ twoAccept runs = true ↔ FvapiSpec.Policy.Pass runs := by
  rw [← FvapiProof.Policy.policy_exact, verdict, List.flatMap_eq_nil_iff]
  simp only [runCauses_none, twoAccept, ← List.all_eq_true]
  cases (runs.any fun run => run.kernel == .leanchecker && accepted run) <;>
    cases (runs.any fun run => run.kernel.lineage != .lean && accepted run) <;>
      cases (runs.all fun run => run.status.admissible) <;> simp

theorem causes_none {expected : List KernelId} {facts : Facts} {runs : List KernelResult} :
    causesOf expected facts runs = [] ↔ Amounts expected facts runs := by
  have only : ∀ {b : Bool} {word : String}, (if b then [] else [word]) = [] ↔ b = true := by
    intro b word
    cases b <;> simp
  rw [causesOf]
  simp only [List.append_eq_nil_iff, only, Option.toList_eq_nil_iff, complete_once]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨setup, snapshot⟩, exports⟩, comparator⟩, once⟩, runs_⟩, two⟩
    exact ⟨setup, snapshot, exports, comparator, once, runs_pass.mp ⟨runs_, two⟩⟩
  · intro amounts
    obtain ⟨runs_, two⟩ := runs_pass.mpr amounts.policy
    exact ⟨⟨⟨⟨⟨⟨amounts.setup, amounts.snapshot⟩, amounts.exports⟩, amounts.comparator⟩,
      amounts.once⟩, runs_⟩, two⟩

theorem eraseDups_none {items : List String} : items.eraseDups = [] ↔ items = [] := by
  constructor
  · intro none_
    cases items with
    | nil => rfl
    | cons one rest =>
      have := List.mem_eraseDups.mpr (List.mem_cons_self (a := one) (l := rest))
      rw [none_] at this
      cases this
  · rintro rfl
    rfl

theorem judges : FvapiSelf.Client.Judges := by
  intro expected facts runs
  rw [judge_causes]
  refine ⟨eraseDups_none.trans causes_none, ?_⟩
  dsimp only
  constructor
  · intro pass
    split at pass
    · rename_i both
      exact causes_none.mp (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp both).1)
    · cases pass
  · intro amounts
    have fine : verdict runs = .pass := (FvapiProof.Policy.policy_exact runs).mpr amounts.policy
    rw [causes_none.mpr amounts, fine]
    rfl

end FvapiProof.Client
