import FvapiProof.Client.Reading

/-! No cause iff nothing has changed + the checkers' words amount to a yes (contract U9 D6, D9). -/
namespace FvapiProof.Client

open Fvapi.Verify
open Fvapi.Client FvapiSpec.Client

/-! ## The comparator -/

theorem accepts_iff {ran : Ran} :
    Replay.comparatorCause ran.exit ran.late ran.stderr = none ↔ Accepts ran := by
  obtain ⟨exit, late, stderr⟩ := ran
  rw [Replay.comparatorCause, Accepts]
  dsimp only
  split
  · rename_i fine
    simpa [and_comm] using fine
  · rename_i bad
    refine ⟨fun none_ => ?_, fun ⟨zero, early⟩ => absurd (by rw [zero, early]; rfl) bad⟩
    split at none_
    · cases none_
    · split at none_
      · cases none_
      · split at none_ <;> cases none_

theorem forbidden_iff {ran : Ran} :
    Replay.comparatorCause ran.exit ran.late ran.stderr = some "forbidden_axiom" ↔
      Refuses ran := by
  obtain ⟨exit, late, stderr⟩ := ran
  rw [Replay.comparatorCause, Refuses]
  dsimp only
  cases exit with
  | none => cases late <;> simp
  | some code =>
    cases late with
    | true => simp
    | false =>
      by_cases zero : code = 0
      · subst zero
        simp
      · by_cases big : 128 ≤ code
        · simp [zero, big]
          omega
        · have small : ¬ (128 ≤ code) := big
          simp [zero, big, Read.hasPlaceholder]
          split <;> simp_all <;> omega

theorem canary_iff {ran : Ran} : canaryCause ran = none ↔ Refuses ran := by
  rw [← forbidden_iff, canaryCause]
  split
  · rename_i same
    simp [same]
  · rename_i same
    simp [same]
  · rename_i other same
    simp only [reduceCtorEq, same, false_iff, Option.some.injEq]
    exact fun bad => other bad

/-! ## Every attempt is read -/

/-- None is lost + none has a cause of its own iff each is read as the run in its place. -/
theorem all_read {α β γ : Type} {f : α → Option (β × Option γ)} : ∀ {items : List α},
    ((items.filter fun one => (f one).isNone) = [] ∧ (items.filterMap f).filterMap (·.2) = []) ↔
      items.length = ((items.filterMap f).map (·.1)).length ∧
        ∀ pair ∈ items.zip ((items.filterMap f).map (·.1)), f pair.1 = some (pair.2, none)
  | [] => by simp
  | one :: items => by
    cases same : f one with
    | none =>
      constructor
      · intro bad
        rw [List.filter_cons, same] at bad
        cases bad.1
      · intro bad
        have := bad.1
        rw [List.filterMap_cons_none same, List.length_map, List.length_cons] at this
        have := List.length_filterMap_le f items
        omega
    | some read =>
      obtain ⟨run, cause⟩ := read
      rw [List.filterMap_cons_some same, List.filter_cons, same, List.map_cons, List.zip_cons_cons,
        List.length_cons, List.length_cons, Nat.add_right_cancel_iff, List.forall_mem_cons, same]
      have rest := all_read (f := f) (items := items)
      cases cause with
      | none =>
        rw [List.filterMap_cons_none rfl]
        constructor
        · intro both
          exact ⟨(rest.mp both).1, rfl, (rest.mp both).2⟩
        · rintro ⟨length, -, others⟩
          exact rest.mpr ⟨length, others⟩
      | some cause =>
        exact ⟨fun bad => absurd bad.2 (by simp), fun bad => absurd bad.2.1 (by simp)⟩

/-- The kernels' names, once each attempt is read. -/
theorem read_names {profile : Profile} (once : (profile.kernels.map (·.id)).Nodup) :
    ∀ {items : List FvaRecheck.Attempt},
      (∀ one ∈ items, ∃ run cause, reading profile one = some (run, cause)) →
        (((items.filterMap (reading profile)).map (·.1)).map (·.kernel)).map KernelId.name =
          items.map (·.kernel)
  | [], _ => rfl
  | one :: items, all => by
    obtain ⟨run, cause, same⟩ := all one List.mem_cons_self
    obtain ⟨spec, _, _, named, _, id, _⟩ := (reading_run once).mp same
    rw [List.filterMap_cons_some same, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      read_names once fun other inside => all other (List.mem_cons_of_mem _ inside), ← named, id]

/-- Lists of kernels are the same, but for the order, iff their names are. -/
theorem names_perm {some_ : List KernelId} {all : List KernelId} (once : all.Nodup) :
    (some_.map KernelId.name).Perm (all.map KernelId.name) ↔ some_.Perm all := by
  refine ⟨fun same => ?_, fun same => same.map _⟩
  have apart : ∀ {list : List KernelId}, list.Nodup ↔ (list.map KernelId.name).Nodup := by
    intro list
    rw [List.Nodup, List.Nodup, List.pairwise_map]
    exact ⟨fun h => h.imp fun ne bad => ne (name_injective bad),
      fun h => h.imp fun {_ _} ne bad => ne (congrArg KernelId.name bad)⟩
  have once' : some_.Nodup := apart.mpr (same.nodup_iff.mpr (apart.mp once))
  refine (List.perm_ext_iff_of_nodup once' once).mpr fun kernel => ?_
  have inside : ∀ {list : List KernelId}, kernel ∈ list ↔ kernel.name ∈ list.map KernelId.name := by
    intro list
    rw [List.mem_map]
    exact ⟨fun h => ⟨kernel, h, rfl⟩, fun ⟨other, h, named⟩ => name_injective named ▸ h⟩
  rw [inside, inside]
  exact same.mem_iff

theorem names_of (profile : Profile) :
    profile.kernels.map (·.id.name) = (profile.kernels.map (·.id)).map KernelId.name := by
  rw [List.map_map]
  rfl

theorem complete_perm {expected : List KernelId} (once : expected.Nodup)
    {runs : List KernelResult} :
    Replay.complete expected runs = true ↔ (runs.map (·.kernel)).Perm expected := by
  rw [complete_once]
  exact ⟨fun ⟨once', same⟩ => (List.perm_ext_iff_of_nodup once' once).mpr same,
    fun same => ⟨same.nodup_iff.mpr once, fun _ => same.mem_iff⟩⟩

/-! ## The false theorem -/

theorem refute_iff {profile : Profile} (once : (profile.kernels.map (·.id)).Nodup)
    {attempts : List FvaRecheck.Attempt} : canaryCauses profile attempts = [] ↔
      Refute profile (attempts.filter (·.phase ≠ .proof)) := by
  rw [canaryCauses, Refute, names_of]
  generalize attempts.filter (·.phase ≠ .proof) = items
  have only : ∀ {b : Bool} {word : String}, (if b then [word] else []) = [] ↔ b = false := by
    intro b word
    cases b <;> simp
  have none_ : ∀ {b : Bool} {word : String}, (if b then [] else [word]) = [] ↔ b = true := by
    intro b word
    cases b <;> simp
  rw [List.append_eq_nil_iff, List.append_eq_nil_iff, only, only, none_, Bool.and_eq_true,
    List.all_eq_true, complete_perm once, ← names_perm once]
  constructor
  · rintro ⟨⟨⟨all, same⟩, yes⟩, late⟩
    have read : ∀ one ∈ items, ∃ run cause, reading profile one = some (run, cause) :=
      fun one inside => by
        obtain ⟨⟨run, cause⟩, there⟩ := Option.isSome_iff_exists.mp (all one inside)
        exact ⟨run, cause, there⟩
    have named := read_names once read
    refine ⟨named ▸ same, fun one inside => (reading_refutes once).mp ?_⟩
    obtain ⟨run, cause, there⟩ := read one inside
    have member : run ∈ (items.filterMap (reading profile)).map (·.1) :=
      List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨one, inside, there⟩, rfl⟩
    refine ⟨run, cause, there, fun bad => ?_, fun bad => ?_⟩
    · exact absurd (List.any_eq_false.mp yes run member) (by simp [Fvapi.Verify.accepted, bad])
    · exact absurd (List.any_eq_false.mp late run member) (by simp [bad])
  · rintro ⟨same, no⟩
    have read : ∀ one ∈ items, ∃ run cause, reading profile one = some (run, cause) ∧
        run.status ≠ .accept ∧ run.status ≠ .timeout :=
      fun one inside => (reading_refutes once).mpr (no one inside)
    have named := read_names once fun one inside =>
      let ⟨run, cause, there, _⟩ := read one inside
      ⟨run, cause, there⟩
    have each : ∀ run ∈ (items.filterMap (reading profile)).map (·.1),
        run.status ≠ .accept ∧ run.status ≠ .timeout := by
      intro run member
      obtain ⟨⟨_, cause⟩, read_, rfl⟩ := List.mem_map.mp member
      obtain ⟨one, inside, there⟩ := List.mem_filterMap.mp read_
      obtain ⟨run', cause', there', fine⟩ := read one inside
      cases there.symm.trans there'
      exact fine
    refine ⟨⟨⟨fun one inside => ?_, named ▸ same⟩, List.any_eq_false.mpr fun run member => ?_⟩,
      List.any_eq_false.mpr fun run member => ?_⟩
    · obtain ⟨run, cause, there, _⟩ := read one inside
      rw [there]
      rfl
    · simpa [Fvapi.Verify.accepted] using (each run member).1
    · simpa using (each run member).2

/-! ## The export -/

/-- Under the policy the program loses no run + finds no cause of its own iff the runs say what it
tells. -/
theorem tell_iff {profile : Profile} (once : (profile.kernels.map (·.id)).Nodup)
    {attempts : List FvaRecheck.Attempt}
    (fine : ∀ run ∈ (attempts.filterMap (reading profile)).map (·.1),
      run.status.admissible = true) :
    ((attempts.filter fun one => (reading profile one).isNone) = [] ∧
        (attempts.filterMap (reading profile)).filterMap (·.2) = []) ↔
      Tell profile attempts ((attempts.filterMap (reading profile)).map (·.1)) := by
  rw [all_read, Tell]
  refine and_congr_right fun _ => forall_congr' fun pair => forall_congr' fun inside => ?_
  exact reading_says once (fine _ (List.of_mem_zip inside).2)

/-! ## The package's policy -/

theorem count_one : ∀ {names : List String} {name : String}, names.Nodup → name ∈ names →
    names.count name = 1
  | first :: rest, name, once, inside => by
    obtain ⟨apart, once⟩ := List.nodup_cons.mp once
    rw [List.count_cons]
    rcases List.mem_cons.mp inside with rfl | inside
    · rw [List.count_eq_zero.mpr apart]
      simp
    · have other : first ≠ name := fun bad => apart (bad ▸ inside)
      rw [count_one once inside]
      simp [other]

/-- One run of each kernel that passes P1 passes the vendored evaluator. -/
theorem policy_agrees {profile : Profile}
    (rule : FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)))
    {runs : List KernelResult} (each : (runs.map (·.kernel)).Perm (profile.kernels.map (·.id)))
    (pass : FvapiSpec.Policy.Pass runs) : Recheck.policyPass profile runs = true := by
  obtain ⟨once, default_, -⟩ := rule
  have same := (names_perm once).mpr each
  have once' : ((profile.kernels.map (·.id)).map KernelId.name).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact once.imp fun ne bad => ne (name_injective bad)
  rw [Recheck.policyPass, FvaRecheck.Policy.eval_iff, names_of]
  obtain ⟨⟨lean, there, kernel, yes⟩, ⟨other, there', apart, yes'⟩, fine⟩ := pass
  refine ⟨⟨fun empty => ?_, once', fun name inside => ?_, fun run inside => ?_⟩,
    fun run inside => ?_, fun name inside => ?_, fun lineage same => ?_⟩
  · rw [List.map_eq_nil_iff.mp empty] at default_
    cases default_
  · rw [List.map_map]
    have again : runs.map ((fun one : FvaRecheck.Run => one.kernel) ∘ fun r => {
        kernel := r.kernel.name
        lineage := Recheck.lineageName r.kernel.lineage
        status := Recheck.toStatus r.status }) = (runs.map (·.kernel)).map KernelId.name := by
      rw [List.map_map]
      rfl
    rw [again]
    exact count_one (same.nodup_iff.mpr once') (same.mem_iff.mpr inside)
  · obtain ⟨one, member, rfl⟩ := List.mem_map.mp inside
    exact same.mem_iff.mp (List.mem_map_of_mem (List.mem_map_of_mem member))
  · obtain ⟨one, member, rfl⟩ := List.mem_map.mp inside
    obtain ⟨reject, crash, timeout, named⟩ := fine one member
    cases status : one.status with
    | accept => simp [Recheck.toStatus, FvaRecheck.Status.Admissible]
    | reject => exact absurd status reject
    | crash => exact absurd status crash
    | timeout => exact absurd status timeout
    | decline feature =>
      simp [Recheck.toStatus, FvaRecheck.Status.Admissible, FvaRecheck.Policy.fvapi,
        named feature status]
  · cases List.mem_singleton.mp inside
    exact ⟨_, List.mem_map_of_mem there, by rw [kernel]; rfl, by rw [yes]; rfl⟩
  · cases Option.some.inj same
    refine ⟨_, List.mem_map_of_mem there', ?_, by rw [yes']; rfl⟩
    cases kernel : other.kernel with
    | nanoda | conLeche | conRon => simp [KernelId.lineage, Recheck.lineageName]
    | leanchecker | leancheckerParanoid | lean4lean =>
      rw [kernel] at apart
      exact (show False from apart).elim

/-! ## All of it -/

/-- The attempts on the export. -/
def proofsOf (checks : Checks) : List FvaRecheck.Attempt :=
  (attemptsOf checks.kernels).filter (·.phase = .proof)

/-- The kernels' runs on it, as the program reads them. -/
def runsOf (profile : Profile) (checks : Checks) : List KernelResult :=
  ((proofsOf checks).filterMap (reading profile)).map (·.1)

/-- What the program judges by. -/
def factsOf (profile : Profile) (checks : Checks) (unchanged : Bool) : Replay.Facts where
  setupCauses := (phaseCauses profile checks.kernels).1 ++
    (if ((proofsOf checks).filter fun one => (reading profile one).isNone).isEmpty then []
      else ["kernel_missing"]) ++
    ((proofsOf checks).filterMap (reading profile)).filterMap (·.2) ++
    (canaryCause checks.canary).toList
  exportsOk := unchanged
  comparatorCause := Replay.comparatorCause checks.comparator.exit checks.comparator.late
    checks.comparator.stderr

/-- What comes of a judgement that the package's policy is held against. -/
def settled (agreed : Bool) (judged : List String × Verdict) : List String :=
  let causes := if agreed then judged.1 else (judged.1 ++ ["profile_mismatch"]).eraseDups
  if causes.isEmpty && judged.2 != .pass then ["kernel_missing"] else causes

theorem settled_none {agreed : Bool} {judged : List String × Verdict} :
    settled agreed judged = [] ↔ agreed = true ∧ judged.1 = [] ∧ judged.2 = .pass := by
  obtain ⟨causes, verdict⟩ := judged
  rw [settled]
  cases agreed with
  | false =>
    have some_ : (causes ++ ["profile_mismatch"]).eraseDups ≠ [] := fun bad => by
      simpa using eraseDups_none.mp bad
    simp [some_]
  | true => cases causes <;> cases verdict <;> simp

theorem weigh_settled (profile : Profile) (checks : Checks) (unchanged : Bool) :
    (weigh profile checks unchanged).1 = settled
      ((Replay.complete (profile.kernels.map (·.id)) (runsOf profile checks) &&
        Fvapi.Verify.verdict (runsOf profile checks) == .pass) ==
          Recheck.policyPass profile (runsOf profile checks))
      (Replay.judge (profile.kernels.map (·.id)) (factsOf profile checks unchanged)
        (runsOf profile checks)) := rfl

theorem weigh_amounts {profile : Profile} (checks : Checks) (unchanged : Bool)
    (rule : FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id))) :
    (weigh profile checks unchanged).1 = [] ↔ Amounts (profile.kernels.map (·.id))
      (factsOf profile checks unchanged) (runsOf profile checks) := by
  obtain ⟨causes, verdict⟩ := judges (profile.kernels.map (·.id)) (factsOf profile checks unchanged)
    (runsOf profile checks)
  rw [weigh_settled, settled_none, causes, verdict]
  refine ⟨fun all => all.2.1, fun amounts => ⟨?_, amounts, amounts⟩⟩
  have whole := complete_once.mpr amounts.once
  rw [policy_agrees rule ((complete_perm rule.1).mp whole) amounts.policy, whole,
    (FvapiProof.Policy.policy_exact _).mpr amounts.policy]
  rfl

theorem weighs : FvapiSelf.Client.Weighs := by
  intro profile checks unchanged rule
  change _ ↔ unchanged = true ∧ Convinces profile checks (runsOf profile checks)
  rw [weigh_amounts checks unchanged rule]
  have empty : ∀ {α : Type} {items : List α} {word : String},
      (if items.isEmpty then [] else [word]) = [] ↔ items = [] := by
    intro α items word
    cases items <;> simp
  constructor
  · rintro ⟨setup, -, exports, comparator, once, policy⟩
    simp only [factsOf, List.append_eq_nil_iff, empty, Option.toList_eq_nil_iff, canary_iff]
      at setup
    obtain ⟨⟨⟨phase, lost⟩, words⟩, canary⟩ := setup
    refine ⟨exports, ⟨accepts_iff.mp comparator, canary⟩, ?_,
      (complete_perm rule.1).mp (complete_once.mpr once), policy⟩
    have fine : ∀ run ∈ runsOf profile checks, run.status.admissible = true := fun run inside =>
      runCauses_none.mp (List.flatMap_eq_nil_iff.mp (runs_pass.mpr policy).1 run inside)
    cases kernels : checks.kernels with
    | invalid => rw [kernels] at phase; cases phase
    | infra => rw [kernels] at phase; cases phase
    | checked attempts pass covered missing =>
      rw [kernels] at phase
      have tell : Tell profile (proofsOf checks) (runsOf profile checks) :=
        (tell_iff rule.1 fine).mp ⟨lost, words⟩
      have proofs : proofsOf checks = attempts.filter (·.phase = .proof) := by
        rw [proofsOf, kernels]
        rfl
      rw [proofs] at tell
      exact ⟨attempts, pass, covered, missing, rfl, tell, (refute_iff rule.1).mp phase⟩
  · rintro ⟨rfl, ⟨accepts, refuses⟩, ⟨attempts, pass, covered, missing, kernels, tell, refute⟩,
      once, policy⟩
    have fine : ∀ run ∈ runsOf profile checks, run.status.admissible = true := fun run inside =>
      runCauses_none.mp (List.flatMap_eq_nil_iff.mp (runs_pass.mpr policy).1 run inside)
    have proofs : proofsOf checks = attempts.filter (·.phase = .proof) := by
      rw [proofsOf, kernels]
      rfl
    rw [← proofs] at tell
    obtain ⟨lost, words⟩ := (tell_iff rule.1 fine).mpr tell
    refine ⟨?_, rfl, rfl, accepts_iff.mpr accepts,
      complete_once.mp ((complete_perm rule.1).mpr once), policy⟩
    simp only [factsOf, List.append_eq_nil_iff, empty, Option.toList_eq_nil_iff, canary_iff]
    refine ⟨⟨⟨?_, lost⟩, words⟩, refuses⟩
    rw [kernels]
    exact (refute_iff rule.1).mpr refute

end FvapiProof.Client
