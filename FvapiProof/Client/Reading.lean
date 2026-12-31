import FvaRecheck.Proof
import FvapiProof.Client.Judge

/-! What a kernel's run says: the program reads it through the vendored package's rules, the
statement off the profile's own table. -/
namespace FvapiProof.Client

open Fvapi.Verify Fvapi.Verify.Recheck
open Fvapi.Client FvapiSpec.Client

variable {re : FvaRecheck.Search} {spec : KernelSpec} {seen : FvaRecheck.Obs} {code : Nat}

/-! ## The rules, entry by entry -/

/-- The rules that tell of a crash; they stand in front of the others. -/
def crashRules (spec : KernelSpec) (code : Nat) : List FvaRecheck.Rule :=
  spec.crashPatterns.flatMap fun pattern => [FvaRecheck.Which.err, .out].map fun stream =>
    { exits := [code], tests := [.regex stream pattern], yields := .crash }

/-- The rules of one entry of the table. -/
def entryRules (spec : KernelSpec) : Nat × Mapped → List FvaRecheck.Rule
  | (code, .accept) => [{ exits := [code], tests := [], yields := .accept }]
  | (code, .reject) =>
    crashRules spec code ++ [{ exits := [code], tests := [], yields := .reject }]
  | (code, .decline) => crashRules spec code ++
      spec.declinePattern.toList.map (fun pattern => {
        exits := [code], tests := [.complete .err, .regex .err pattern]
        yields := .decline { source := .capture .err pattern } }) ++
      [{ exits := [code], tests := [], yields := .crash }]

theorem forIn_parts {α σ : Type} {body : α → σ → Id (ForInStep σ)}
    {part : σ → List FvaRecheck.Rule} {adds : α → List FvaRecheck.Rule}
    (step : ∀ one now, ∃ next, body one now = pure (.yield next) ∧
      part next = part now ++ adds one) : ∀ (items : List α) (now : σ),
    part (Id.run (forIn items now body)) = part now ++ items.flatMap adds
  | [], now => by simp
  | one :: items, now => by
    obtain ⟨next, same, more⟩ := step one now
    rw [List.forIn_cons, same]
    change part (Id.run (forIn items next body)) = _
    rw [forIn_parts step items next, more, List.flatMap_cons, List.append_assoc]

theorem rulesOf_entries (spec : KernelSpec) :
    (rulesOf spec).1 = spec.statusMap.flatMap (entryRules spec) := by
  unfold rulesOf
  refine (forIn_parts (part := fun state : Array FvaRecheck.Rule × List Nat => state.1.toList)
    (adds := entryRules spec) ?_ spec.statusMap (#[], [])).trans (List.nil_append _)
  rintro ⟨code, mapped⟩ ⟨rules, fallback⟩
  cases mapped with
  | accept => exact ⟨_, rfl, by simp [entryRules]⟩
  | reject => exact ⟨_, rfl, by simp [entryRules, crashRules]⟩
  | decline =>
    cases pattern : spec.declinePattern with
    | none => exact ⟨_, rfl, by simp [entryRules, crashRules, pattern]⟩
    | some pattern => exact ⟨_, rfl, by simp [entryRules, crashRules, pattern]⟩

/-! ## The first one that fits -/

/-- Does something in the output tell of a crash? -/
def crashed (re : FvaRecheck.Search) (spec : KernelSpec) (seen : FvaRecheck.Obs) : Bool :=
  spec.crashPatterns.any fun pattern =>
    (re pattern seen.err.bytes).isSome || (re pattern seen.out.bytes).isSome

theorem crash_find : ((crashRules spec code).find? (·.matches re seen code)).map
    (·.result re seen) = if crashed re spec seen then some .crash else none := by
  rw [crashRules, crashed]
  induction spec.crashPatterns with
  | nil => rfl
  | cons pattern rest more =>
    rw [List.flatMap_cons, List.find?_append, Option.map_or, more, List.any_cons]
    cases err : (re pattern seen.err.bytes).isSome <;>
      cases out : (re pattern seen.out.bytes).isSome <;>
        simp [FvaRecheck.Rule.matches, FvaRecheck.Rule.result, FvaRecheck.Test.holds,
          FvaRecheck.Obs.stream, err, out]

/-- What an entry's rules give for its own code. -/
def entryStatus (re : FvaRecheck.Search) (spec : KernelSpec) (seen : FvaRecheck.Obs) :
    Mapped → FvaRecheck.Status
  | .accept => .accept
  | .reject => if crashed re spec seen then .crash else .reject
  | .decline => if crashed re spec seen then .crash else
      match spec.declinePattern with
      | none => .crash
      | some pattern => if seen.err.complete && (re pattern seen.err.bytes).isSome then
          .decline ((re pattern seen.err.bytes).getD "") else .crash

theorem entry_find (mapped : Mapped) : ((entryRules spec (code, mapped)).find?
    (·.matches re seen code)).map (·.result re seen) = some (entryStatus re spec seen mapped) := by
  cases mapped with
  | accept => simp [entryRules, entryStatus, FvaRecheck.Rule.matches, FvaRecheck.Rule.result]
  | reject =>
    rw [entryRules, List.find?_append, Option.map_or, crash_find, entryStatus]
    cases crashed re spec seen <;> simp [FvaRecheck.Rule.matches, FvaRecheck.Rule.result]
  | decline =>
    rw [entryRules, List.append_assoc, List.find?_append, Option.map_or, crash_find, entryStatus]
    cases crashed re spec seen with
    | true => simp
    | false =>
      cases spec.declinePattern with
      | none => simp [FvaRecheck.Rule.matches, FvaRecheck.Rule.result]
      | some pattern =>
        cases whole : seen.err.complete <;>
          cases found : (re pattern seen.err.bytes).isSome <;>
            simp [FvaRecheck.Rule.matches, FvaRecheck.Rule.result, FvaRecheck.Test.holds,
              FvaRecheck.Obs.stream, FvaRecheck.Detail.render, whole, found]

theorem entry_exits {mapped : Mapped} {rule : FvaRecheck.Rule}
    (inside : rule ∈ entryRules spec (code, mapped)) : rule.exits = [code] := by
  have crashes : ∀ rule ∈ crashRules spec code, rule.exits = [code] := by
    intro rule inside
    obtain ⟨pattern, -, inside⟩ := List.mem_flatMap.mp inside
    obtain ⟨stream, -, rfl⟩ := List.mem_map.mp inside
    rfl
  cases mapped with
  | accept =>
    cases List.mem_singleton.mp inside
    rfl
  | reject =>
    rcases List.mem_append.mp inside with inside | inside
    · exact crashes rule inside
    · cases List.mem_singleton.mp inside
      rfl
  | decline =>
    rcases List.mem_append.mp inside with inside | inside
    · rcases List.mem_append.mp inside with inside | inside
      · exact crashes rule inside
      · obtain ⟨pattern, -, rfl⟩ := List.mem_map.mp inside
        rfl
    · cases List.mem_singleton.mp inside
      rfl

theorem entry_apart {other : Nat} {mapped : Mapped} (apart : other ≠ code) :
    (entryRules spec (other, mapped)).find? (·.matches re seen code) = none := by
  rw [List.find?_eq_none]
  intro rule inside bad
  rw [FvaRecheck.Rule.matches, entry_exits inside] at bad
  simp [Ne.symm apart] at bad

theorem table_find : ∀ entries : List (Nat × Mapped),
    ((entries.flatMap (entryRules spec)).find? (·.matches re seen code)).map (·.result re seen) =
      (entries.lookup code).map (entryStatus re spec seen)
  | [] => rfl
  | (other, mapped) :: rest => by
    rw [List.flatMap_cons, List.find?_append, Option.map_or, table_find rest, List.lookup_cons]
    by_cases same : code = other
    · subst same
      rw [entry_find]
      simp
    · rw [entry_apart (Ne.symm same)]
      simp [beq_eq_false_iff_ne.mpr same]

/-- The table's word for a run that ended by itself. -/
def tableStatus (re : FvaRecheck.Search) (spec : KernelSpec) (seen : FvaRecheck.Obs) (code : Nat) :
    FvaRecheck.Status :=
  if 128 < code then .crash
  else ((spec.statusMap.lookup code).map (entryStatus re spec seen)).getD .crash

theorem classify_table (ended : seen.end = .exited code) :
    FvaRecheck.classify re (rulesOf spec).1 seen = some (tableStatus re spec seen code) := by
  rw [FvaRecheck.classify.eq_def, ended, rulesOf_entries, tableStatus]
  dsimp only
  rw [table_find]
  split <;> rfl

theorem table_accept :
    tableStatus re spec seen code = .accept ↔
      code ≤ 128 ∧ spec.statusMap.lookup code = some .accept := by
  rw [tableStatus]
  split
  · rename_i far
    exact ⟨fun bad => (by cases bad), fun fine => absurd fine.1 (Nat.not_le_of_lt far)⟩
  · rename_i near
    have near := Nat.le_of_not_lt near
    cases spec.statusMap.lookup code with
    | none => simp
    | some mapped =>
      cases mapped with
      | accept => simp [entryStatus, near]
      | reject => cases tells : crashed re spec seen <;> simp [entryStatus, tells]
      | decline =>
        simp only [Option.map_some, Option.getD_some, entryStatus]
        cases crashed re spec seen <;> cases spec.declinePattern <;> simp
        split <;> simp

theorem table_decline : (∃ detail, tableStatus re spec seen code = .decline detail) ↔
    code ≤ 128 ∧ spec.statusMap.lookup code = some .decline ∧ crashed re spec seen = false ∧
      ∃ pattern, spec.declinePattern = some pattern ∧ seen.err.complete = true ∧
        (re pattern seen.err.bytes).isSome = true := by
  rw [tableStatus]
  split
  · rename_i far
    exact ⟨fun ⟨_, bad⟩ => (by cases bad), fun fine => absurd fine.1 (Nat.not_le_of_lt far)⟩
  · rename_i near
    have near := Nat.le_of_not_lt near
    cases spec.statusMap.lookup code with
    | none => simp
    | some mapped =>
      cases mapped with
      | accept => simp [entryStatus]
      | reject => cases tells : crashed re spec seen <;> simp [entryStatus, tells]
      | decline =>
        simp only [Option.map_some, Option.getD_some, entryStatus]
        cases crashed re spec seen with
        | true => simp
        | false =>
          cases spec.declinePattern with
          | none => simp
          | some pattern =>
            cases seen.err.complete <;> cases found : (re pattern seen.err.bytes).isSome <;>
              simp [near, found]

theorem table_reject : tableStatus re spec seen code = .reject ↔
    code ≤ 128 ∧ spec.statusMap.lookup code = some .reject ∧ crashed re spec seen = false := by
  rw [tableStatus]
  split
  · rename_i far
    exact ⟨fun bad => (by cases bad), fun fine => absurd fine.1 (Nat.not_le_of_lt far)⟩
  · rename_i near
    have near := Nat.le_of_not_lt near
    cases spec.statusMap.lookup code with
    | none => simp
    | some mapped =>
      cases mapped with
      | accept => simp [entryStatus]
      | reject => cases tells : crashed re spec seen <;> simp [entryStatus, tells, near]
      | decline =>
        simp only [Option.map_some, Option.getD_some, entryStatus]
        cases crashed re spec seen <;> cases spec.declinePattern <;> simp
        split <;> simp

theorem table_ended : tableStatus re spec seen code ≠ .timeout := by
  rw [tableStatus]
  split
  · exact fun bad => by cases bad
  · cases spec.statusMap.lookup code with
    | none => exact fun bad => by cases bad
    | some mapped =>
      cases mapped with
      | accept => exact fun bad => by cases bad
      | reject => cases tells : crashed re spec seen <;> simp [entryStatus, tells]
      | decline =>
        simp only [Option.map_some, Option.getD_some, entryStatus]
        cases crashed re spec seen <;> cases spec.declinePattern <;> simp
        split <;> simp

/-! ## A run as the program reads it -/

section Judged

variable {fallback : List Nat} {bytes : ByteArray} {status : FvaRecheck.Status}
  {why : FvaRecheck.Provenance}

theorem judged_accept {cause : Option String} :
    judged spec fallback bytes status why = (.accept, cause) ↔ status = .accept ∧ cause = none := by
  cases status with
  | accept => simp [judged, eq_comm]
  | reject | timeout => simp [judged]
  | crash => cases why <;> simp [judged]
  | decline detail =>
    rw [judged]
    split <;> simp

theorem judged_reject {cause : Option String} :
    judged spec fallback bytes status why = (.reject, cause) ↔ status = .reject ∧ cause = none := by
  cases status with
  | reject => simp [judged, eq_comm]
  | accept | timeout => simp [judged]
  | crash => cases why <;> simp [judged]
  | decline detail =>
    rw [judged]
    split <;> simp

/-- The one word that the program has of its own for a run. -/
theorem judged_word {cause : String}
    (there : (judged spec fallback bytes status why).2 = some cause) :
    cause = "unnamed_unsupported" := by
  have either : ∀ {b : Bool}, (if b = true then some "unnamed_unsupported" else none) = some cause →
      cause = "unnamed_unsupported" := by
    intro b there
    cases b <;> cases there
    rfl
  cases status with
  | accept | reject | timeout => cases there
  | crash => cases why with
    | rule i => exact either there
    | _ => cases there
  | decline detail =>
    rw [judged] at there
    split at there
    · exact either there
    · cases there
      rfl

theorem judged_decline {feature : String} :
    judged spec fallback bytes status why = (.decline feature, none) ↔
      (∃ detail, status = .decline detail) ∧ declined spec bytes = some feature ∧
        feature.trimAscii.isEmpty = false := by
  cases status with
  | accept | reject | timeout => simp [judged]
  | crash => cases why <;> simp [judged]
  | decline detail =>
    rw [judged]
    split
    · rename_i other named
      rw [named]
      constructor
      · intro same
        simp only [Prod.mk.injEq, KernelStatus.decline.injEq] at same
        obtain ⟨rfl, blank⟩ := same
        refine ⟨⟨detail, rfl⟩, rfl, ?_⟩
        cases h : other.trimAscii.isEmpty with
        | false => rfl
        | true => simp [h] at blank
      · rintro ⟨-, same, fine⟩
        cases Option.some.inj same
        simp [fine]
    · rename_i named
      rw [named]
      simp

theorem judged_late : (judged spec fallback bytes status why).1 = .timeout ↔ status = .timeout := by
  cases status with
  | accept | reject | timeout => simp [judged]
  | crash => cases why <;> simp [judged]
  | decline detail =>
    rw [judged]
    split <;> simp

end Judged

theorem statusOf_table (spec : KernelSpec) (code : Nat) (out err : FvaRecheck.Stream) : ∃ why,
    statusOf spec (some code) false out err = judged spec (rulesOf spec).2 ⟨err.bytes.toArray⟩
      (tableStatus FvaRecheck.Regex.searchBytes spec { «end» := .exited code, out, err } code)
        why := by
  have whole : statusOf spec (some code) false out err =
      match FvaRecheck.classifyWhy FvaRecheck.Regex.searchBytes (rulesOf spec).1
        { «end» := .exited code, out, err } with
      | (some status, why) => judged spec (rulesOf spec).2 ⟨err.bytes.toArray⟩ status why
      | (none, _) => (.crash, none) := rfl
  have first := (FvaRecheck.classifyWhy_fst FvaRecheck.Regex.searchBytes (rulesOf spec).1
    { «end» := .exited code, out, err }).trans (classify_table (code := code) rfl)
  rw [whole]
  generalize FvaRecheck.classifyWhy _ _ _ = both at first ⊢
  obtain ⟨status, why⟩ := both
  dsimp only at first
  subst first
  exact ⟨why, rfl⟩

variable {ran : FvaRecheck.Observation}

theorem crashed_none : crashed FvaRecheck.Regex.searchBytes spec
      { «end» := .exited code, out := ran.out.stream, err := ran.err.stream } = false ↔
    Calm spec ran := by
  simp only [Calm, crashed, List.any_eq_false, Bool.or_eq_true, not_or,
    Option.not_isSome_iff_eq_none, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]

theorem declined_says {bytes : ByteArray} {feature : String} :
    declined spec bytes = some feature ↔ ∃ text pattern, String.fromUTF8? bytes = some text ∧
      spec.declinePattern = some pattern ∧
        FvaRecheck.Regex.search pattern ((text.splitOn "\n").headD "") = some feature := by
  rw [declined]
  cases String.fromUTF8? bytes with
  | none => simp
  | some text =>
    cases spec.declinePattern with
    | none => simp
    | some pattern => simp

theorem says_accept {cause : Option String} :
    statusOf spec (some code) false ran.out.stream ran.err.stream = (.accept, cause) ↔
      Says spec ran code .accept ∧ cause = none := by
  obtain ⟨why, same⟩ := statusOf_table spec code ran.out.stream ran.err.stream
  rw [same, judged_accept, table_accept]
  refine and_congr_left fun _ => ⟨fun fine => .accept fine.1 fine.2, fun says => ?_⟩
  cases says with
  | accept near table => exact ⟨near, table⟩

theorem says_reject {cause : Option String} :
    statusOf spec (some code) false ran.out.stream ran.err.stream = (.reject, cause) ↔
      Says spec ran code .reject ∧ cause = none := by
  obtain ⟨why, same⟩ := statusOf_table spec code ran.out.stream ran.err.stream
  rw [same, judged_reject, table_reject, crashed_none]
  refine and_congr_left fun _ => ⟨fun fine => .reject fine.1 fine.2.1 fine.2.2, fun says => ?_⟩
  cases says with
  | reject near table calm => exact ⟨near, table, calm⟩

theorem says_decline {feature : String} :
    statusOf spec (some code) false ran.out.stream ran.err.stream = (.decline feature, none) ↔
      Says spec ran code (.decline feature) ∧ feature.trimAscii.isEmpty = false := by
  obtain ⟨why, same⟩ := statusOf_table spec code ran.out.stream ran.err.stream
  rw [same, judged_decline, table_decline, declined_says, ← and_assoc, crashed_none]
  refine and_congr_left fun _ => ⟨?_, fun says => ?_⟩
  · rintro ⟨⟨near, table, quiet, pattern, given, whole, found⟩, text, pattern', utf8, given', named⟩
    cases given.symm.trans given'
    exact .decline near table quiet given whole (Option.isSome_iff_ne_none.mp found) utf8 named
  · cases says with
    | @decline pattern text _ near table quiet given whole found utf8 named =>
      refine ⟨⟨near, table, quiet, pattern, given, whole, ?_⟩, text, pattern, utf8, given, named⟩
      exact Option.isSome_iff_ne_none.mpr found

theorem says_ended :
    (statusOf spec (some code) false ran.out.stream ran.err.stream).1 ≠ .timeout := by
  obtain ⟨why, same⟩ := statusOf_table spec code ran.out.stream ran.err.stream
  rw [same]
  exact fun bad => table_ended (judged_late.mp bad)

/-! ## An attempt -/

theorem name_injective : ∀ {one other : KernelId}, one.name = other.name → one = other := by
  intro one other
  cases one <;> cases other <;> simp [KernelId.name]

theorem kernel_unique : ∀ {kernels : List KernelSpec}, (kernels.map (·.id)).Nodup →
    ∀ {spec : KernelSpec}, spec ∈ kernels →
      kernels.find? (fun one => one.id.name = spec.id.name) = some spec
  | first :: rest, once, spec, inside => by
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.find?_cons]
    rcases List.mem_cons.mp inside with rfl | inside
    · simp
    · have apart : first.id.name ≠ spec.id.name := fun same =>
        once.1 (name_injective same ▸ List.mem_map_of_mem inside)
      simp [apart, kernel_unique once.2 inside]

/-- What the program makes of an attempt: how this kernel's run ended. -/
theorem reading_run {profile : Profile} (once : (profile.kernels.map (·.id)).Nodup)
    {attempt : FvaRecheck.Attempt} {run : KernelResult} {cause : Option String} :
    reading profile attempt = some (run, cause) ↔ ∃ spec seen, spec ∈ profile.kernels ∧
      spec.id.name = attempt.kernel ∧ attempt.origin = .run seen ∧ spec.id = run.kernel ∧
        ending spec seen = some (run.status, cause) := by
  rw [reading.eq_def]
  constructor
  · intro same
    split at same
    · rename_i seen spec origin kernel
      obtain ⟨⟨status, cause'⟩, there, same⟩ := Option.map_eq_some_iff.mp same
      cases same
      have named := List.find?_some kernel
      exact ⟨spec, seen, List.mem_of_find?_eq_some kernel, by simpa using named, origin, rfl, there⟩
    · cases same
  · rintro ⟨spec, seen, inside, named, origin, id, there⟩
    have kernel := kernel_unique once inside
    rw [named] at kernel
    rw [origin, kernel]
    dsimp only
    rw [there, Option.map_some, id]

theorem ending_run {seen : FvaRecheck.Observation} (ended : seen.end = .exited code)
    (started : code = 126 ∨ code = 127 → spec.statusMap.lookup code ≠ none) :
    ending spec seen = some (statusOf spec (some code) false seen.out.stream seen.err.stream) := by
  rw [ending.eq_def, ended]
  dsimp only
  split
  · rename_i lost
    exact absurd (Option.isNone_iff_eq_none.mp lost.2) (started lost.1)
  · rfl

theorem ending_some {seen : FvaRecheck.Observation} {status : KernelStatus} {cause : Option String}
    (there : ending spec seen = some (status, cause)) (early : status ≠ .timeout) :
    ∃ code, seen.end = .exited code ∧
      (code = 126 ∨ code = 127 → spec.statusMap.lookup code ≠ none) ∧
      statusOf spec (some code) false seen.out.stream seen.err.stream = (status, cause) := by
  rw [ending.eq_def] at there
  split at there
  · cases there
    exact absurd rfl early
  · rename_i code ended
    split at there
    · cases there
    · rename_i fine
      exact ⟨code, ended, fun lost none_ => fine ⟨lost, Option.isNone_iff_eq_none.mpr none_⟩,
        Option.some.inj there⟩
  · cases there
  · cases there

/-- An attempt that the program reads as a yes, or as a decline with a feature, says so. -/
theorem reading_says {profile : Profile} (once : (profile.kernels.map (·.id)).Nodup)
    {attempt : FvaRecheck.Attempt} {run : KernelResult} (fine : run.status.admissible = true) :
    reading profile attempt = some (run, none) ↔ ∃ spec seen code,
      RunOf profile attempt spec seen code ∧ spec.id = run.kernel ∧
        Says spec seen code run.status := by
  rw [reading_run once]
  obtain ⟨kernel, status⟩ := run
  dsimp only at fine ⊢
  constructor
  · rintro ⟨spec, seen, inside, named, origin, id, there⟩
    obtain ⟨code, ended, started, same⟩ := ending_some there
      (fun bad => by rw [bad] at fine; cases fine)
    refine ⟨spec, seen, code, ⟨⟨inside, named⟩, ⟨origin, ended⟩, started⟩, id, ?_⟩
    cases status with
    | accept => exact (says_accept.mp same).1
    | decline feature => exact (says_decline.mp same).1
    | reject | crash | timeout => cases fine
  · rintro ⟨spec, seen, code, runs, id, says⟩
    refine ⟨spec, seen, runs.kernel.1, runs.kernel.2, runs.ended.1, id, ?_⟩
    rw [ending_run runs.ended.2 runs.started]
    refine congrArg some ?_
    cases status with
    | accept => exact says_accept.mpr ⟨says, rfl⟩
    | decline feature =>
      refine says_decline.mpr ⟨says, ?_⟩
      simpa [KernelStatus.admissible] using fine
    | reject | crash | timeout => cases fine

/-- One that it reads as a no says no. -/
theorem reading_rejects {profile : Profile} (once : (profile.kernels.map (·.id)).Nodup)
    {attempt : FvaRecheck.Attempt} :
    (∃ run cause, reading profile attempt = some (run, cause) ∧ run.status = .reject) ↔
      ∃ spec seen code, RunOf profile attempt spec seen code ∧ Says spec seen code .reject := by
  constructor
  · rintro ⟨⟨kernel, status⟩, cause, there, rfl⟩
    obtain ⟨spec, seen, inside, named, origin, id, there⟩ := (reading_run once).mp there
    obtain ⟨code, ended, started, same⟩ := ending_some there nofun
    exact ⟨spec, seen, code, ⟨⟨inside, named⟩, ⟨origin, ended⟩, started⟩, (says_reject.mp same).1⟩
  · rintro ⟨spec, seen, code, runs, says⟩
    exact ⟨⟨spec.id, .reject⟩, none, (reading_run once).mpr ⟨spec, seen, runs.kernel.1,
      runs.kernel.2, runs.ended.1, rfl, (ending_run runs.ended.2 runs.started).trans
        (congrArg some (says_reject.mpr ⟨says, rfl⟩))⟩, rfl⟩

/-- What the program adds to a run is one word. -/
theorem reading_word {profile : Profile} {attempt : FvaRecheck.Attempt} {run : KernelResult}
    {cause : String} (there : reading profile attempt = some (run, some cause)) :
    cause = "unnamed_unsupported" := by
  rw [reading.eq_def] at there
  split at there
  · rename_i seen spec origin kernel
    obtain ⟨⟨status, other⟩, there, same⟩ := Option.map_eq_some_iff.mp there
    cases same
    rw [ending.eq_def] at there
    split at there
    · cases there
    · rename_i code ended
      split at there
      · cases there
      · obtain ⟨why, same⟩ := statusOf_table spec code seen.out.stream seen.err.stream
        refine judged_word (congrArg Prod.snd (same.symm.trans (Option.some.inj there)))
    · cases there
    · cases there
  · cases there

/-- One that it reads as anything but a yes, in time, is a run that did not say yes. -/
theorem reading_refutes {profile : Profile} (once : (profile.kernels.map (·.id)).Nodup)
    {attempt : FvaRecheck.Attempt} :
    (∃ run cause, reading profile attempt = some (run, cause) ∧ run.status ≠ .accept ∧
      run.status ≠ .timeout) ↔ ∃ spec seen code, RunOf profile attempt spec seen code ∧
        ¬ Says spec seen code .accept := by
  constructor
  · rintro ⟨run, cause, there, no, early⟩
    obtain ⟨spec, seen, inside, named, origin, id, there⟩ := (reading_run once).mp there
    obtain ⟨code, ended, started, same⟩ := ending_some there early
    refine ⟨spec, seen, code, ⟨⟨inside, named⟩, ⟨origin, ended⟩, started⟩, fun says => no ?_⟩
    have := (says_accept (cause := none)).mpr ⟨says, rfl⟩
    rw [same] at this
    exact congrArg Prod.fst this
  · rintro ⟨spec, seen, code, runs, no⟩
    have there := ending_run runs.ended.2 runs.started
    generalize same : statusOf spec (some code) false seen.out.stream seen.err.stream = both
      at there
    obtain ⟨status, cause⟩ := both
    refine ⟨⟨spec.id, status⟩, cause, (reading_run once).mpr
      ⟨spec, seen, runs.kernel.1, runs.kernel.2, runs.ended.1, rfl, there⟩, ?_, ?_⟩
    · rintro rfl
      exact no (says_accept.mp same).1
    · rintro rfl
      exact says_ended (congrArg Prod.fst same)

end FvapiProof.Client
