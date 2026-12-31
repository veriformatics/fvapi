import FvapiSpec.Client

/-! Every run of a flow, step by step: the log so far in hand, what is known of it as hypotheses. -/
namespace FvapiProof.Client

open Fvapi.Client FvapiSpec.Client

/-- Whatever the world answers behind the log `before`: `Q` holds of the whole log + the end. -/
def After {α : Type} (flow : Flow α) (before : Log) (Q : Log → Except Told α → Prop) : Prop :=
  ∀ log result, Runs flow log result → Q (before ++ log) result

variable {α β : Type} {before : Log}

theorem after_done {value : α} {Q : Log → Except Told α → Prop} :
    After (.done value) before Q ↔ Q before (.ok value) := by
  constructor
  · intro all
    simpa using all [] _ .done
  · intro holds log result run
    cases run
    simpa using holds

theorem after_pure {value : α} {Q : Log → Except Told α → Prop} :
    After (pure value) before Q ↔ Q before (.ok value) := after_done

theorem after_stop {told : Told} {Q : Log → Except Told α → Prop} :
    After (.stop told) before Q ↔ Q before (.error told) := by
  constructor
  · intro all
    simpa using all [] _ .stop
  · intro holds log result run
    cases run
    simpa using holds

theorem after_ask {question : Ask} {next : question.Answer → Flow α}
    {Q : Log → Except Told α → Prop} : After (.ask question next) before Q ↔
      ∀ answer, After (next answer) (before ++ [⟨question, answer⟩]) Q := by
  constructor
  · intro all answer log result run
    simpa using all _ _ (.ask run)
  · intro all log result run
    cases run with
    | ask run => simpa using all _ _ _ run

theorem after_mono {flow : Flow α} {Q Q' : Log → Except Told α → Prop}
    (all : After flow before Q) (weaker : ∀ log result, Q log result → Q' log result) :
    After flow before Q' :=
  fun log result run => weaker _ _ (all log result run)

/-- What is to hold behind the first of two flows. -/
def Then (next : α → Flow β) (Q : Log → Except Told β → Prop) : Log → Except Told α → Prop
  | log, .ok value => After (next value) log Q
  | log, .error told => Q log (.error told)

theorem after_bind {flow : Flow α} {next : α → Flow β} {Q : Log → Except Told β → Prop} :
    After (flow >>= next) before Q ↔ After flow before (Then next Q) := by
  induction flow generalizing before with
  | done value => exact (after_done (Q := Then next Q)).symm
  | stop told => exact after_stop.trans (after_stop (Q := Then next Q)).symm
  | ask question after more =>
    exact (after_ask (Q := Q)).trans
      ((forall_congr' fun answer => more answer).trans (after_ask (Q := Then next Q)).symm)

theorem after_put {question : Ask} {Q : Log → Except Told question.Answer → Prop} :
    After (Flow.put question) before Q ↔
      ∀ answer, Q (before ++ [⟨question, answer⟩]) (.ok answer) :=
  after_ask.trans (forall_congr' fun _ => after_done)

/-- One question, then the rest. -/
theorem after_step {question : Ask} {next : question.Answer → Flow β}
    {Q : Log → Except Told β → Prop} : After (Flow.put question >>= next) before Q ↔
      ∀ answer, After (next answer) (before ++ [⟨question, answer⟩]) Q :=
  after_bind.trans after_put

/-- A log only grows. -/
theorem after_grows {flow : Flow α} {Q : Log → Except Told α → Prop}
    (all : ∀ log result, before ⊆ log → Q log result) : After flow before Q :=
  fun _ result _ => all _ result (List.subset_append_left _ _)

/-! ## Good questions alone -/

/-- The log has grown by questions that are `P`. -/
def Grown (P : Ask → Prop) (before log : Log) : Prop :=
  ∃ more, log = before ++ more ∧ ∀ one ∈ more, P one.question

variable {P : Ask → Prop} {first second third : Log}

theorem Grown.refl : Grown P first first := ⟨[], by simp⟩

theorem Grown.trans (one : Grown P first second) (two : Grown P second third) :
    Grown P first third := by
  obtain ⟨more, rfl, fine⟩ := one
  obtain ⟨last, rfl, fine'⟩ := two
  refine ⟨more ++ last, by simp, fun x inside => ?_⟩
  rcases List.mem_append.mp inside with inside | inside
  · exact fine x inside
  · exact fine' x inside

theorem Grown.one {question : Ask} (answer : question.Answer) (fine : P question) :
    Grown P first (first ++ [⟨question, answer⟩]) := by
  refine ⟨_, rfl, fun x inside => ?_⟩
  cases List.mem_singleton.mp inside
  exact fine

theorem Grown.mem (grown : Grown P first second) {one : Exchange} (inside : one ∈ first) :
    one ∈ second := by
  obtain ⟨more, rfl, -⟩ := grown
  exact List.mem_append_left _ inside

theorem last_mem {question : Ask} {answer : question.Answer} :
    (⟨question, answer⟩ : Exchange) ∈ first ++ [⟨question, answer⟩] := by simp

/-! ## A part of a program -/

/-- What cuts a run short tells neither of a bundle nor of a verdict. -/
def Plain : Told → Prop
  | .found .. | .fetched .. | .missed _ | .verdict _ | .checked _ => False
  | _ => True

/-- In every run of the flow: good questions alone; a value is `F` by the whole log; or a plain end.
-/
def Does (P : Ask → Prop) (flow : Flow α) (F : Log → α → Prop) : Prop :=
  ∀ before, After flow before fun log result => Grown P before log ∧ match result with
    | .ok value => F log value
    | .error told => Plain told

theorem Does.mono {flow : Flow α} {F F' : Log → α → Prop} (does : Does P flow F)
    (weaker : ∀ log value, F log value → F' log value) : Does P flow F' :=
  fun before => after_mono (does before) fun log result ⟨grown, holds⟩ => ⟨grown, by
    cases result with
    | ok value => exact weaker log value holds
    | error told => exact holds⟩

theorem Does.pure {value : α} {F : Log → α → Prop} (holds : ∀ log, F log value) :
    Does P (pure value) F :=
  fun before => after_pure.mpr ⟨.refl, holds before⟩

theorem Does.put {question : Ask} {F : Log → question.Answer → Prop} (fine : P question)
    (holds : ∀ log answer, ⟨question, answer⟩ ∈ log → F log answer) :
    Does P (Flow.put question) F :=
  fun _ => after_put.mpr fun answer => ⟨.one answer fine, holds _ answer last_mem⟩

theorem Does.stop {told : Told} {F : Log → α → Prop} (plain : Plain told) :
    Does P (.stop told) F :=
  fun _ => after_stop.mpr ⟨.refl, plain⟩

/-- What is to be shown of a flow behind some log, once that log has grown from another one. -/
def Goes (P : Ask → Prop) (start : Log) (flow : Flow α) (now : Log) (F : Log → α → Prop) : Prop :=
  After flow now fun log result => Grown P start log ∧ match result with
    | .ok value => F log value
    | .error told => Plain told

theorem Does.of_goes {flow : Flow α} {F : Log → α → Prop}
    (goes : ∀ start, Goes P start flow start F) : Does P flow F := goes

variable {start now : Log} {F : Log → β → Prop}

theorem goes_pure {value : β} (grown : Grown P start now) (holds : F now value) :
    Goes P start (pure value) now F := after_pure.mpr ⟨grown, holds⟩

theorem goes_stop {told : Told} (grown : Grown P start now) (plain : Plain told) :
    Goes P start (Flow.stop told : Flow β) now F := after_stop.mpr ⟨grown, plain⟩

/-- A part of which it is known what it does, then the rest. -/
theorem goes_bind {flow : Flow α} {next : α → Flow β} {M : Log → α → Prop} (does : Does P flow M)
    (grown : Grown P start now)
    (rest : ∀ log value, Grown P now log → Grown P start log → M log value →
      Goes P start (next value) log F) : Goes P start (flow >>= next) now F := by
  refine after_bind.mpr (after_mono (does now) fun log result ⟨more, holds⟩ => ?_)
  cases result with
  | ok value => exact rest log value more (grown.trans more) holds
  | error told => exact ⟨grown.trans more, holds⟩

theorem goes_put {question : Ask} {next : question.Answer → Flow β} (fine : P question)
    (grown : Grown P start now)
    (rest : ∀ answer, Grown P start (now ++ [⟨question, answer⟩]) →
      Goes P start (next answer) (now ++ [⟨question, answer⟩]) F) :
    Goes P start (Flow.put question >>= next) now F :=
  after_step.mpr fun answer => rest answer (grown.trans (.one answer fine))

/-- A part as the last step. -/
theorem goes_last {flow : Flow β} {M : Log → β → Prop} (does : Does P flow M)
    (grown : Grown P start now)
    (rest : ∀ log value, Grown P now log → M log value → F log value) : Goes P start flow now F :=
  after_mono (does now) fun log result ⟨more, holds⟩ => ⟨grown.trans more, by
    cases result with
    | ok value => exact rest log value more holds
    | error told => exact holds⟩

end FvapiProof.Client
