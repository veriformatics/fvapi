import Fvapi.Store.DevModel
import FvapiProof.Store.SurfacePrivate

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.emit Fvapi.Store.ModelIO.calls
  Fvapi.Store.ModelIO.finishFile Fvapi.Store.ModelIO.wholeRead
  from Fvapi.Store.ModelIO

/-! U4B, contract `docs/contracts/U4B-native.md` R1: in a world whose calls a kernel answers, the
run between two calls never spends a budget. The interpreter: `run_unspent`, its fuel-free equation
`run_eq`; the driver's segment: `segment_unspent`, `segment_budget`. So a failure of either comes
from something the run itself did, and the text of a spent budget is unreachable: `run_failure`,
`segment_failure` say which steps from the run's own machine lead to it, and nothing else does. For
every such world, every machine, observed or not. -/
namespace FvapiProof.Store.NativeRun

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Store.DevRuntime

/-- A result that carries a value carries one that meets `post`. -/
def Yields {ε α : Type} (post : α → Prop) : Except ε α → Prop
  | .ok value => post value
  | .error _ => True

section Yields

variable {ε α β : Type} {post : β → Prop}

theorem yields_bind {x : Except ε α} {f : α → Except ε β}
    (next : ∀ a, x = .ok a → Yields post (f a)) : Yields post (x >>= f) := by
  cases x with
  | error e => trivial
  | ok a => exact next a rfl

theorem yields_throw (e : ε) : Yields post (throw e : Except ε β) := trivial
theorem yields_error (e : ε) : Yields post (.error e : Except ε β) := trivial
theorem yields_pure {b : β} (h : post b) : Yields post (pure b : Except ε β) := h
theorem yields_ok {b : β} (h : post b) : Yields post (.ok b : Except ε β) := h

theorem yields_of {x : Except ε β} {b : β} (h : Yields post x) (took : x = .ok b) : post b := by
  rw [took] at h
  exact h

end Yields

/-- Goal-directed split of an interpreter do-block into its exits. -/
local macro "exits" : tactic => `(tactic| (
  repeat' (first
    | (with_reducible apply yields_throw)
    | (with_reducible apply yields_error)
    | (with_reducible apply yields_pure)
    | (with_reducible apply yields_ok)
    | (with_reducible apply yields_bind; intro _ _)
    | split
    | (dsimp only))))

variable {σ : Type} [World σ]

/-- Instructions left before the next call, at most. -/
def steps : List Instruction → Nat
  | [] | .execute _ _ _ _ :: _ => 0
  | .before _ :: _ | .cleanupEnd :: _ | .abort _ :: _ => 1
  | .getTemp _ _ _ :: _ | .tryTemp _ _ _ :: _ | .buildFile _ :: _ | .getRandom _ :: _ => 2
  | .fileBody _ :: _ | .getInstance :: _ | .startupNext :: _ => 3
  | .file _ :: _ => 4
  | _ :: rest => steps rest + 1

theorem steps_le (program : List Instruction) : steps program ≤ program.length + 4 := by
  fun_induction steps program <;> simp_all <;> omega

theorem emit_program {m m' : MachineOf σ} {hook role : String} {event : Unit → Fvapi.Json.Value}
    (ran : Fvapi.Store.ModelIO.emit m hook role event = .ok m') : m'.program = m.program := by
  refine yields_of (post := fun x => x.program = m.program) ?_ ran
  unfold Fvapi.Store.ModelIO.emit
  exits
  all_goals rfl

theorem yields_emit {m : MachineOf σ} {hook role : String} {event : Unit → Fvapi.Json.Value}
    {post : MachineOf σ → Prop} (kept : ∀ m', m'.program = m.program → post m') :
    Yields post (Fvapi.Store.ModelIO.emit m hook role event) := by
  cases ran : Fvapi.Store.ModelIO.emit m hook role event with
  | error e => trivial
  | ok m' => exact kept m' (emit_program ran)

/-- One instruction before the next call leaves fewer of them, whatever the world answers. -/
theorem action_steps {m m' : MachineOf σ} {i : Instruction}
    (notCall : ∀ call id count role, i ≠ .execute call id count role)
    (ran : Fvapi.Store.ModelIO.action m i = .ok m') :
    steps m'.program < steps (i :: m.program) := by
  refine yields_of (post := fun x => steps x.program < steps (i :: m.program)) ?_ ran
  cases i
  case execute call id count role => exact absurd rfl (notCall call id count role)
  all_goals
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    exits
  all_goals first
    | (apply yields_emit; intro m' same; rw [same]; simp [steps]; done)
    | (simp [steps, Fvapi.Store.ModelIO.calls]; done)
    | (generalize List.filter _ _ = left
       cases left <;> simp [steps, Fvapi.Store.ModelIO.calls]; done)

/-- A call with the kernel, a cut reached or the program's end: a run stops nowhere else. -/
def Rests (m : MachineOf σ) : Prop := m.stopped.isSome ∨ waits m ∨ m.program = []

theorem execute_waits (external : World.external σ = true) {m : MachineOf σ} {call : Call}
    {id count : Nat} {role : String} {rest : List Instruction}
    (head : m.program = .execute call id count role :: rest) : waits m = true := by
  simp only [waits, external, head, Bool.and_true]

/-- A budget past the instructions before the next call changes nothing. -/
theorem runSteps_unspent (external : World.external σ = true) :
    ∀ (fuel more : Nat) (m : MachineOf σ), steps m.program ≤ fuel →
      runSteps (fuel + more) m = runSteps fuel m
  | fuel, 0, m, _ => rfl
  | 0, more + 1, m, enough => by
    have none : steps m.program = 0 := Nat.le_zero.mp enough
    cases head : m.program with
    | nil =>
      simp only [runSteps, head, List.isEmpty_nil, true_or, ↓reduceIte, ite_self]
    | cons i rest =>
      cases i
      case execute call id count role =>
        simp only [runSteps, execute_waits external head, Bool.or_true, or_true, ↓reduceIte]
      all_goals
        rw [head] at none
        simp [steps] at none
  | fuel + 1, more + 1, m, enough => by
    rw [show fuel + 1 + (more + 1) = (fuel + (more + 1)) + 1 by omega]
    simp only [runSteps]
    by_cases rests : (m.stopped.isSome || waits m) = true
    · simp only [rests, ↓reduceIte]
    · simp only [rests, Bool.false_eq_true, ↓reduceIte]
      cases head : m.program with
      | nil => rfl
      | cons i rest =>
        dsimp only
        cases ran : Fvapi.Store.ModelIO.action { m with program := rest } i with
        | error e => rfl
        | ok m' =>
          have fewer := action_steps (m := { m with program := rest }) (i := i) (by
            intro call id count role same
            subst same
            exact rests (by rw [execute_waits external head, Bool.or_true])) ran
          rw [head] at enough
          exact runSteps_unspent external fuel (more + 1) m' (by
            dsimp only at fewer
            omega)

theorem toCall_eq : ∀ (left : List Instruction) (m : MachineOf σ),
    toCall left m = runSteps (left.length + 4) m
  | [], m => rfl
  | _ :: left, m => by
    rw [show (List.length (_ :: left)) + 4 = (left.length + 4) + 1 by
      simp only [List.length_cons]]
    simp only [toCall, runSteps]
    split
    · rfl
    · split
      · rfl
      · exact congrArg _ (funext fun m' => toCall_eq left m')

/-- Between two calls the budget is never spent: `run` = the interpreter with any budget that covers
the instructions before the next call. -/
theorem run_unspent (external : World.external σ = true) (m : MachineOf σ) (fuel : Nat)
    (enough : steps m.program ≤ fuel) : ModelIO.run m = runSteps fuel m := by
  have own := runSteps_unspent external (steps m.program) (m.program.length + 4 - steps m.program)
    m (Nat.le_refl _)
  rw [Nat.add_sub_cancel' (steps_le m.program)] at own
  have given' := runSteps_unspent external (steps m.program) (fuel - steps m.program) m
    (Nat.le_refl _)
  rw [Nat.add_sub_cancel' enough] at given'
  unfold ModelIO.run
  simp only [external, ↓reduceIte]
  rw [toCall_eq, own, given']

/-- The interpreter between two calls, without a budget. -/
theorem run_eq (external : World.external σ = true) (m : MachineOf σ) :
    ModelIO.run m = if m.stopped.isSome || waits m then .ok m else
      match m.program with
      | [] => .ok m
      | i :: rest =>
        (Fvapi.Store.ModelIO.action { m with program := rest } i).bind ModelIO.run := by
  rw [run_unspent external m (steps m.program + 1) (Nat.le_succ _)]
  simp only [runSteps]
  by_cases rests : (m.stopped.isSome || waits m) = true
  · simp only [rests, ↓reduceIte]
  · simp only [rests, Bool.false_eq_true, ↓reduceIte]
    cases head : m.program with
    | nil => rfl
    | cons i rest =>
      dsimp only
      cases ran : Fvapi.Store.ModelIO.action { m with program := rest } i with
      | error e => rfl
      | ok m' =>
        have fewer := action_steps (m := { m with program := rest }) (i := i) (by
          intro call id count role same
          subst same
          exact rests (by rw [execute_waits external head, Bool.or_true])) ran
        exact (run_unspent external m' _ (Nat.le_of_lt fewer)).symm

/-- The interpreter between two calls ends at a call, at a cut or at the program's end. -/
theorem run_rests (external : World.external σ = true) {m m' : MachineOf σ}
    (ran : ModelIO.run m = .ok m') : Rests m' := by
  suffices all : ∀ (fuel : Nat) (m : MachineOf σ), runSteps fuel m = .ok m' → Rests m' by
    rw [run_unspent external m _ (Nat.le_refl _)] at ran
    exact all _ m ran
  intro fuel
  induction fuel with
  | zero =>
    intro m ran
    simp only [runSteps] at ran
    split at ran
    · next ended =>
      cases ran
      rcases ended with empty | stopped | waiting
      · exact .inr (.inr (List.isEmpty_iff.mp empty))
      · exact .inl stopped
      · exact .inr (.inl waiting)
    · cases ran
  | succ fuel ih =>
    intro m ran
    simp only [runSteps] at ran
    split at ran
    · next rests =>
      cases ran
      rcases (Bool.or_eq_true _ _).mp rests with stopped | waiting
      · exact .inl stopped
      · exact .inr (.inl waiting)
    · split at ran
      · next empty =>
        cases ran
        exact .inr (.inr empty)
      · next i rest head =>
        cases took : Fvapi.Store.ModelIO.action { m with program := rest } i with
        | error e => rw [took] at ran; cases ran
        | ok next =>
          rw [took] at ran
          exact ih next ran

/-- A run of `m` that breaks: at an instruction of its own, which those before it lead to. -/
inductive Breaks (e : FailureOf σ) : MachineOf σ → Prop
  | here {m : MachineOf σ} {i : Instruction} {rest : List Instruction} :
      (m.stopped.isSome || waits m) = false → m.program = i :: rest →
      Fvapi.Store.ModelIO.action { m with program := rest } i = .error e → Breaks e m
  | next {m m' : MachineOf σ} {i : Instruction} {rest : List Instruction} :
      (m.stopped.isSome || waits m) = false → m.program = i :: rest →
      Fvapi.Store.ModelIO.action { m with program := rest } i = .ok m' → Breaks e m' → Breaks e m

/-- A run between two calls fails where one of its own instructions does, + nowhere else: no failure
is a spent budget. -/
theorem run_failure (external : World.external σ = true) {e : FailureOf σ} {m : MachineOf σ} :
    ModelIO.run m = .error e ↔ Breaks e m := by
  constructor
  · suffices all : ∀ (left : Nat) (m : MachineOf σ), steps m.program ≤ left →
        ModelIO.run m = .error e → Breaks e m from all _ m (Nat.le_refl _)
    intro left
    induction left with
    | zero =>
      intro m none failed
      rw [run_unspent external m 0 none] at failed
      have none : steps m.program = 0 := Nat.le_zero.mp none
      simp only [runSteps] at failed
      split at failed
      · cases failed
      · next going =>
        cases head : m.program with
        | nil => exact absurd (.inl (by rw [head]; rfl)) going
        | cons i rest =>
          cases i
          case execute call id count role =>
            exact absurd (.inr (.inr (execute_waits external head))) going
          all_goals
            rw [head] at none
            simp [steps] at none
    | succ left ih =>
      intro m few failed
      rw [run_eq external] at failed
      by_cases rests : (m.stopped.isSome || waits m) = true
      · simp only [rests, ↓reduceIte] at failed
        cases failed
      · simp only [rests, Bool.false_eq_true, ↓reduceIte] at failed
        cases head : m.program with
        | nil => rw [head] at failed; cases failed
        | cons i rest =>
          rw [head] at failed
          dsimp only at failed
          cases ran : Fvapi.Store.ModelIO.action { m with program := rest } i with
          | error e' =>
            rw [ran] at failed
            cases failed
            exact .here (Bool.not_eq_true _ ▸ rests) head ran
          | ok m' =>
            rw [ran] at failed
            have fewer := action_steps (m := { m with program := rest }) (i := i) (by
              intro call id count role same
              subst same
              exact rests (by rw [execute_waits external head, Bool.or_true])) ran
            rw [head] at few
            exact .next (Bool.not_eq_true _ ▸ rests) head ran
              (ih m' (by dsimp only at fewer; omega) failed)
  · intro breaks
    induction breaks with
    | here going head ran =>
      rw [run_eq external]
      simp only [going, Bool.false_eq_true, ↓reduceIte]
      rw [head]
      dsimp only
      rw [ran]
      rfl
    | next going head ran _ ih =>
      rw [run_eq external]
      simp only [going, Bool.false_eq_true, ↓reduceIte]
      rw [head]
      dsimp only
      rw [ran]
      exact ih

/-! The driver's segment: at most three runs of the interpreter lie between two calls. -/

/-- A run after which the segment runs none more. -/
def Ends : Except (FailureOf σ) (MachineOf σ) → Prop
  | .ok m => waits m = true
  | .error (.operation _ m) => m.cleanupCompleted = true
  | .error _ => True

/-- A result that carries a failure carries one that meets `post`. -/
def Fails {ε α : Type} (post : ε → Prop) : Except ε α → Prop
  | .ok _ => True
  | .error failure => post failure

theorem fails_bind {ε α β : Type} {post : ε → Prop} {x : Except ε α} {f : α → Except ε β}
    (first : Fails post x) (next : ∀ a, x = .ok a → Fails post (f a)) : Fails post (x >>= f) := by
  cases x with
  | error e => exact first
  | ok a => exact next a rfl

theorem fails_throw {ε β : Type} {post : ε → Prop} {e : ε} (h : post e) :
    Fails post (throw e : Except ε β) := h
theorem fails_pure {ε β : Type} {post : ε → Prop} (b : β) :
    Fails post (pure b : Except ε β) := trivial

/-- An event's failures are diagnostics alone. -/
theorem emit_failure {m : MachineOf σ} {hook role : String} {event : Unit → Fvapi.Json.Value}
    {e : FailureOf σ} (ran : Fvapi.Store.ModelIO.emit m hook role event = .error e) :
    ∃ name at', e = .diagnostic name at' := by
  suffices all : Fails (fun e => ∃ name at', e = .diagnostic name at')
      (Fvapi.Store.ModelIO.emit m hook role event) by
    rw [ran] at all
    exact all
  unfold Fvapi.Store.ModelIO.emit
  repeat' (first
    | (with_reducible exact fails_throw ⟨_, _, rfl⟩)
    | (with_reducible apply fails_pure)
    | (with_reducible apply fails_bind)
    | (intro _ _)
    | split
    | (dsimp only))

theorem waits_ends (external : World.external σ = true) {m : MachineOf σ} {call : Call}
    {id count : Nat} {role : String} {rest : List Instruction}
    (head : m.program = .execute call id count role :: rest) : Ends (ModelIO.run m) := by
  have waiting := execute_waits external head
  rw [run_eq external]
  simp only [waiting, Bool.or_true, ↓reduceIte]
  exact waiting

theorem run_step (external : World.external σ = true) {m : MachineOf σ} {i : Instruction}
    {rest : List Instruction} (going : m.stopped = none) (idle : waits m = false)
    (head : m.program = i :: rest) :
    ModelIO.run m = (Fvapi.Store.ModelIO.action { m with program := rest } i).bind ModelIO.run := by
  have on : (m.stopped.isSome || waits m) = false := by simp only [going, idle]; rfl
  rw [run_eq external]
  simp only [on, Bool.false_eq_true, ↓reduceIte]
  rw [head]

theorem before_ends (external : World.external σ = true) {m : MachineOf σ} {call : Call}
    {rest : List Instruction} (going : m.stopped = none) (head : m.program = .before call :: rest) :
    Ends (ModelIO.run m) := by
  rw [run_step external going (by simp only [waits, head, Bool.and_false]) head]
  cases ran : Fvapi.Store.ModelIO.action { m with program := rest } (.before call) with
  | error e =>
    unfold Fvapi.Store.ModelIO.action at ran
    obtain ⟨name, at', same⟩ := emit_failure ran
    subst same
    trivial
  | ok m' =>
    unfold Fvapi.Store.ModelIO.action at ran
    exact waits_ends external (emit_program ran)

theorem random_ends (external : World.external σ = true) {m : MachineOf σ}
    {purpose : EntropyPurpose} {rest : List Instruction} (going : m.stopped = none)
    (head : m.program = .getRandom purpose :: rest) : Ends (ModelIO.run m) := by
  rw [run_step external going (by simp only [waits, head, Bool.and_false]) head]
  unfold Fvapi.Store.ModelIO.action
  exact before_ends external going rfl

/-- A cleanup never comes back to the segment: it waits at a close, or it hands over the failure. -/
theorem cleanup_ends (external : World.external σ = true) (m : MachineOf σ)
    (failure : RuntimeError) (all : Bool) : Ends (ModelIO.run (cleanup m failure all)) := by
  have going : (cleanup m failure all).stopped = none := rfl
  have shape : ∃ held : List Description, (cleanup m failure all).program =
      (held.map fun item => Instruction.before (.close item.slot)) ++ [.cleanupEnd] := ⟨_, rfl⟩
  obtain ⟨held, head⟩ := shape
  cases held with
  | cons item more => exact before_ends external going head
  | nil =>
    rw [run_step external going (by
      simp only [waits, head, List.map_nil, List.nil_append, Bool.and_false]) head]
    unfold Fvapi.Store.ModelIO.action
    exact (rfl : true = true)

omit [World σ] in
theorem acquiredTarget_evaluation {pending pending' : Deferred} {m : MachineOf σ}
    (took : ModelOps.acquiredTarget pending m = .ok pending') :
    pending'.evaluation = pending.evaluation := by
  refine yields_of (post := fun p => p.evaluation = pending.evaluation) ?_ took
  unfold ModelOps.acquiredTarget
  exits
  all_goals rfl

/-- What a segment goes on with after an evaluation step ends the segment or evaluates no more. -/
theorem advance_ends (external : World.external σ = true) {pending pending' : Deferred}
    {m m' : MachineOf σ} (going : m.stopped = none)
    (took : ModelOps.advanceEvaluation pending m = .ok (pending', m', true)) :
    Ends (ModelIO.run m') ∨ pending'.evaluation = none := by
  suffices all : Yields (fun r => r.2.2 = true →
      Ends (ModelIO.run r.2.1) ∨ r.1.evaluation = none) (ModelOps.advanceEvaluation pending m) by
    rw [took] at all
    exact all rfl
  unfold ModelOps.advanceEvaluation
  exits
  all_goals first
    | (intro false'; cases false'; done)
    | (intro _; exact .inr rfl)
    | (intro _; exact .inl (random_ends external going rfl))

omit [World σ] in
theorem advance_settled {pending pending' : Deferred} {m m' : MachineOf σ} {more : Bool}
    (none : pending.evaluation = none)
    (took : ModelOps.advanceEvaluation pending m = .ok (pending', m', more)) : more = false := by
  unfold ModelOps.advanceEvaluation at took
  simp only [none] at took
  cases took
  rfl

theorem segment_ends {state : StateOf σ} {pending : Deferred} {m : MachineOf σ}
    (ends : Ends (ModelIO.run m)) (fuel : Nat) :
    ModelOps.runSegment (fuel + 1) state pending m = ModelOps.runSegment 1 state pending m := by
  simp only [ModelOps.runSegment]
  cases ran : ModelIO.run m with
  | ok m' =>
    rw [ran] at ends
    simp only [show waits m' = true from ends, ↓reduceIte]
  | error e =>
    rw [ran] at ends
    cases e with
    | operation failure m' =>
      simp only [show m'.cleanupCompleted = true from ends, ↓reduceIte]
    | diagnostic name m' => rfl
    | usage m' => rfl

theorem segment_settled (external : World.external σ = true) {state : StateOf σ}
    {pending : Deferred} (none : pending.evaluation = none) (m : MachineOf σ) (fuel : Nat) :
    ModelOps.runSegment (fuel + 2) state pending m = ModelOps.runSegment 2 state pending m := by
  conv => lhs; rw [ModelOps.runSegment.eq_2]
  conv => rhs; rw [ModelOps.runSegment.eq_2]
  cases ran : ModelIO.run m with
  | error e =>
    cases e with
    | operation failure m' =>
      dsimp only
      split
      · rfl
      · exact segment_ends (cleanup_ends external _ _ _) fuel
    | diagnostic name m' => rfl
    | usage m' => rfl
  | ok m' =>
    dsimp only
    split
    · rfl
    · cases acquired : ModelOps.acquiredTarget pending m' with
      | error failure => exact segment_ends (cleanup_ends external _ _ _) fuel
      | ok pending' =>
        dsimp only
        split
        · rfl
        · cases advanced : ModelOps.advanceEvaluation pending' m' with
          | error trap => rfl
          | ok next =>
            obtain ⟨pending'', m'', more⟩ := next
            have no := advance_settled ((acquiredTarget_evaluation acquired).trans none) advanced
            subst no
            rfl

/-- Between two calls a segment spends at most three runs: a larger budget changes nothing. -/
theorem segment_unspent (external : World.external σ = true) (state : StateOf σ)
    (pending : Deferred) (m : MachineOf σ) (fuel : Nat) :
    ModelOps.runSegment (fuel + 3) state pending m = ModelOps.runSegment 3 state pending m := by
  conv => lhs; rw [ModelOps.runSegment.eq_2]
  conv => rhs; rw [ModelOps.runSegment.eq_2]
  cases ran : ModelIO.run m with
  | error e =>
    cases e with
    | operation failure m' =>
      dsimp only
      split
      · rfl
      · rw [segment_ends (cleanup_ends external _ _ _) (fuel + 1),
          segment_ends (cleanup_ends external _ _ _) 1]
    | diagnostic name m' => rfl
    | usage m' => rfl
  | ok m' =>
    dsimp only
    split
    · rfl
    · cases acquired : ModelOps.acquiredTarget pending m' with
      | error failure =>
        dsimp only
        rw [segment_ends (cleanup_ends external _ _ _) (fuel + 1),
          segment_ends (cleanup_ends external _ _ _) 1]
      | ok pending' =>
        dsimp only
        split
        · rfl
        · next running =>
          cases advanced : ModelOps.advanceEvaluation pending' m' with
          | error trap => rfl
          | ok next =>
            obtain ⟨pending'', m'', more⟩ := next
            cases more with
            | false => rfl
            | true =>
              dsimp only
              have going : m'.stopped = none := by simpa using running
              rcases advance_ends external going advanced with ends | none
              · rw [segment_ends ends (fuel + 1), segment_ends ends 1]
              · exact segment_settled external none m'' fuel

/-- One turn of a segment that gets as far as an evaluation step. -/
def Turns (pending : Deferred) (m : MachineOf σ) (pending' : Deferred) (m' : MachineOf σ) : Prop :=
  ModelIO.run m = .ok m' ∧ waits m' = false ∧ ModelOps.acquiredTarget pending m' = .ok pending' ∧
    m'.stopped.isSome = false

/-- A segment of `pending` on `m` that ends in `trap`: by its own run's diagnostic or usage failure,
by its reply or by its evaluation step, now or after a turn that the segment goes on from. -/
inductive Traps (state : StateOf σ) (trap : Trap) : Deferred → MachineOf σ → Prop
  | diagnostic {pending : Deferred} {m m' : MachineOf σ} {name : String} :
      ModelIO.run m = .error (.diagnostic name m') → trap = .capability name →
      Traps state trap pending m
  | usage {pending : Deferred} {m m' : MachineOf σ} : ModelIO.run m = .error (.usage m') →
      trap = .usage → Traps state trap pending m
  | reply {pending : Deferred} {m m' : MachineOf σ} {failure : RuntimeError} :
      ModelIO.run m = .error (.operation failure m') → m'.cleanupCompleted = true →
      ModelOps.failedReply state pending m' failure = .error trap → Traps state trap pending m
  | evaluation {pending pending' : Deferred} {m m' : MachineOf σ} : Turns pending m pending' m' →
      ModelOps.advanceEvaluation pending' m' = .error trap → Traps state trap pending m
  | cleaned {pending : Deferred} {m m' : MachineOf σ} {failure : RuntimeError} :
      ModelIO.run m = .error (.operation failure m') → m'.cleanupCompleted = false →
      Traps state trap pending (cleanup m' failure
        (["init", "open", "recover", "close"].contains (textAt pending.header "op"))) →
      Traps state trap pending m
  | refused {pending : Deferred} {m m' : MachineOf σ} {failure : RuntimeError} :
      ModelIO.run m = .ok m' → waits m' = false →
      ModelOps.acquiredTarget pending m' = .error failure →
      Traps state trap pending (cleanup m' failure true) → Traps state trap pending m
  | advanced {pending pending' pending'' : Deferred} {m m' m'' : MachineOf σ} :
      Turns pending m pending' m' →
      ModelOps.advanceEvaluation pending' m' = .ok (pending'', m'', true) →
      Traps state trap pending'' m'' → Traps state trap pending m

theorem reply_failure {state : StateOf σ} {pending : Deferred} {m m' : MachineOf σ}
    {failure : RuntimeError} {trap : Trap} (ran : ModelIO.run m = .error (.operation failure m'))
    (cleaned : m'.cleanupCompleted = true)
    (failed : (ModelOps.failedReply state pending m' failure).map ModelOps.SegmentOf.final =
      .error trap) : Traps state trap pending m := by
  cases replied : ModelOps.failedReply state pending m' failure with
  | error e =>
    rw [replied] at failed
    cases failed
    exact .reply ran cleaned replied
  | ok r => rw [replied] at failed; cases failed

theorem ends_failure {state : StateOf σ} {pending : Deferred} {m : MachineOf σ} {trap : Trap}
    (ends : Ends (ModelIO.run m)) (failed : ModelOps.runSegment 1 state pending m = .error trap) :
    Traps state trap pending m := by
  rw [ModelOps.runSegment.eq_2] at failed
  cases ran : ModelIO.run m with
  | ok m' =>
    rw [ran] at ends failed
    simp only [show waits m' = true from ends, ↓reduceIte] at failed
    cases failed
  | error e =>
    rw [ran] at ends failed
    cases e with
    | operation failure m' =>
      have cleaned : m'.cleanupCompleted = true := ends
      simp only [cleaned, ↓reduceIte] at failed
      exact reply_failure ran cleaned failed
    | diagnostic name m' => cases failed; exact .diagnostic ran rfl
    | usage m' => cases failed; exact .usage ran rfl

/-- One turn read off a segment that failed; `go` = what is known of the segment it goes on with. -/
theorem turn_failure {state : StateOf σ} {pending : Deferred} {m : MachineOf σ} {trap : Trap}
    {fuel : Nat} (failed : ModelOps.runSegment (fuel + 1) state pending m = .error trap)
    (cleans : ∀ {m' : MachineOf σ} {failure : RuntimeError} {all : Bool},
      ModelOps.runSegment fuel state pending (cleanup m' failure all) = .error trap →
      Traps state trap pending (cleanup m' failure all))
    (goes : ∀ {pending' pending'' : Deferred} {m' m'' : MachineOf σ}, Turns pending m pending' m' →
      ModelOps.advanceEvaluation pending' m' = .ok (pending'', m'', true) →
      ModelOps.runSegment fuel state pending'' m'' = .error trap →
      Traps state trap pending'' m'') : Traps state trap pending m := by
  rw [ModelOps.runSegment.eq_2] at failed
  cases ran : ModelIO.run m with
  | error e =>
    rw [ran] at failed
    cases e with
    | operation failure m' =>
      dsimp only at failed
      split at failed
      · next cleaned => exact reply_failure ran cleaned failed
      · next dirty => exact .cleaned ran (by simpa using dirty) (cleans failed)
    | diagnostic name m' => cases failed; exact .diagnostic ran rfl
    | usage m' => cases failed; exact .usage ran rfl
  | ok m' =>
    rw [ran] at failed
    dsimp only at failed
    split at failed
    · cases failed
    · next moves =>
      have moves : waits m' = false := by simpa using moves
      cases acquired : ModelOps.acquiredTarget pending m' with
      | error failure =>
        rw [acquired] at failed
        exact .refused ran moves acquired (cleans failed)
      | ok pending' =>
        rw [acquired] at failed
        dsimp only at failed
        split at failed
        · cases failed
        · next running =>
          have turn : Turns pending m pending' m' := ⟨ran, moves, acquired, by simpa using running⟩
          cases advanced : ModelOps.advanceEvaluation pending' m' with
          | error trap' => rw [advanced] at failed; cases failed; exact .evaluation turn advanced
          | ok next =>
            obtain ⟨pending'', m'', more⟩ := next
            rw [advanced] at failed
            cases more with
            | false => cases failed
            | true => exact .advanced turn advanced (goes turn advanced failed)

theorem settled_failure (external : World.external σ = true) {state : StateOf σ}
    {pending : Deferred} {m : MachineOf σ} {trap : Trap} (none : pending.evaluation = none)
    (failed : ModelOps.runSegment 2 state pending m = .error trap) : Traps state trap pending m :=
  turn_failure failed (fun failed => ends_failure (cleanup_ends external _ _ _) failed)
    fun turn advanced _ => by
      cases advance_settled ((acquiredTarget_evaluation turn.2.2.1).trans none) advanced

/-- A trap the turns lead to is what every budget that covers them answers. -/
theorem traps_segment {state : StateOf σ} {pending : Deferred} {m : MachineOf σ} {trap : Trap}
    (traps : Traps state trap pending m) :
    ∃ fuel, ∀ more, ModelOps.runSegment (fuel + more) state pending m = .error trap := by
  induction traps with
  | diagnostic ran same =>
    exact ⟨1, fun more => by rw [Nat.add_comm, ModelOps.runSegment.eq_2, ran, same]⟩
  | usage ran same =>
    exact ⟨1, fun more => by rw [Nat.add_comm, ModelOps.runSegment.eq_2, ran, same]⟩
  | reply ran cleaned replied =>
    refine ⟨1, fun more => ?_⟩
    rw [Nat.add_comm, ModelOps.runSegment.eq_2, ran]
    simp only [cleaned, ↓reduceIte, replied]
    rfl
  | evaluation turn failed =>
    refine ⟨1, fun more => ?_⟩
    obtain ⟨ran, moves, acquired, running⟩ := turn
    rw [Nat.add_comm, ModelOps.runSegment.eq_2, ran]
    simp only [moves, acquired, running, failed, Bool.false_eq_true, ↓reduceIte]
  | cleaned ran dirty _ ih =>
    obtain ⟨fuel, enough⟩ := ih
    refine ⟨fuel + 1, fun more => ?_⟩
    rw [Nat.add_right_comm, ModelOps.runSegment.eq_2, ran]
    simp only [dirty, Bool.false_eq_true, ↓reduceIte]
    exact enough more
  | refused ran moves acquired _ ih =>
    obtain ⟨fuel, enough⟩ := ih
    refine ⟨fuel + 1, fun more => ?_⟩
    rw [Nat.add_right_comm, ModelOps.runSegment.eq_2, ran]
    simp only [moves, acquired, Bool.false_eq_true, ↓reduceIte]
    exact enough more
  | advanced turn advanced _ ih =>
    obtain ⟨fuel, enough⟩ := ih
    refine ⟨fuel + 1, fun more => ?_⟩
    obtain ⟨ran, moves, acquired, running⟩ := turn
    rw [Nat.add_right_comm, ModelOps.runSegment.eq_2, ran]
    simp only [moves, acquired, running, advanced, Bool.false_eq_true, ↓reduceIte]
    exact enough more

theorem segment_budget (external : World.external σ = true) (state : StateOf σ)
    (pending : Deferred) (m : MachineOf σ) :
    ModelOps.segment state pending m =
      ModelOps.runSegment 3 state { pending with noNormalHeader := false } m := by
  have enough := segment_unspent external state { pending with noNormalHeader := false } m
    (ModelOps.segmentFuel pending - 3)
  rw [Nat.sub_add_cancel (by unfold ModelOps.segmentFuel; omega)] at enough
  exact enough

/-- Between two calls a segment ends in a trap where its own turns lead to one, + nowhere else: none
ends for want of budget. -/
theorem segment_failure (external : World.external σ = true) {state : StateOf σ}
    {pending : Deferred} {m : MachineOf σ} {trap : Trap} :
    ModelOps.segment state pending m = .error trap ↔
      Traps state trap { pending with noNormalHeader := false } m := by
  rw [segment_budget external]
  generalize ({ pending with noNormalHeader := false } : Deferred) = pending
  constructor
  · intro failed
    refine turn_failure failed ?_ ?_
    · intro m' failure all failed
      rw [segment_ends (cleanup_ends external _ _ _) 1] at failed
      exact ends_failure (cleanup_ends external _ _ _) failed
    · intro pending' pending'' m' m'' turn advanced failed
      rcases advance_ends external (by simpa using turn.2.2.2) advanced with ends | none
      · rw [segment_ends ends 1] at failed
        exact ends_failure ends failed
      · exact settled_failure external none failed
  · intro traps
    obtain ⟨fuel, enough⟩ := traps_segment traps
    rw [← segment_unspent external state pending m fuel]
    exact enough 3

#print axioms run_unspent
#print axioms run_failure
#print axioms run_rests
#print axioms segment_budget
#print axioms segment_failure

end FvapiProof.Store.NativeRun
