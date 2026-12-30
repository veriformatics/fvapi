import FvapiProof.Store.G4ModelDriver
import FvapiProof.Store.ModelDriver

open private Fvapi.Store.DevRuntime.evaluatedBatch Fvapi.Store.DevRuntime.batchEvaluation
  from Fvapi.Store.DevRuntime
open private Fvapi.Store.DevRuntime.commandParser from FvapiRef.Store.DevRuntime

/-! G4 forecast, every seal attempt (reviewer-27 r2 R1; reviewer-30 F1 + F2): the facts a forecast
serves are an index of its trace — each evaluation step appends what it consumed (the machine's
last fact on an issued evaluation, nothing on an unissued one) — and the operation's evaluation is
its batch factory replayed over exactly those facts (`Replay`). So the leaf a step computes,
whatever `advanceEvaluation` then returns, is the batch evaluation from the fixed factory
arguments on the actually served facts, and every seal it computes is the shipped seal of the
batch prepared on those facts. -/
namespace FvapiProof.Store.G4ForecastSeal

open Fvapi.Store FvapiProof.Store.G4Step FvapiProof.Store.G4Driver FvapiProof.Store.G4Model
  FvapiProof.Store.G4Machine FvapiProof.Store.G4ModelDriver

/-- The hash of the world this file speaks about. -/
local notation "hash" => ModelIO.World.hash ModelTables.Tables

section Replay

/-- One served fact (a finished program stays finished). -/
def serveFact {α : Type} (p : EntropyDemand α) (f : Entropy) : EntropyDemand α :=
  match p with
  | .next _ resume => resume f
  | .done x => .done x

/-- A demand program after serving `facts` in order. -/
def resumeAfter {α : Type} (p : EntropyDemand α) (facts : List Entropy) : EntropyDemand α :=
  facts.foldl serveFact p

theorem resumeAfter_run {α : Type} (p : EntropyDemand α) (facts tape : List Entropy) :
    ((resumeAfter p facts).run tape).1 = (p.run (facts ++ tape)).1 := by
  induction facts generalizing p with
  | nil => rfl
  | cons f facts ih =>
    show ((resumeAfter (serveFact p f) facts).run tape).1 = _
    rw [ih]
    cases p <;> rfl

/-- Serving one more fact to a waiting replayed program = replaying one fact more. -/
theorem resumeAfter_next {α : Type} {c : Option Nat} {resume : Entropy → EntropyDemand α}
    (f : Entropy) (p : EntropyDemand α) (facts : List Entropy)
    (same : resumeAfter p facts = .next c resume) : resume f = resumeAfter p (facts ++ [f]) := by
  unfold resumeAfter at same ⊢
  rw [List.foldl_append, same]
  rfl

/-- The fact an evaluation step consumes: the machine's last fact on an issued evaluation, none on
an unissued one. -/
def consumed (p : DevRuntime.Deferred) (m : ModelIO.Machine) : List Entropy :=
  match p.evaluation with
  | some e => if e.issued then m.lastFact.toList else []
  | none => []

theorem consumed_valid {p : DevRuntime.Deferred} {m : ModelIO.Machine} (mach : MachineOK m) :
    TapeValid (consumed p m) := by
  intro event member
  unfold consumed at member
  cases evalIs : p.evaluation with
  | none => simp [evalIs] at member
  | some e =>
    cases factIs : m.lastFact with
    | none => simp [evalIs, factIs] at member
    | some f =>
      have same : event = f := by
        simp only [evalIs] at member
        split at member
        · simpa [factIs] using member
        · simp at member
      subst same
      exact mach.lastFact event factIs

theorem tapeValid_append {a b : List Entropy} (ha : TapeValid a) (hb : TapeValid b) :
    TapeValid (a ++ b) := by
  intro event member
  rcases List.mem_append.mp member with inA | inB
  · exact ha event inA
  · exact hb event inB

/-- The operation's evaluation = `base` replayed over `served` (issued: waiting on its next
fact). -/
def Replay (base : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated))
    (served : List Entropy) (p : DevRuntime.Deferred) : Prop :=
  ∀ e, p.evaluation = some e → e.program = resumeAfter base served

/-- An unissued finished program (no entropy demanded) settles at once. -/
theorem advance_settled (pending : DevRuntime.Deferred) (machine : ModelIO.Machine)
    (evaluation : DevRuntime.Evaluation) (result : Except DevRuntime.Trap DevRuntime.Evaluated)
    (he : pending.evaluation = some evaluation) (hi : evaluation.issued = false)
    (hp : evaluation.program = .done result) :
    DevRuntime.ModelOps.advanceEvaluation pending machine = (do
      let evaluated ← result
      let pending := { pending with
        target := evaluated.target
        header := evaluated.header
        evaluation := none }
      match evaluated.publication with
      | none => return (pending, machine, false)
      | some publication =>
        let some installed := evaluated.target.root | throw (.capability "model_demand_root")
        return (pending, ModelWriter.publication machine publication.mode publication.before
          installed publication.tickets publication.unkeyed, true)) := by
  unfold DevRuntime.ModelOps.advanceEvaluation
  simp only [he, hi, hp, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- An issued evaluation holding a finished program is a driver defect (no seal). -/
theorem advance_stale (pending : DevRuntime.Deferred) (machine : ModelIO.Machine)
    (evaluation : DevRuntime.Evaluation) (result : Except DevRuntime.Trap DevRuntime.Evaluated)
    (he : pending.evaluation = some evaluation) (hi : evaluation.issued = true)
    (hp : evaluation.program = .done result) :
    DevRuntime.ModelOps.advanceEvaluation pending machine =
      .error (.capability "model_demand_state") := by
  unfold DevRuntime.ModelOps.advanceEvaluation
  simp only [he, hi, hp, ↓reduceIte] <;> rfl

/-- A settled result's step clears the evaluation (both `.ok` exits). -/
theorem settle_cleared (p p'' : DevRuntime.Deferred) (m m'' : ModelIO.Machine) (more : Bool)
    (result : Except DevRuntime.Trap DevRuntime.Evaluated)
    (done : (do
      let evaluated ← result
      let pending := { p with
        target := evaluated.target
        header := evaluated.header
        evaluation := none }
      match evaluated.publication with
      | none => return (pending, m, false)
      | some publication =>
        let some installed := evaluated.target.root | throw (.capability "model_demand_root")
        return (pending, ModelWriter.publication m publication.mode publication.before
          installed publication.tickets publication.unkeyed, true) :
      Except DevRuntime.Trap (DevRuntime.Deferred × ModelIO.Machine × Bool)) =
      .ok (p'', m'', more)) : p''.evaluation = none := by
  obtain ⟨evaluated, -, done⟩ := FvapiProof.Store.TierB.bind_eq_ok done
  cases pubIs : evaluated.publication with
  | none =>
    simp only [pubIs, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, -, -⟩ := done
    rfl
  | some publication =>
    cases rootIs : evaluated.target.root with
    | none =>
      simp only [pubIs, rootIs, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at done
    | some installed =>
      simp only [pubIs, rootIs, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl, -, -⟩ := done
      rfl

/-- `advanceEvaluation` keeps the replay, its served facts grown by what it consumed. -/
theorem advance_replay {base : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {served : List Entropy} {p p'' : DevRuntime.Deferred} {m m'' : ModelIO.Machine} {more : Bool}
    (replay : Replay base served p)
    (ran : DevRuntime.ModelOps.advanceEvaluation p m = .ok (p'', m'', more)) :
    Replay base (served ++ consumed p m) p'' := by
  have vacuous : p''.evaluation = none → Replay base (served ++ consumed p m) p'' :=
    fun cleared e found => by
      rw [cleared] at found
      cases found
  cases evalIs : p.evaluation with
  | none =>
    rw [FvapiProof.Store.ModelDriver.advance_none p m evalIs] at ran
    simp only [Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -, -⟩ := ran
    simp only [consumed, evalIs, List.append_nil]
    exact replay
  | some e =>
    have programIs := replay e evalIs
    cases issued : e.issued with
    | false =>
      cases progIs : e.program with
      | next c r =>
        rw [FvapiProof.Store.ModelDriver.advance_fresh p m e c r evalIs issued progIs] at ran
        simp only [Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, -, -⟩ := ran
        intro e' found
        cases found
        simp only [consumed, evalIs, issued, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact progIs.symm.trans programIs
      | done result =>
        rw [advance_settled p m e result evalIs issued progIs] at ran
        exact vacuous (settle_cleared p p'' m m'' more result ran)
    | true =>
      cases progIs : e.program with
      | done v =>
        rw [advance_stale p m e v evalIs issued progIs] at ran
        cases ran
      | next c r =>
        cases factIs : m.lastFact with
        | none =>
          rw [FvapiProof.Store.ModelDriver.advance_missing p m e c r evalIs issued progIs factIs]
            at ran
          cases ran
        | some f =>
          have step := resumeAfter_next f base served (programIs.symm.trans progIs)
          cases resumeIs : r f with
          | next c' r' =>
            rw [FvapiProof.Store.ModelDriver.advance_next p m e c r f c' r' evalIs issued progIs
              factIs resumeIs] at ran
            simp only [Except.ok.injEq, Prod.mk.injEq] at ran
            obtain ⟨rfl, -, -⟩ := ran
            intro e' found
            cases found
            simp only [consumed, evalIs, issued, ↓reduceIte, factIs, Option.toList_some]
            exact resumeIs.symm.trans step
          | done result =>
            rw [FvapiProof.Store.ModelDriver.advance_done p m e c r f result evalIs issued progIs
              factIs resumeIs] at ran
            exact vacuous (settle_cleared p p'' m m'' more result ran)

/-- The leaf an evaluation step computes — at once (unissued `.done`) or on the machine's last
fact (issued `.next`) — is the base replayed over the served facts plus what the step consumes. -/
theorem leaf_replay {base : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {served : List Entropy} {p : DevRuntime.Deferred} {m : ModelIO.Machine}
    {e : DevRuntime.Evaluation} {result : Except DevRuntime.Trap DevRuntime.Evaluated}
    (replay : Replay base served p) (evalIs : p.evaluation = some e)
    (leaf : (e.issued = false ∧ e.program = .done result) ∨
      ∃ c resume f, e.issued = true ∧ e.program = .next c resume ∧ m.lastFact = some f ∧
        resume f = .done result) :
    resumeAfter base (served ++ consumed p m) = .done result := by
  have programIs := replay e evalIs
  rcases leaf with ⟨issued, progIs⟩ | ⟨c, r, f, issued, progIs, factIs, doneIs⟩
  · simp only [consumed, evalIs, issued, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact programIs.symm.trans progIs
  · simp only [consumed, evalIs, issued, ↓reduceIte, factIs, Option.toList_some]
    exact (resumeAfter_next f base served (programIs.symm.trans progIs)).symm.trans doneIs

end Replay

section Traces

/-- `SegmentCall` with its served facts: each evaluation step appends what it consumed. -/
inductive SegmentServes (fuel₀ : Nat) (p₀ : DevRuntime.Deferred) (m₀ : ModelIO.Machine)
    (served₀ : List Entropy) :
    Nat → DevRuntime.Deferred → ModelIO.Machine → List Entropy → Prop
  | first : SegmentServes fuel₀ p₀ m₀ served₀ fuel₀ p₀ m₀ served₀
  | failed {fuel : Nat} {p : DevRuntime.Deferred} {m m' : ModelIO.Machine} {e : RuntimeError}
      {served : List Entropy} :
      SegmentServes fuel₀ p₀ m₀ served₀ (fuel + 1) p m served →
      ModelIO.run m = .error (.operation e m') → m'.cleanupCompleted = false →
      SegmentServes fuel₀ p₀ m₀ served₀ fuel p (ModelIO.cleanup m' e
        (["init", "open", "recover", "close"].contains (textAt p.header "op"))) served
  | unacquired {fuel : Nat} {p : DevRuntime.Deferred} {m m' : ModelIO.Machine}
      {e : RuntimeError} {served : List Entropy} :
      SegmentServes fuel₀ p₀ m₀ served₀ (fuel + 1) p m served → ModelIO.run m = .ok m' →
      DevRuntime.ModelOps.acquiredTarget p m' = .error e →
      SegmentServes fuel₀ p₀ m₀ served₀ fuel p (ModelIO.cleanup m' e true) served
  | advanced {fuel : Nat} {p p' p'' : DevRuntime.Deferred} {m m' m'' : ModelIO.Machine}
      {served : List Entropy} :
      SegmentServes fuel₀ p₀ m₀ served₀ (fuel + 1) p m served → ModelIO.run m = .ok m' →
      DevRuntime.ModelOps.acquiredTarget p m' = .ok p' → m'.stopped.isSome = false →
      DevRuntime.ModelOps.advanceEvaluation p' m' = .ok (p'', m'', true) →
      SegmentServes fuel₀ p₀ m₀ served₀ fuel p'' m'' (served ++ consumed p' m')

theorem segmentServes_call {fuel₀ fuel : Nat} {p₀ p : DevRuntime.Deferred}
    {m₀ m : ModelIO.Machine} {served₀ served : List Entropy}
    (serves : SegmentServes fuel₀ p₀ m₀ served₀ fuel p m served) :
    SegmentCall fuel₀ p₀ m₀ fuel p m := by
  induction serves with
  | first => exact .first
  | failed _ runIs done ih => exact .failed ih runIs done
  | unacquired _ runIs acquired ih => exact .unacquired ih runIs acquired
  | advanced _ runIs acquired notStopped advanced ih =>
    exact .advanced ih runIs acquired notStopped advanced

/-- Every `SegmentCall` is the projection of a served-facts trace from any start list. -/
theorem segmentCall_serves {fuel₀ fuel : Nat} {p₀ p : DevRuntime.Deferred}
    {m₀ m : ModelIO.Machine} (served₀ : List Entropy)
    (call : SegmentCall fuel₀ p₀ m₀ fuel p m) :
    ∃ served, SegmentServes fuel₀ p₀ m₀ served₀ fuel p m served := by
  induction call with
  | first => exact ⟨served₀, .first⟩
  | failed _ runIs done ih =>
    obtain ⟨served, serves⟩ := ih
    exact ⟨served, .failed serves runIs done⟩
  | unacquired _ runIs acquired ih =>
    obtain ⟨served, serves⟩ := ih
    exact ⟨served, .unacquired serves runIs acquired⟩
  | advanced _ runIs acquired notStopped advanced ih =>
    obtain ⟨served, serves⟩ := ih
    exact ⟨_, .advanced serves runIs acquired notStopped advanced⟩

theorem segmentServes_le {fuel₀ k : Nat} {p₀ p : DevRuntime.Deferred} {m₀ m : ModelIO.Machine}
    {served₀ served : List Entropy} (serves : SegmentServes fuel₀ p₀ m₀ served₀ k p m served) :
    k ≤ fuel₀ := by
  induction serves with
  | first => exact Nat.le_refl _
  | failed _ _ _ ih => exact Nat.le_of_succ_le ih
  | unacquired _ _ _ ih => exact Nat.le_of_succ_le ih
  | advanced _ _ _ _ _ ih => exact Nat.le_of_succ_le ih

/-- The served facts are a function of the trace: one call (operation, machine, served facts) per
remaining fuel. -/
theorem segmentServes_unique {fuel₀ k : Nat} {p₀ p : DevRuntime.Deferred}
    {m₀ m : ModelIO.Machine} {served₀ served : List Entropy}
    (a : SegmentServes fuel₀ p₀ m₀ served₀ k p m served) :
    ∀ {p' m' served'}, SegmentServes fuel₀ p₀ m₀ served₀ k p' m' served' →
      p = p' ∧ m = m' ∧ served = served' := by
  induction a with
  | first =>
    intro p' m' served' b
    cases b with
    | first => exact ⟨rfl, rfl, rfl⟩
    | failed prev _ _ => exact absurd (segmentServes_le prev) (Nat.not_succ_le_self _)
    | unacquired prev _ _ => exact absurd (segmentServes_le prev) (Nat.not_succ_le_self _)
    | advanced prev _ _ _ _ => exact absurd (segmentServes_le prev) (Nat.not_succ_le_self _)
  | failed prev runIs _ ih =>
    intro p' m' served' b
    cases b with
    | first => exact absurd (segmentServes_le prev) (Nat.not_succ_le_self _)
    | failed prev' runIs' _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih prev'
      rw [runIs] at runIs'
      cases runIs'
      exact ⟨rfl, rfl, rfl⟩
    | unacquired prev' runIs' _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih prev'
      rw [runIs] at runIs'
      cases runIs'
    | advanced prev' runIs' _ _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih prev'
      rw [runIs] at runIs'
      cases runIs'
  | unacquired prev runIs acquired ih =>
    intro p' m' served' b
    cases b with
    | first => exact absurd (segmentServes_le prev) (Nat.not_succ_le_self _)
    | failed prev' runIs' _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih prev'
      rw [runIs] at runIs'
      cases runIs'
    | unacquired prev' runIs' acquired' =>
      obtain ⟨rfl, rfl, rfl⟩ := ih prev'
      rw [runIs] at runIs'
      cases runIs'
      rw [acquired] at acquired'
      cases acquired'
      exact ⟨rfl, rfl, rfl⟩
    | advanced prev' runIs' acquired' _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih prev'
      rw [runIs] at runIs'
      cases runIs'
      rw [acquired] at acquired'
      cases acquired'
  | advanced prev runIs acquired _ advanced ih =>
    intro p' m' served' b
    cases b with
    | first => exact absurd (segmentServes_le prev) (Nat.not_succ_le_self _)
    | failed prev' runIs' _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih prev'
      rw [runIs] at runIs'
      cases runIs'
    | unacquired prev' runIs' acquired' =>
      obtain ⟨rfl, rfl, rfl⟩ := ih prev'
      rw [runIs] at runIs'
      cases runIs'
      rw [acquired] at acquired'
      cases acquired'
    | advanced prev' runIs' acquired' _ advanced' =>
      obtain ⟨rfl, rfl, rfl⟩ := ih prev'
      rw [runIs] at runIs'
      cases runIs'
      rw [acquired] at acquired'
      cases acquired'
      rw [advanced] at advanced'
      cases advanced'
      exact ⟨rfl, rfl, rfl⟩

theorem acquiredTarget_evaluation {p p' : DevRuntime.Deferred} {m : ModelIO.Machine}
    (acquired : DevRuntime.ModelOps.acquiredTarget p m = .ok p') :
    p'.evaluation = p.evaluation := by
  unfold DevRuntime.ModelOps.acquiredTarget at acquired
  by_cases op : textAt p.request "op" ∈ ["init", "open", "recover"]
  · simp only [op, not_true_eq_false, ↓reduceIte] at acquired
    cases opened : m.openedRoot with
    | none =>
      simp only [opened] at acquired
      simp only [pure, Except.pure, Except.ok.injEq] at acquired
      subst acquired
      rfl
    | some root =>
      simp only [opened] at acquired
      obtain ⟨staged, -, acquired⟩ := FvapiProof.Store.TierB.bind_eq_ok acquired
      simp only [pure, Except.pure, Except.ok.injEq] at acquired
      subst acquired
      rfl
  · simp only [op, not_false_eq_true, ↓reduceIte] at acquired
    simp only [pure, Except.pure, Except.ok.injEq] at acquired
    subst acquired
    rfl

/-- A served-facts trace keeps the replay of its operation and the validity of its facts. -/
theorem segmentServes_replay {base : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {cur : View} {fuel₀ fuel : Nat} {p₀ p : DevRuntime.Deferred} {m₀ m : ModelIO.Machine}
    {served₀ served : List Entropy} (serves : SegmentServes fuel₀ p₀ m₀ served₀ fuel p m served)
    (replay : Replay base served₀ p₀) (tape : TapeValid served₀) (pend : PendingOK cur p₀)
    (mach : MachineOK m₀) : Replay base served p ∧ TapeValid served := by
  induction serves with
  | first => exact ⟨replay, tape⟩
  | failed _ _ _ ih => exact ih
  | unacquired _ _ _ ih => exact ih
  | advanced call runIs acquired _ advanced ih =>
    obtain ⟨replayed, tapeOk⟩ := ih
    have mach' := machineLaws.run_ok _ _ (segmentCall_ok (segmentServes_call call) pend mach).2
      runIs
    have replay' : Replay base _ _ := fun e found =>
      replayed e ((acquiredTarget_evaluation acquired).symm.trans found)
    exact ⟨advance_replay replay' advanced, tapeValid_append tapeOk (consumed_valid mach')⟩

/-- `runSegment`'s pause = a served-facts call that ran, acquired its operation and found the
machine stopped. -/
theorem runSegment_paused {fuel₀ : Nat} {p₀ : DevRuntime.Deferred} {m₀ : ModelIO.Machine}
    {served₀ : List Entropy} {state : DevRuntime.State} :
    ∀ (k : Nat) {p stop : DevRuntime.Deferred} {m m' : ModelIO.Machine} {served : List Entropy},
      SegmentServes fuel₀ p₀ m₀ served₀ k p m served →
      DevRuntime.ModelOps.runSegment k state p m = .ok (.paused stop m') →
      ∃ fuel q n served', SegmentServes fuel₀ p₀ m₀ served₀ (fuel + 1) q n served' ∧
        ModelIO.run n = .ok m' ∧ DevRuntime.ModelOps.acquiredTarget q m' = .ok stop ∧
        m'.stopped.isSome = true := by
  intro k
  induction k with
  | zero =>
    intro p stop m m' served _ ran
    simp only [DevRuntime.ModelOps.runSegment, reduceCtorEq] at ran
  | succ k ih =>
    intro p stop m m' served serves ran
    simp only [DevRuntime.ModelOps.runSegment] at ran
    cases runIs : ModelIO.run m with
    | error failed =>
      cases failed with
      | diagnostic name m1 => simp only [runIs, reduceCtorEq] at ran
      | usage m1 => simp only [runIs, reduceCtorEq] at ran
      | operation failure m1 =>
        simp only [runIs] at ran
        cases done : m1.cleanupCompleted with
        | true =>
          simp only [done, ↓reduceIte] at ran
          obtain ⟨response, -, same⟩ := FvapiProof.Store.TierB.map_eq_ok ran
          cases same
        | false =>
          simp only [done, Bool.false_eq_true, ↓reduceIte] at ran
          exact ih (.failed serves runIs done) ran
    | ok m1 =>
      simp only [runIs, ModelIO.waits_model, Bool.false_eq_true, ↓reduceIte] at ran
      cases acquired : DevRuntime.ModelOps.acquiredTarget p m1 with
      | error failure =>
        simp only [acquired] at ran
        exact ih (.unacquired serves runIs acquired) ran
      | ok p1 =>
        simp only [acquired] at ran
        cases stopped : m1.stopped.isSome with
        | true =>
          simp only [stopped, ↓reduceIte, Except.ok.injEq] at ran
          cases ran
          exact ⟨k, p, m, served, serves, runIs, acquired, stopped⟩
        | false =>
          simp only [stopped, Bool.false_eq_true, ↓reduceIte] at ran
          cases advanced : DevRuntime.ModelOps.advanceEvaluation p1 m1 with
          | error trap => simp only [advanced, reduceCtorEq] at ran
          | ok triple =>
            obtain ⟨p2, m2, more⟩ := triple
            cases more with
            | true =>
              simp only [advanced] at ran
              exact ih (.advanced serves runIs acquired stopped advanced) ran
            | false =>
              simp only [advanced, Except.ok.injEq, reduceCtorEq] at ran

/-- `ForecastStart` with the served facts carried across each pause. -/
inductive ForecastServes (state : DevRuntime.State) (pending : DevRuntime.Deferred)
    (machine : ModelIO.Machine) :
    DevRuntime.State → DevRuntime.Deferred → ModelIO.Machine → List Entropy → Prop
  | first : ForecastServes state pending machine state pending machine []
  | next {s : DevRuntime.State} {p q stop : DevRuntime.Deferred} {m n n' : ModelIO.Machine}
      {fuel : Nat} {served served' : List Entropy} :
      ForecastServes state pending machine s p m served →
      SegmentServes (DevRuntime.ModelOps.segmentFuel p) { p with noNormalHeader := false } m
        served (fuel + 1) q n served' →
      ModelIO.run n = .ok n' → DevRuntime.ModelOps.acquiredTarget q n' = .ok stop →
      n'.stopped.isSome = true →
      ForecastServes state pending machine (DevRuntime.ModelOps.pausedState s stop n') stop
        { n' with stopped := none } served'

/-- Every `ForecastStart` is the projection of a served-facts forecast trace. -/
theorem forecastStart_serves {state s : DevRuntime.State} {pending p : DevRuntime.Deferred}
    {machine m : ModelIO.Machine} (start : ForecastStart state pending machine s p m) :
    ∃ served, ForecastServes state pending machine s p m served := by
  induction start with
  | first => exact ⟨[], .first⟩
  | @next s p stop m m' _ seg ih =>
    obtain ⟨served, serves⟩ := ih
    obtain ⟨fuel, q, n, served', call, runIs, acquired, stopped⟩ :=
      runSegment_paused (served₀ := served) (DevRuntime.ModelOps.segmentFuel p) .first seg
    exact ⟨served', .next serves call runIs acquired stopped⟩

end Traces

section Seal

/-- The replay + fact validity at every forecast segment start of a factory `base`. -/
theorem forecastServes_replay {base : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {state s : DevRuntime.State} {pending p : DevRuntime.Deferred}
    {machine m : ModelIO.Machine} {served : List Entropy}
    (serves : ForecastServes state pending machine s p m served)
    (replay : Replay base [] pending) (view : ViewInv (stateView state))
    (pend : PendingOK (stateView state) pending) (mach : MachineOK machine) :
    Replay base served p ∧ TapeValid served ∧ ViewInv (stateView s) ∧
      PendingOK (stateView s) p ∧ MachineOK m := by
  induction serves with
  | first => exact ⟨replay, tapeValid_nil, view, pend, mach⟩
  | @next s p q stop m n n' fuel served served' _ call runIs acquired stopped ih =>
    obtain ⟨replayed, tapeOk, view', pend', mach'⟩ := ih
    have pend0 : PendingOK (stateView s) { p with noNormalHeader := false } :=
      ⟨pend'.target, pend'.config, pend'.mixed, pend'.quiet, pend'.evaluating⟩
    obtain ⟨replayQ, tapeQ⟩ := segmentServes_replay call replayed tapeOk pend0 mach'
    have callOk := segmentCall_ok (segmentServes_call call) pend0 mach'
    have machN := machineLaws.run_ok _ _ callOk.2 runIs
    have pendStop := acquiredTarget_ok callOk.1 machN acquired
    have base := pausedState_inv view' pendStop machN
    exact ⟨fun e found => replayQ e ((acquiredTarget_evaluation acquired).symm.trans found),
      tapeQ, base.view, base.pending _ rfl, stopped_ok machN⟩

/-- The seal premises of a batch prepared from `root` (`demandBatch_premises`). -/
def BatchPremises (root : SealedRoot) (batch : DemandBatch) : Prop :=
  FvapiProof.Store.K2Index.Grows root.state batch.state ∧
    (FvapiSpec.StoreModel.toState batch.state).Valid ∧
    FvapiProof.Store.LiveSeal.Keeps root.data batch.data ∧
    FvapiProof.Store.K2Clean.LogicalKeeps root.data batch.data ∧
    FvapiProof.Store.K2Clean.IndexBound batch.state batch.data ∧ RootsBound batch.state batch.data

/-- reviewer-27 r2 R1 + reviewer-30 F1/F2 (every seal attempt): in the forecast of the batch
factory `batchEvaluation st config root commands operation tickets` (an opened base with a valid
configuration), every evaluation step a segment enters, whatever `advanceEvaluation` then returns
(a trap after a seal included), computes its leaf — at once (unissued `.done`) or on the machine's
last fact — as that factory replayed over exactly the facts the trace served (`served'`, a function
of the trace: `segmentServes_unique`) plus what the step consumes. With `S` these facts (valid),
the leaf's result is the demand run on `S` mapped by `evaluatedBatch` at the same factory
arguments; a prepared batch on `S` has the seal premises; and every seal of it under the base
founder is the shipped seal from the base root: it keeps the writer invariant, grows from the
base root and keeps its founder. -/
theorem forecastSeal_ok (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st s : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {commands : List Fvapi.Json.Value} {operation : String} {tickets : List String}
    {request : Fvapi.Json.Value} {pending p q q' : DevRuntime.Deferred}
    {machine m n n' : ModelIO.Machine} {served served' : List Entropy} {fuel : Nat}
    {e : DevRuntime.Evaluation} {result : Except DevRuntime.Trap DevRuntime.Evaluated}
    (inv : ModelInv st) (cfgIs : st.config = some config) (opened : st.opened = true)
    (rootIs : st.root = some root) (notOpen : textAt request "op" ∉ ["init", "open", "recover"])
    (started : DevRuntime.ModelOps.evaluationStart st
      (Fvapi.Store.DevRuntime.batchEvaluation st config root commands operation tickets) .ids
      request operation tickets false = .ok (pending, machine))
    (start : ForecastServes st pending machine s p m served)
    (call : SegmentServes (DevRuntime.ModelOps.segmentFuel p) { p with noNormalHeader := false } m
      served (fuel + 1) q n served')
    (runIs : ModelIO.run n = .ok n')
    (acquired : DevRuntime.ModelOps.acquiredTarget q n' = .ok q')
    (evalIs : q'.evaluation = some e)
    (leaf : (e.issued = false ∧ e.program = .done result) ∨
      ∃ c resume f, e.issued = true ∧ e.program = .next c resume ∧ n'.lastFact = some f ∧
        resume f = .done result) :
    TapeValid (served' ++ consumed q' n') ∧
      resumeAfter (Fvapi.Store.DevRuntime.batchEvaluation st config root commands operation
        tickets) (served' ++ consumed q' n') = .done result ∧
      result = ((demandRun st config root commands).run (served' ++ consumed q' n')).1 >>=
        (fun prepared =>
          Fvapi.Store.DevRuntime.evaluatedBatch st config root prepared operation tickets) ∧
      (∀ prepared rest,
        (demandRun st config root commands).run (served' ++ consumed q' n') =
          (.ok prepared, rest) → BatchPremises root prepared) ∧
      ∀ prepared rest installed,
        (demandRun st config root commands).run (served' ++ consumed q' n') =
          (.ok prepared, rest) →
        sealBatchRenewed st.founder hash config.limits root prepared.state prepared.data
          config.clock = .ok installed →
        WriterInstalled.Installed hash installed ∧ DataGrows root.data installed.data ∧
          installed.state.founder = root.state.founder := by
  have cfg := inv.config config cfgIs
  obtain ⟨pend0, mach0⟩ := evaluationStart_ok inv
    (batch_program_ok shape inv.view opened rootIs cfg cfgIs) notOpen started
  have replay0 : Replay (Fvapi.Store.DevRuntime.batchEvaluation st config root commands operation
      tickets) [] pending := by
    unfold DevRuntime.ModelOps.evaluationStart at started
    cases configIs : st.config with
    | none =>
      simp only [configIs, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at started
    | some config' =>
      cases modelIs : st.model with
      | none =>
        simp only [configIs, modelIs, throw, throwThe, MonadExceptOf.throw, reduceCtorEq]
          at started
      | some m0 =>
        simp only [configIs, modelIs, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
          at started
        obtain ⟨rfl, -⟩ := started
        intro e found
        cases found
        rfl
  obtain ⟨replayS, tapeS, -, pendS, machS⟩ :=
    forecastServes_replay start replay0 inv.view pend0 mach0
  have pendS0 : PendingOK (stateView s) { p with noNormalHeader := false } :=
    ⟨pendS.target, pendS.config, pendS.mixed, pendS.quiet, pendS.evaluating⟩
  obtain ⟨replayQ, tapeQ⟩ := segmentServes_replay call replayS tapeS pendS0 machS
  have callOk := segmentCall_ok (segmentServes_call call) pendS0 machS
  have machN := machineLaws.run_ok _ _ callOk.2 runIs
  have doneAt := leaf_replay
    (fun e found => replayQ e ((acquiredTarget_evaluation acquired).symm.trans found)) evalIs leaf
  have tapeLeaf := tapeValid_append tapeQ (consumed_valid (p := q') machN)
  have resultIs : result = ((Fvapi.Store.DevRuntime.batchEvaluation st config root commands
      operation tickets).run (served' ++ consumed q' n')).1 := by
    have runs := resumeAfter_run (Fvapi.Store.DevRuntime.batchEvaluation st config root commands
      operation tickets) (served' ++ consumed q' n') []
    rw [doneAt, List.append_nil] at runs
    exact runs
  have rootInv := inv.view.roots root rootIs
  rw [batchEvaluation_run st config root rootInv.toRootInv ⟨cfg.clock, cfg.ids⟩] at resultIs
  obtain ⟨-, growsView⟩ := inv.view.ready opened root rootIs
  have grows : DataGrows root.data st.staged := growsView
  refine ⟨tapeLeaf, doneAt, resultIs, ?_, ?_⟩
  · intro prepared rest preparedRan
    unfold demandRun at preparedRan
    rw [FvapiProof.Store.K7Demand.demandStep_idx rootInv.toRootInv grows ⟨cfg.clock, cfg.ids⟩
      config.policy (allowPolicy config.allow) (configBridge config)] at preparedRan
    exact demandBatch_premises config.policy (allowPolicy config.allow) (configBridge config)
      rootInv.gens rootInv.rows rootInv.valid rootInv.roots grows ⟨cfg.clock, cfg.ids⟩
      ⟨cfg.clock, tapeLeaf⟩ preparedRan
  · intro prepared rest installed preparedRan sealed
    exact evaluation_seal_ok shape inv.view opened rootIs ⟨cfg.clock, cfg.ids⟩
      ⟨cfg.clock, tapeLeaf⟩ preparedRan sealed

end Seal

#print axioms segmentServes_unique
#print axioms forecastStart_serves
#print axioms forecastSeal_ok

end FvapiProof.Store.G4ForecastSeal
