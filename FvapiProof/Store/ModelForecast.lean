import Fvapi.Store.DevRuntime
import FvapiRef.Store.DevModel
import FvapiRef.Store.ModelIO

/-! E-A41/E-A50 model forecast refinement. `DevRuntime.forecast` runs the real evaluator
continued at each pause (`ModelOps.continuedEvaluation`); the live operation runs
`ModelOps.resume`, which answers each real pause with `pausedReply` until `continue` resumes it
(`continue_resumes`). For every continue-only handoff of the live operation (`Reaches`): a
normal prediction H is the size of every final header it reaches (`forecast_normal`); a
noNormalHeader prediction admits no final response, and every trap it reaches is the forecast's
own usage/run-diagnostic trap or a paused reply's failure at a real pause of the same run
(`forecast_no_normal`). -/
namespace FvapiProof.Store.ModelForecast

open Fvapi.Json Fvapi.Store.DevRuntime Fvapi.Store.DevRuntime.ModelOps

abbrev Machine := Fvapi.Store.ModelIO.Machine
abbrev Program := Fvapi.Store.EntropyDemand (Except Trap Evaluated)

/-- The same pending operation under forecast flag `b`. -/
def flag (b : Bool) (p : Deferred) : Deferred := { p with noNormalHeader := b }

theorem flag_self (p : Deferred) : flag p.noNormalHeader p = p := rfl

theorem flag_noNormalHeader (b : Bool) (p : Deferred) : (flag b p).noNormalHeader = b := rfl

/-- The flag never enters a segment. -/
theorem segment_flag (s : State) (b : Bool) (p : Deferred) (m : Machine) :
    segment s (flag b p) m = segment s p m := rfl

/-! ## A segment's caller-visible content depends on the state's root + queue alone -/

inductive View where
  | final (header : Value)
  | paused (pending : Deferred) (machine : Machine)

def view : Segment → View
  | .final r => .final r.header
  | .paused p m => .paused p m

theorem failedReply_header (s₁ s₂ : State) (p : Deferred) (m : Machine)
    (f : Fvapi.Store.RuntimeError) (hroot : s₁.root = s₂.root) (hqueue : s₁.queue = s₂.queue) :
    (failedReply s₁ p m f).map ResponseOf.header =
      (failedReply s₂ p m f).map ResponseOf.header := by
  simp only [failedReply, hroot, hqueue]
  cases failedHeader p m f (if m.installed = true then p.target.root else s₂.root) s₂.queue with
  | error e => rfl
  | ok v =>
    obtain ⟨header, queue⟩ := v
    simp only [bind, Except.bind]
    split <;> rfl

theorem runSegment_view (s₁ s₂ : State) (hroot : s₁.root = s₂.root)
    (hqueue : s₁.queue = s₂.queue) : ∀ (n : Nat) (p : Deferred) (m : Machine),
    (runSegment n s₁ p m).map view = (runSegment n s₂ p m).map view := by
  intro n
  induction n with
  | zero => intro p m; rfl
  | succ n ih =>
    intro p m
    simp only [runSegment, Fvapi.Store.ModelIO.waits_model, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rfl
    · rename_i f m' _
      split
      · have hheader := failedReply_header s₁ s₂ p m' f hroot hqueue
        cases h₁ : failedReply s₁ p m' f <;> cases h₂ : failedReply s₂ p m' f <;>
          simp_all [Except.map, view]
      · exact ih p _
    · rename_i m' _
      split
      · exact ih p _
      · rename_i q _
        split
        · rfl
        · split
          · rfl
          · exact ih _ _
          · rfl

theorem segment_view (s₁ s₂ : State) (p : Deferred) (m : Machine) (hroot : s₁.root = s₂.root)
    (hqueue : s₁.queue = s₂.queue) :
    (segment s₁ p m).map view = (segment s₂ p m).map view :=
  runSegment_view s₁ s₂ hroot hqueue _ _ m

/-! ## Segment shapes -/

theorem failedReply_pending {s : State} {p : Deferred} {m : Machine}
    {f : Fvapi.Store.RuntimeError} {r : Response} (h : failedReply s p m f = .ok r) :
    r.state.pending = none := by
  simp only [failedReply] at h
  cases hfh : failedHeader p m f (if m.installed = true then p.target.root else s.root)
    s.queue with
  | error e => rw [hfh] at h; cases h
  | ok v =>
    obtain ⟨header, queue⟩ := v
    rw [hfh] at h
    simp only [bind, Except.bind] at h
    split at h <;> cases h <;> rfl

theorem runSegment_final_pending (s : State) : ∀ (n : Nat) (p : Deferred) (m : Machine)
    (r : Response), runSegment n s p m = .ok (.final r) → r.state.pending = none := by
  intro n
  induction n with
  | zero => intro p m r h; cases h
  | succ n ih =>
    intro p m r h
    simp only [runSegment, Fvapi.Store.ModelIO.waits_model, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
    · rename_i f m' _
      split at h
      · cases hf : failedReply s p m' f with
        | error e => rw [hf] at h; cases h
        | ok r' =>
          rw [hf] at h
          cases h
          exact failedReply_pending hf
      · exact ih p _ r h
    · split at h
      · exact ih p _ r h
      · split at h
        · cases h
        · split at h
          · cases h
          · exact ih _ _ r h
          · cases h
            rfl

theorem segment_final_pending {s : State} {p : Deferred} {m : Machine} {r : Response}
    (h : segment s p m = .ok (.final r)) : r.state.pending = none :=
  runSegment_final_pending s _ _ m r h

theorem pausedReply_state {s : State} {p : Deferred} {m : Machine} {r : Response}
    (h : pausedReply s p m = .ok r) :
    ∃ t k, r.state = { pausedState s p m with transfer := t, transferNext := k } := by
  revert h
  unfold pausedReply
  cases pausedFrame s p m with
  | error e => intro h; cases h
  | ok frame =>
    obtain ⟨reply, t, k⟩ := frame
    intro h
    cases h
    exact ⟨t, k, rfl⟩

/-! ## `resume`, `continuedRun` and `continue` by the shape of their segment -/

theorem resume_error {s : State} {p : Deferred} {m : Machine} {e : Trap}
    (h : segment s p m = .error e) : resume s p m = .error e := by
  unfold resume
  rw [h]

theorem resume_final {s : State} {p : Deferred} {m : Machine} {r : Response}
    (h : segment s p m = .ok (.final r)) : resume s p m =
      if p.noNormalHeader then .error (.capability "model_forecast_unsound") else .ok r := by
  unfold resume
  rw [h]

theorem resume_paused {s : State} {p : Deferred} {m : Machine} {q : Deferred} {m' : Machine}
    (h : segment s p m = .ok (.paused q m')) :
    resume s p m = pausedReply s (flag p.noNormalHeader q) m' := by
  unfold resume
  rw [h]
  rfl

theorem continuedRun_error {j : Nat} {s : State} {p : Deferred} {m : Machine} {e : Trap}
    (h : segment s p m = .error e) : continuedRun (j + 1) s p m = .error e := by
  simp only [continuedRun]
  rw [h]

theorem continuedRun_final {j : Nat} {s : State} {p : Deferred} {m : Machine} {r : Response}
    (h : segment s p m = .ok (.final r)) : continuedRun (j + 1) s p m = .ok (some r.header) := by
  simp only [continuedRun]
  rw [h]

theorem continuedRun_paused {j : Nat} {s : State} {p : Deferred} {m : Machine} {q : Deferred}
    {m' : Machine} (h : segment s p m = .ok (.paused q m')) :
    continuedRun (j + 1) s p m =
      continuedRun j (pausedState s q m') q { m' with stopped := none } := by
  simp only [continuedRun]
  rw [h]

/-- `continue` binds `Reaches`' resume step: a continue frame is driver usage, an invalid reply
that runs nothing, or exactly `resume` of the driver's pending operation + frozen machine
(stop cleared), whose response it nests — same driver state + attachments — and whose (or
`finish`'s) trap it raises. -/
theorem continue_resumes {state : State} {header : Value}
    {finish : (Value → Value) → Deferred → Response → Except Trap Response}
    {x : Except Trap Response}
    (h : continueOperation state header finish = x) :
    x = .error .usage ∨
    x = .ok ⟨state, .value (Fvapi.Store.DevRender.error "continue" (.semantic .invalid)) []⟩ ∨
    ∃ p m, state.pending = some p ∧ state.model = some m ∧
      ((∃ e, resume state p { m with stopped := none } = .error e ∧ x = .error e) ∨
       ∃ wrap inner, resume state p { m with stopped := none } = .ok inner ∧
        ((∃ e, finish wrap p inner = .error e ∧ x = .error e) ∨
         ∃ done r, finish wrap p inner = .ok done ∧ x = .ok r ∧ r.state = done.state ∧
           r.attachments = done.attachments)) := by
  simp only [continueOperation] at h
  split at h
  · exact Or.inl h.symm
  · split at h
    · exact Or.inr (Or.inl h.symm)
    · split at h
      · rename_i p hp
        split at h
        · rename_i m hm
          split at h
          · split at h
            · exact Or.inr (Or.inl h.symm)
            · refine Or.inr (Or.inr ⟨p, m, hp, hm, ?_⟩)
              cases hres : resume state p { m with stopped := none } with
              | error e =>
                rw [hres] at h
                exact Or.inl ⟨e, rfl, h.symm⟩
              | ok inner =>
                rw [hres] at h
                simp only [Bind.bind, Except.bind] at h
                split at h
                · rename_i e hfin
                  exact Or.inr ⟨_, inner, rfl, Or.inl ⟨e, hfin, h.symm⟩⟩
                · rename_i done hfin
                  exact Or.inr ⟨_, inner, rfl, Or.inr ⟨done, _, hfin, h.symm, rfl, rfl⟩⟩
          · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inl h.symm)

/-! ## Live handoff vs the forecast's continued run -/

/-- E-A41/E-A50 continue-only handoff: the live step itself, or — at a real pause — whatever
`continue` reaches by resuming that pending operation + frozen machine (`continue_resumes`)
from any driver state keeping the paused reply's root + queue. Premise, not proved here: every
operation the dispatcher admits during a pause (observe, export, diagnostic-page/release) keeps
the driver's pending operation, machine, root and queue (it changes the transfer fields alone);
crash ends the operation instead. -/
inductive Reaches : Except Trap Response → Except Trap Response → Prop
  | here (x : Except Trap Response) : Reaches x x
  | resumed {r : Response} {p : Deferred} {m : Machine} {s : State}
      {y : Except Trap Response} :
      r.state.pending = some p → r.state.model = some m → s.root = r.state.root →
      s.queue = r.state.queue → Reaches (resume s p { m with stopped := none }) y →
      Reaches (.ok r) y

theorem reaches_error {e : Trap} {y : Except Trap Response} (h : Reaches (.error e) y) :
    y = .error e := by
  cases h
  rfl

/-- `(q, m')` is a real pause of the run continued from `(s, p, m)`: one of its segments, each
resumed exactly as `continue` does, stops there. -/
inductive PausedAt : State → Deferred → Machine → Deferred → Machine → Prop
  | first {s : State} {p : Deferred} {m : Machine} {q : Deferred} {m' : Machine} :
      segment s p m = .ok (.paused q m') → PausedAt s p m q m'
  | later {s : State} {p : Deferred} {m : Machine} {q : Deferred} {m' : Machine}
      {q₂ : Deferred} {m₂ : Machine} : segment s p m = .ok (.paused q m') →
      PausedAt (pausedState s q m') q { m' with stopped := none } q₂ m₂ → PausedAt s p m q₂ m₂

/-- A reachable live step `y` (flag `b`) against the forecast's continued run from `(s₀, p₀, m)`:
a paused reply, a paused reply's failure at a real pause of that run, the run's own trap, its
final header, or the no-normal guard firing on a normal header. -/
def Agrees (j : Nat) (s₀ : State) (p₀ : Deferred) (m : Machine) (b : Bool)
    (y : Except Trap Response) : Prop :=
  (∃ r, y = .ok r ∧ r.state.pending.isSome) ∨
  (∃ e, y = .error e ∧ ∃ sl q m', PausedAt s₀ p₀ m q m' ∧ pausedReply sl (flag b q) m' = .error e) ∨
  (∃ e, y = .error e ∧ continuedRun (j + 1) s₀ p₀ m = .error e) ∨
  (∃ r, y = .ok r ∧ r.state.pending = none ∧
    continuedRun (j + 1) s₀ p₀ m = .ok (some r.header) ∧ b = false) ∨
  (y = .error (.capability "model_forecast_unsound") ∧ b = true ∧
    ∃ h, continuedRun (j + 1) s₀ p₀ m = .ok (some h))

/-- The live segment (flag `b`, state `s`) against the forecast's (state `s₀`): the same trap,
final responses with equal headers, or the same real pause. -/
theorem segment_cases (b : Bool) (s s₀ : State) (p : Deferred) (m : Machine)
    (hroot : s.root = s₀.root) (hqueue : s.queue = s₀.queue) :
    (∃ e, segment s (flag b p) m = .error e ∧ segment s₀ p m = .error e) ∨
    (∃ r r₀, segment s (flag b p) m = .ok (.final r) ∧ segment s₀ p m = .ok (.final r₀) ∧
      r.header = r₀.header ∧ r.state.pending = none) ∨
    (∃ q m', segment s (flag b p) m = .ok (.paused q m') ∧
      segment s₀ p m = .ok (.paused q m')) := by
  have hview := segment_view s s₀ p m hroot hqueue
  rw [segment_flag]
  cases h₁ : segment s p m with
  | error e =>
    cases h₀ : segment s₀ p m with
    | error e₀ =>
      rw [h₁, h₀] at hview
      cases hview
      exact Or.inl ⟨e, rfl, rfl⟩
    | ok seg => rw [h₁, h₀] at hview; cases hview
  | ok seg =>
    cases h₀ : segment s₀ p m with
    | error e₀ => rw [h₁, h₀] at hview; cases hview
    | ok seg₀ =>
      rw [h₁, h₀] at hview
      cases seg with
      | final r =>
        cases seg₀ with
        | final r₀ =>
          have hh : r.header = r₀.header := by
            simp only [Except.map, view, Except.ok.injEq, View.final.injEq] at hview
            exact hview
          exact Or.inr (Or.inl ⟨r, r₀, rfl, rfl, hh, segment_final_pending h₁⟩)
        | paused q₀ m₀ => cases hview
      | paused q m' =>
        cases seg₀ with
        | final r₀ => cases hview
        | paused q₀ m₀ =>
          cases hview
          exact Or.inr (Or.inr ⟨q, m', rfl, rfl⟩)

theorem agrees_lift {j : Nat} {s₀ : State} {p : Deferred} {m : Machine} {q : Deferred}
    {m₁ : Machine} {b : Bool} {y : Except Trap Response}
    (h₀ : segment s₀ p m = .ok (.paused q m₁))
    (h : Agrees j (pausedState s₀ q m₁) q { m₁ with stopped := none } b y) :
    Agrees (j + 1) s₀ p m b y := by
  unfold Agrees at h ⊢
  rw [continuedRun_paused h₀]
  rcases h with h | ⟨e, hy, sl, q₂, m₂, hpa, hr⟩ | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, hy, sl, q₂, m₂, PausedAt.later h₀ hpa, hr⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem reaches_agrees {x y : Except Trap Response} (hy : Reaches x y) :
    ∀ (j : Nat) (s s₀ : State) (p : Deferred) (m : Machine) (b : Bool),
      x = resume s (flag b p) m → s.root = s₀.root → s.queue = s₀.queue →
      continuedRun (j + 1) s₀ p m ≠ .ok none → Agrees j s₀ p m b y := by
  induction hy with
  | here x =>
    intro j s s₀ p m b hx hroot hqueue _
    subst hx
    unfold Agrees
    rcases segment_cases b s s₀ p m hroot hqueue with
      ⟨e, h₁, h₀⟩ | ⟨r, r₀, h₁, h₀, hheader, hpending⟩ | ⟨q, m', h₁, h₀⟩
    · rw [resume_error h₁, continuedRun_error h₀]
      exact Or.inr (Or.inr (Or.inl ⟨e, rfl, rfl⟩))
    · rw [resume_final h₁, flag_noNormalHeader, continuedRun_final h₀]
      cases b
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl, hpending, by rw [hheader], rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, r₀.header, rfl⟩)))
    · rw [resume_paused h₁, flag_noNormalHeader]
      cases hreply : pausedReply s (flag b q) m' with
      | error e => exact Or.inr (Or.inl ⟨e, rfl, s, q, m', PausedAt.first h₀, hreply⟩)
      | ok r =>
        obtain ⟨t, k, hstate⟩ := pausedReply_state hreply
        exact Or.inl ⟨r, rfl, by rw [hstate]; rfl⟩
  | @resumed r p' m' s' y hp hm hroot' hqueue' _ ih =>
    intro j s s₀ p m b hx hroot hqueue hnone
    rcases segment_cases b s s₀ p m hroot hqueue with
      ⟨e, h₁, _⟩ | ⟨r₁, r₀, h₁, _, _, hpending⟩ | ⟨q, m₁, h₁, h₀⟩
    · rw [resume_error h₁] at hx
      cases hx
    · rw [resume_final h₁, flag_noNormalHeader] at hx
      cases b
      · have hx' : Except.ok (ε := Trap) r = .ok r₁ := hx
        cases hx'
        rw [hpending] at hp
        cases hp
      · have hx' : Except.ok (ε := Trap) r =
            .error (.capability "model_forecast_unsound") := hx
        cases hx'
    · rw [resume_paused h₁, flag_noNormalHeader] at hx
      obtain ⟨t, k, hstate⟩ := pausedReply_state hx.symm
      rw [hstate] at hp hm hroot' hqueue'
      have hp' : some (flag b q) = some p' := hp
      have hm' : some m₁ = some m' := hm
      have hr' : s'.root = if m₁.installed then q.target.root else s.root := hroot'
      have hq' : s'.queue = s.queue := hqueue'
      have hp'' : flag b q = p' := Option.some.inj hp'
      have hm'' : m₁ = m' := Option.some.inj hm'
      subst hp''
      subst hm''
      cases j with
      | zero =>
        rw [continuedRun_paused h₀] at hnone
        exact absurd rfl hnone
      | succ j =>
        refine agrees_lift h₀ (ih j s' (pausedState s₀ q m₁) q { m₁ with stopped := none } b rfl
          ?_ ?_ ?_)
        · rw [hr', hroot]
          rfl
        · rw [hq', hqueue]
          rfl
        · rw [continuedRun_paused h₀] at hnone
          exact hnone

/-! ## The forecast discriminator -/

theorem evaluationStart_flag (state : State) (program : Program)
    (purpose : Fvapi.Store.ModelIO.EntropyPurpose) (request : Value) (operation : String)
    (tickets : List String) (b : Bool) :
    evaluationStart state program purpose request operation tickets b =
      (evaluationStart state program purpose request operation tickets false).map
        (fun x => (flag b x.1, x.2)) := by
  unfold evaluationStart
  cases state.config <;> cases state.model <;> rfl

theorem evaluationStart_false {state : State} {program : Program}
    {purpose : Fvapi.Store.ModelIO.EntropyPurpose} {request : Value} {operation : String}
    {tickets : List String} {p : Deferred} {m : Machine}
    (h : evaluationStart state program purpose request operation tickets false = .ok (p, m)) :
    p.noNormalHeader = false := by
  revert h
  unfold evaluationStart
  cases state.config <;> cases state.model <;> intro h <;> cases h <;> rfl

/-- E-A41: a normal prediction is the exact size of every final header the live operation
reaches under any continue-only handoff. -/
theorem forecast_normal {state : State} {program : Program}
    {request : Value} {operation : String} {tickets : List String} {H : Nat}
    (h : forecast state program request operation tickets = .ok (.normal H))
    {y : Except Trap Response}
    (hy : Reaches (driveEvaluation state program .ids request operation tickets) y)
    {r : Response} (hr : y = .ok r) (final : r.state.pending = none) :
    headerBytes r.header = H := by
  obtain ⟨header, hce, hH⟩ : ∃ header,
      continuedEvaluation state program .ids request operation tickets = .ok (some header) ∧
      headerBytes header = H := by
    unfold forecast at h
    split at h
    · cases h
    · split at h <;> cases h
    · rename_i header heq
      cases h
      exact ⟨header, heq, rfl⟩
    · cases h
  subst hH
  unfold continuedEvaluation at hce
  unfold driveEvaluation at hy
  cases hs : evaluationStart state program .ids request operation tickets false with
  | error e =>
    rw [hs] at hy
    have hy' : Reaches (.error e) y := hy
    rw [reaches_error hy'] at hr
    cases hr
  | ok start =>
    obtain ⟨p, m⟩ := start
    rw [hs] at hy hce
    have hy' : Reaches (resume state (flag false p) m) y := by
      have hflag : flag false p = p := by
        rw [← evaluationStart_false hs]
        exact flag_self p
      rw [hflag]
      exact hy
    have hc : continuedRun (1 + 1) state p m = .ok (some header) := hce
    have hag := reaches_agrees hy' 1 state state p m false rfl rfl rfl (by rw [hc]; simp)
    unfold Agrees at hag
    rw [hc] at hag
    rcases hag with ⟨r', hy₁, hpend⟩ | ⟨e, hy₁, _⟩ | ⟨e, hy₁, _⟩ |
        ⟨r', hy₁, _, hheader, _⟩ | ⟨hy₁, hb, _⟩
    · rw [hr] at hy₁
      cases hy₁
      rw [final] at hpend
      cases hpend
    · rw [hr] at hy₁
      cases hy₁
    · rw [hr] at hy₁
      cases hy₁
    · rw [hr] at hy₁
      cases hy₁
      cases hheader
      rfl
    · cases hb

/-- E-A50: a noNormalHeader prediction admits no final response under any continue-only
handoff; every trap the live operation reaches is the forecast run's own trap (driver usage or a
run diagnostic) or a paused reply's failure at a real pause of that same run. -/
theorem forecast_no_normal {state : State} {program : Program}
    {request : Value} {operation : String} {tickets : List String}
    (h : forecast state program request operation tickets = .ok .noNormalHeader)
    {y : Except Trap Response}
    (hy : Reaches (driveEvaluation state program .ids request operation tickets true) y) :
    ∃ e₀, continuedEvaluation state program .ids request operation tickets = .error e₀ ∧
      (e₀ = .usage ∨ ∃ name, e₀ = .capability name ∧
        Fvapi.Store.ModelIO.runDiagnostics.contains name = true) ∧
      (∀ r, y = .ok r → r.state.pending.isSome = true) ∧
      (∀ e, y = .error e → e = e₀ ∨ ∃ p m sl q m',
        evaluationStart state program .ids request operation tickets false = .ok (p, m) ∧
        PausedAt state p m q m' ∧ pausedReply sl (flag true q) m' = .error e) := by
  obtain ⟨e₀, hce, hclass⟩ : ∃ e₀,
      continuedEvaluation state program .ids request operation tickets = .error e₀ ∧
      (e₀ = .usage ∨ ∃ name, e₀ = .capability name ∧
        Fvapi.Store.ModelIO.runDiagnostics.contains name = true) := by
    unfold forecast at h
    split at h
    · rename_i heq
      exact ⟨_, heq, Or.inl rfl⟩
    · rename_i name heq
      split at h
      · rename_i hcontains
        exact ⟨_, heq, Or.inr ⟨name, rfl, hcontains⟩⟩
      · cases h
    · cases h
    · cases h
  refine ⟨e₀, hce, hclass, ?_⟩
  unfold continuedEvaluation at hce
  unfold driveEvaluation at hy
  rw [evaluationStart_flag] at hy
  cases hs : evaluationStart state program .ids request operation tickets false with
  | error e =>
    rw [hs] at hy hce
    have hy' : Reaches (.error e) y := hy
    have he : Except.error (ε := Trap) (α := Option Value) e = .error e₀ := hce
    cases he
    rw [reaches_error hy']
    exact ⟨(fun r hr => by cases hr), (fun e' he' => by cases he'; exact Or.inl rfl)⟩
  | ok start =>
    obtain ⟨p, m⟩ := start
    rw [hs] at hy hce
    have hy' : Reaches (resume state (flag true p) m) y := hy
    have hc : continuedRun (1 + 1) state p m = .error e₀ := hce
    have hag := reaches_agrees hy' 1 state state p m true rfl rfl rfl (by rw [hc]; simp)
    unfold Agrees at hag
    rw [hc] at hag
    rcases hag with ⟨r, hy₁, hpend⟩ | ⟨e, hy₁, sl, q, m', hpa, hreply⟩ | ⟨e, hy₁, he⟩ |
        ⟨_, _, _, hbad, _⟩ | ⟨_, _, _, hbad⟩
    · subst hy₁
      exact ⟨(fun r' hr' => by cases hr'; exact hpend), (fun e he => by cases he)⟩
    · subst hy₁
      exact ⟨(fun r hr => by cases hr), (fun e' he' => by
        cases he'
        exact Or.inr ⟨p, m, sl, q, m', rfl, hpa, hreply⟩)⟩
    · subst hy₁
      cases he
      exact ⟨(fun r hr => by cases hr), (fun e' he' => by cases he'; exact Or.inl rfl)⟩
    · cases hbad
    · cases hbad

#print axioms continue_resumes
#print axioms forecast_normal
#print axioms forecast_no_normal

end FvapiProof.Store.ModelForecast
