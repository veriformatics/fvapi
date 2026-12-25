import FvapiProof.Store.N26Sites

/-! Store walks SW-N26-H (`docs/contracts/U4A-storewalk-n26.md` N26-H): the shipped stopped frame
and observe = SW-N26a's seams behind the held-limit check (E-A25b "All V15 limits stay real"). -/

namespace FvapiProof.Store.N26Held

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime

open private Fvapi.Store.DevRuntime.observe Fvapi.Store.DevRuntime.observeWith
  Fvapi.Store.DevRuntime.observeInline
  Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.observeSchema from Fvapi.Store.DevRuntime

/-- The shipped stopped frame = rc70 `observation_limit` when its held capture state exceeds the
observation limits (after the pause-state check, unless a paged route meets an exhausted id first),
else the SW-N26a seam `pausedFrameWith inlineReply`. -/
theorem pausedFrame_held (state : DevRuntime.State) (pending : Deferred)
    (machine : ModelIO.Machine) :
    ModelOps.pausedFrame state pending machine =
      if machine.stopped.isSome &&
          heldRefuses state machine (state.config.any (·.captureMode == some true)) then
        .error (.capability "observation_limit")
      else ModelOps.pausedFrameWith ModelOps.inlineReply state pending machine := by
  unfold ModelOps.pausedFrame
  split <;> rfl

/-- The shipped observe = its schema check; then, on the model arm, rc70 `observation_limit` when
the held capture state exceeds the observation limits (unless a forced or epoch-paged observe meets
an exhausted id: `diagnostic_id_overflow` keeps its precedence there), else the SW-N26a seam
`observeWith observeInline` (= the frozen encoder's under RuntimeInv: N26Sites.observe_eq). -/
theorem observe_held (backend : Backend) (state : DevRuntime.State) (config : DevConfig.Config)
    (header : Value) :
    Fvapi.Store.DevRuntime.observe backend state config header =
      match Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.observeSchema header, backend with
      | .error e, _ => .error e
      | .ok true, .model =>
        if heldRefuses state (state.model.getD (ModelIO.fresh config.observationEvents
            config.observationBytes config.observationWindows config.temporaries))
            (Decidable.decide (member header "paged" = some (.bool true)) ||
              Decidable.decide (config.captureMode = some true)) then
          .error (.capability "observation_limit")
        else Fvapi.Store.DevRuntime.observeWith Fvapi.Store.DevRuntime.observeInline .model state
          config header
      | _, _ =>
        Fvapi.Store.DevRuntime.observeWith Fvapi.Store.DevRuntime.observeInline backend state
          config header := by
  unfold Fvapi.Store.DevRuntime.observe
  cases h : Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.observeSchema header with
  | error e => rfl
  | ok b =>
    cases b with
    | false => cases backend <;> simp [bind, Except.bind]
    | true =>
      cases backend with
      | pure => simp [bind, Except.bind]
      | native root => simp [bind, Except.bind]
      | model =>
        by_cases hh : heldRefuses state (state.model.getD (ModelIO.fresh config.observationEvents
            config.observationBytes config.observationWindows config.temporaries))
            (Decidable.decide (member header "paged" = some (.bool true)) ||
              Decidable.decide (config.captureMode = some true)) = true
        · simp [hh, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
        · simp [hh, bind, Except.bind]

/-- `heldFits` = the three held bounds `ModelIO.emit` keeps (count, printed bytes, windows). -/
theorem heldFits_iff (machine : ModelIO.Machine) :
    heldFits machine = true ↔ machine.events.size ≤ machine.eventLimit ∧
      machine.eventBytes ≤ machine.byteLimit ∧
      ModelIO.ModelStore.windowCount machine.persistence ≤ machine.windowLimit := by
  simp [heldFits, Bool.and_eq_true, and_assoc]

/-- `heldRefuses` = the held bounds fail, unless a transfer-starting route meets an exhausted id. -/
theorem heldRefuses_iff (state : DevRuntime.State) (machine : ModelIO.Machine) (starts : Bool) :
    heldRefuses state machine starts = true ↔
      heldFits machine = false ∧ ¬ (starts = true ∧ 2 ^ 128 ≤ state.transferNext) := by
  cases starts <;> simp [heldRefuses]

#print axioms pausedFrame_held
#print axioms observe_held
#print axioms heldFits_iff
#print axioms heldRefuses_iff

end FvapiProof.Store.N26Held
