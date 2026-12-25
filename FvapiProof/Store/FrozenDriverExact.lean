import FvapiProof.Store.FrozenDriver
import FvapiProof.Store.G4ModelDriver
import FvapiProof.Store.SurfaceApplyExact

open private Fvapi.Store.DevRuntime.apply Fvapi.Store.DevRuntime.applyWith
  Fvapi.Store.DevRuntime.runBatch Fvapi.Store.DevRuntime.batch
  Fvapi.Store.DevRuntime.batchEvaluation Fvapi.Store.DevRuntime.modelBatch
  Fvapi.Store.DevRuntime.modelDrainPrefix Fvapi.Store.DevRuntime.pureDrainPrefix
  Fvapi.Store.DevRuntime.drain Fvapi.Store.DevRuntime.closeQueue
  Fvapi.Store.DevRuntime.closeStore Fvapi.Store.DevRuntime.dispatchOperation
  Fvapi.Store.DevRuntime.commandParserBy
  from Fvapi.Store.DevRuntime

/-! Tier B C3, the configured development driver: on every state a session reaches, for every frame
and both values of `config.allow`, the shipped `dispatch` = the frozen driver's (`FrozenDriver`).
One equation of whole responses covers apply, batch, enqueue, drain, close, the model batch, its
forecast, pause + continue: result, effects, state, refusal, trap, rendered reply. No lawful-policy
premise: `configured_surface` binds the policy-dependent public relations at the configured policy
itself (`SurfaceConforms` carries `policy.Laws`, false when `config.allow` is true). -/
namespace FvapiProof.Store.FrozenDriver

open Fvapi.Store Fvapi.Store.DevRuntime Fvapi.Json
open FvapiProof.Store.G4Step FvapiProof.Store.G4Driver FvapiProof.Store.G4Model
open FvapiProof.Store.G4Machine FvapiProof.Store.G4ModelDriver FvapiProof.Store.N6Index

/-! ### The shipped decisions = the frozen ones under the writer invariant -/

section Decisions

variable {st : State} {config : DevConfig.Config} {root : SealedRoot}

theorem apply_decision (inv : RootInv root) (grows : DataGrows root.data st.staged)
    (command : Command) :
    decidePreparedFastBy a3Source (constructionValidA1 root.gens root.state) config.policy sha256
        root.state (A3Overlay.ofRoot root) command ⟨config.clock, config.ids⟩ st.staged
        (prepareRecordsA7 root.gens root.state st.founder sha256 (A3Overlay.ofRoot root)
          root.state) =
      applyDecision st config root command := by
  unfold applyDecision
  rw [FvapiProof.Store.A3Driver.apply_eq_a3 inv config.policy (allowPolicy config.allow)
      (configBridge config),
    FvapiProof.Store.K7Chain.applyStep_idx inv grows config.policy (allowPolicy config.allow)
      (configBridge config),
    FvapiProof.Store.N6Loop.decidePreparedFastWith_eq inv.gens inv.rows (extends_refl _),
    decidePrepared_eq_fast]

theorem batch_decision (inv : RootInv root) (grows : DataGrows root.data st.staged)
    (commands : List Value) :
    decideBatchPreparedBy a3Source (constructionValidA1 root.gens root.state) config.policy sha256
        root.state (A3Overlay.ofRoot root) config.clock config.ids st.staged commands
        (fun pre overlay => Fvapi.Store.DevRuntime.commandParserBy (latestRowA3 overlay) pre)
        (fun pre overlay =>
          prepareRecordsA7 root.gens root.state st.founder sha256 overlay pre) =
      batchDecision st config root commands := by
  unfold batchDecision
  rw [FvapiProof.Store.A3Driver.batch_eq inv config.policy (allowPolicy config.allow)
      (configBridge config),
    FvapiProof.Store.K7Chain.decideBatchPreparedWith_step inv.gens inv.rows config.policy
      (allowPolicy config.allow) (configBridge config) _ _ _ _ _ _ _ inv.valid
      (rootsBound_keeps inv.roots grows)
      (by rw [delivery_keeps inv.valid inv.roots grows.2]; exact inv.delivery),
    FvapiProof.Store.N6Loop.decideBatchPreparedWith_eq inv.gens inv.rows]

theorem demand_decision (inv : RootInv root) (grows : DataGrows root.data st.staged)
    (facts : Facts.Valid ⟨config.clock, config.ids⟩) (commands : List Value) :
    decideBatchPreparedDemandBy a3Source (constructionValidA1 root.gens root.state) config.policy
        sha256 root.state (A3Overlay.ofRoot root) ⟨config.clock, config.ids⟩ st.staged commands
        (fun pre overlay => Fvapi.Store.DevRuntime.commandParserBy (latestRowA3 overlay) pre)
        (fun pre overlay =>
          prepareRecordsA7 root.gens root.state st.founder sha256 overlay pre) =
      demandDecision st config root commands := by
  unfold demandDecision
  rw [FvapiProof.Store.A3Driver.batchDemand_eq inv config.policy (allowPolicy config.allow)
      (configBridge config) facts,
    FvapiProof.Store.K7Demand.demandStep_idx inv grows facts config.policy
      (allowPolicy config.allow) (configBridge config),
    FvapiProof.Store.N6Loop.decideBatchPreparedDemandWith_eq inv.gens inv.rows]

end Decisions

theorem bind_congr {ε α β : Type} {x : Except ε α} {f g : α → Except ε β}
    (same : ∀ a, x = .ok a → f a = g a) : (x >>= f) = (x >>= g) := by
  cases x with
  | error => rfl
  | ok a => exact same a rfl

/-- Closes an equation of two copies of one do-block whose changed calls were rewritten: the copies
differ in the names of their compiled matches alone. It walks both to their leaves (0.1 s of kernel
time; one `rfl` over the whole block = 88 s). -/
local macro "same_text" : tactic => `(tactic| (
  repeat' first
    | with_reducible rfl
    | (refine ite_congr rfl (fun _ => ?_) (fun _ => ?_))
    | (apply bind_congr
       intro _ _)
    | (split <;> try simp only [*])))

/-- Closes an equation of two copies of the close loop on a path that traps: each side is reduced to
its trap alone (one `rfl` between them costs the kernel 83 s: it compares the unreached passes). -/
local macro "both_trap" : tactic => `(tactic| (
  split <;> first
    | with_reducible rfl
    | exact (show _ = Except.error _ from rfl).trans rfl))

/-! ### Pure backend -/

section Pure

variable {st : State} {config : DevConfig.Config} {root : SealedRoot} {header : Value}

theorem apply_pure (inv : PureInv st) (rootIs : st.root = some root) :
    Fvapi.Store.DevRuntime.apply st config root header = applyFrozen st config root header := by
  obtain ⟨rootInv, -, grows⟩ := inv.driver root rootIs
  unfold Fvapi.Store.DevRuntime.apply Fvapi.Store.DevRuntime.applyWith applyFrozen
  shared_names
  simp only [FvapiProof.Store.A3Driver.root_parser rootInv, apply_decision rootInv grows] <;> rfl

theorem runBatch_pure (inv : PureInv st) (rootIs : st.root = some root) (commands : List Value) :
    Fvapi.Store.DevRuntime.runBatch st config root header commands =
      runBatchFrozen st config root header commands := by
  obtain ⟨rootInv, -, grows⟩ := inv.driver root rootIs
  unfold Fvapi.Store.DevRuntime.runBatch runBatchFrozen
  shared_names
  rw [batch_decision rootInv grows] <;> rfl

theorem batch_pure (inv : PureInv st) (rootIs : st.root = some root) :
    Fvapi.Store.DevRuntime.batch st config root header = batchFrozen st config root header := by
  unfold Fvapi.Store.DevRuntime.batch batchFrozen
  shared_names
  simp only [runBatch_pure inv rootIs] <;> rfl

theorem pureDrainPrefix_pure (inv : PureInv st) (rootIs : st.root = some root) (fuel : Nat) :
    ∀ selected, Fvapi.Store.DevRuntime.pureDrainPrefix fuel st config root selected =
      pureDrainPrefixFrozen fuel st config root selected := by
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro selected
    simp only [Fvapi.Store.DevRuntime.pureDrainPrefix, pureDrainPrefixFrozen,
      runBatch_pure inv rootIs, ih] <;> rfl

theorem drain_pure (inv : PureInv st) (rootIs : st.root = some root) (request : Option Value) :
    Fvapi.Store.DevRuntime.drain st config root header false request =
      drainFrozen st config root header false request := by
  unfold Fvapi.Store.DevRuntime.drain drainFrozen
  shared_names
  simp only [Bool.false_eq_true, ↓reduceIte, pureDrainPrefix_pure inv rootIs] <;> rfl

theorem closeQueue_pure (shape : FvapiSpec.Store.Formats.Sha256Output32) (n : Nat) :
    ∀ {st : State}, PureInv st →
      Fvapi.Store.DevRuntime.closeQueue n st = closeQueueFrozen n st := by
  induction n with
  | zero => intro st _; rfl
  | succ n ih =>
    intro st inv
    simp only [Fvapi.Store.DevRuntime.closeQueue, closeQueueFrozen, inv.model, Option.isSome_none]
    cases opened : st.opened with
    | false =>
      simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      cases st.config <;> cases st.root <;> both_trap
    | true =>
      simp only [not_true_eq_false, ↓reduceIte]
      cases st.config with
      | none => both_trap
      | some config =>
        cases rootIs : st.root with
        | none => both_trap
        | some root =>
          simp only [drain_pure inv rootIs]
          repeat' first
            | with_reducible rfl
            | (apply bind_congr
               intro _ _)
            | split
          rename_i ran _
          exact ih (drain_inv shape inv rootIs ((drain_pure inv rootIs _).trans ran))

theorem closeStore_pure (shape : FvapiSpec.Store.Formats.Sha256Output32) (inv : PureInv st) :
    Fvapi.Store.DevRuntime.closeStore st header = closeStoreFrozen st header := by
  unfold Fvapi.Store.DevRuntime.closeStore closeStoreFrozen
  shared_names
  rw [closeQueue_pure shape _ inv] <;> rfl

theorem dispatchOperation_pure (shape : FvapiSpec.Store.Formats.Sha256Output32) (inv : PureInv st)
    (frame : DevProtocol.Frame) :
    Fvapi.Store.DevRuntime.dispatchOperation .pure st frame =
      dispatchOperationFrozen .pure st frame := by
  unfold Fvapi.Store.DevRuntime.dispatchOperation dispatchOperationFrozen
  shared_names
  simp only [inv.model, Option.isSome_none, closeStore_pure shape inv]
  cases rootIs : st.root with
  | none => rfl
  | some root =>
    simp only [drain_pure inv rootIs, apply_pure inv rootIs, batch_pure inv rootIs]
    same_text

end Pure

/-! ### Model backend -/

section Model

variable {st : State} {config : DevConfig.Config} {root : SealedRoot}

theorem batchEvaluation_model (inv : ModelInv st) (cfgIs : st.config = some config)
    (opened : st.opened = true) (rootIs : st.root = some root) (commands : List Value)
    (operation : String) (tickets : List String) :
    Fvapi.Store.DevRuntime.batchEvaluation st config root commands operation tickets =
      batchEvaluationFrozen st config root commands operation tickets := by
  have cfg := inv.config config cfgIs
  unfold Fvapi.Store.DevRuntime.batchEvaluation batchEvaluationFrozen
  shared_names
  rw [demand_decision (inv.view.roots root rootIs) (inv.view.ready opened root rootIs).2
    ⟨cfg.clock, cfg.ids⟩] <;> rfl

theorem modelBatch_model (inv : ModelInv st) (cfgIs : st.config = some config)
    (opened : st.opened = true) (rootIs : st.root = some root) (header : Value) :
    Fvapi.Store.DevRuntime.modelBatch st config root header =
      modelBatchFrozen st config root header := by
  unfold Fvapi.Store.DevRuntime.modelBatch modelBatchFrozen
  shared_names
  simp only [batchEvaluation_model inv cfgIs opened rootIs] <;> rfl

theorem modelDrainPrefix_model (inv : ModelInv st) (cfgIs : st.config = some config)
    (opened : st.opened = true) (rootIs : st.root = some root) (request : Value) (fuel : Nat) :
    ∀ selected, Fvapi.Store.DevRuntime.modelDrainPrefix fuel st config root request selected =
      modelDrainPrefixFrozen fuel st config root request selected := by
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro selected
    simp only [Fvapi.Store.DevRuntime.modelDrainPrefix, modelDrainPrefixFrozen,
      batchEvaluation_model inv cfgIs opened rootIs, ih] <;> rfl

theorem drain_model (inv : ModelInv st) (cfgIs : st.config = some config)
    (opened : st.opened = true) (rootIs : st.root = some root) (header : Value)
    (request : Option Value) :
    Fvapi.Store.DevRuntime.drain st config root header true request =
      drainFrozen st config root header true request := by
  unfold Fvapi.Store.DevRuntime.drain drainFrozen
  shared_names
  simp only [↓reduceIte, modelDrainPrefix_model inv cfgIs opened rootIs] <;> rfl

theorem closeQueue_model (shape : FvapiSpec.Store.Formats.Sha256Output32) (n : Nat) :
    ∀ {st : State}, ModelInv st →
      Fvapi.Store.DevRuntime.closeQueue n st = closeQueueFrozen n st := by
  induction n with
  | zero => intro st _; rfl
  | succ n ih =>
    intro st inv
    simp only [Fvapi.Store.DevRuntime.closeQueue, closeQueueFrozen]
    cases opened : st.opened with
    | false =>
      simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      cases st.config <;> cases st.root <;> both_trap
    | true =>
      have modelSome : st.model.isSome = true := inv.rootModel (inv.view.present opened)
      simp only [modelSome, not_true_eq_false, ↓reduceIte]
      cases cfgIs : st.config with
      | none => both_trap
      | some config =>
        cases rootIs : st.root with
        | none => both_trap
        | some root =>
          simp only [drain_model inv cfgIs opened rootIs]
          repeat' first
            | with_reducible rfl
            | (apply bind_congr
               intro _ _)
            | split
          rename_i ran _
          exact ih (closeDrain_minv shape ((drain_model inv cfgIs opened rootIs _ _).trans ran)
            inv cfgIs opened rootIs)

theorem closeStore_model (shape : FvapiSpec.Store.Formats.Sha256Output32) (inv : ModelInv st)
    (header : Value) :
    Fvapi.Store.DevRuntime.closeStore st header = closeStoreFrozen st header := by
  unfold Fvapi.Store.DevRuntime.closeStore closeStoreFrozen
  shared_names
  rw [closeQueue_model shape _ inv] <;> rfl

/-- A resumed operation's finish may be replaced by one equal on every state the resume can
answer with. -/
theorem continue_congr (inv : ModelInv st) (header : Value)
    {f g : DevRuntime.Deferred → Response → Except Trap Response}
    (same : ∀ pending response, ModelInv response.state →
      f pending response = g pending response) :
    ModelOps.continueOperation st header f = ModelOps.continueOperation st header g := by
  unfold DevRuntime.ModelOps.continueOperation
  repeat' first
    | with_reducible rfl
    | (rw [same _ _ (resume_inv machineLaws inv.view (inv.pending _ ‹_›)
        (stopped_ok (inv.machine _ ‹_›)) ‹_›)])
    | (apply bind_congr
       intro _ _)
    | split

theorem dispatchOperation_model (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (inv : ModelInv st) (frame : DevProtocol.Frame) :
    Fvapi.Store.DevRuntime.dispatchOperation .model st frame =
      dispatchOperationFrozen .model st frame := by
  unfold Fvapi.Store.DevRuntime.dispatchOperation dispatchOperationFrozen
  shared_names
  have finish := continue_congr inv frame.header (f := fun pending response => do
      if textAt pending.request "op" = "close" ∧ textAt pending.header "op" = "drain" then
        Fvapi.Store.DevRuntime.closeStore response.state pending.request else pure response)
    (g := fun pending response => do
      if textAt pending.request "op" = "close" ∧ textAt pending.header "op" = "drain" then
        closeStoreFrozen response.state pending.request else pure response)
    fun pending response held => by simp only [closeStore_model shape held]
  simp only [closeStore_model shape inv, finish]
  cases cfgIs : st.config with
  | none => rfl
  | some config =>
    cases opened : st.opened with
    | false => rfl
    | true =>
      have modelSome : st.model.isSome = true := inv.rootModel (inv.view.present opened)
      cases rootIs : st.root with
      | none => rfl
      | some root =>
        simp only [modelSome, drain_model inv cfgIs opened rootIs,
          modelBatch_model inv cfgIs opened rootIs]
        same_text

end Model

/-! ### The whole session -/

section Session

/-- Pure backend: on every state the session reaches, one `dispatch` step = the frozen driver's,
whole response (state, reply) or trap. -/
theorem dispatch_pure (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : State}
    (reached : Reached st) (frame : DevProtocol.Frame) :
    DevRuntime.dispatch .pure st frame = dispatchFrozen .pure st frame := by
  have inv := reached_inv shape reached
  have dropped : PureInv { st with transfer := none } := pureInv_congr inv rfl rfl rfl rfl rfl
  have either : ∀ (c : Prop) [Decidable c],
      PureInv (if c then { st with transfer := none } else st) := fun c _ => by
    split
    · exact dropped
    · exact inv
  unfold DevRuntime.dispatch dispatchFrozen
  shared_names
  simp only [dispatchOperation_pure shape inv, dispatchOperation_pure shape (either _)] <;> rfl

/-- Model backend: the same, the paused operation's continuation, the forecast + the persistent
drain included. -/
theorem dispatch_model (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : State}
    (reached : ModelReached st) (frame : DevProtocol.Frame) :
    DevRuntime.dispatch .model st frame = dispatchFrozen .model st frame := by
  have inv := modelReached_inv shape reached
  have dropped : ModelInv { st with transfer := none } :=
    modelInv_congr inv rfl rfl rfl rfl rfl rfl rfl
  have either : ∀ (c : Prop) [Decidable c],
      ModelInv (if c then { st with transfer := none } else st) := fun c _ => by
    split
    · exact dropped
    · exact inv
  unfold DevRuntime.dispatch dispatchFrozen
  shared_names
  simp only [dispatchOperation_model shape inv, dispatchOperation_model shape (either _)] <;> rfl

/-- The states the frozen driver reaches from the empty state, transfer counters as in `Reached` +
`ModelReached`. -/
inductive FrozenReached (backend : Backend) : State → Prop
  | empty : FrozenReached backend {}
  | step {st : State} {frame : DevProtocol.Frame} {r : Response} (next : Nat) :
      FrozenReached backend st → dispatchFrozen backend st frame = .ok r →
      FrozenReached backend { r.state with transferNext := next }

theorem reached_pure (shape : FvapiSpec.Store.Formats.Sha256Output32) (st : State) :
    Reached st ↔ FrozenReached .pure st := by
  constructor
  · intro reached
    induction reached with
    | empty => exact .empty
    | step next prior ran ih => exact .step next ih ((dispatch_pure shape prior _).symm.trans ran)
  · intro reached
    induction reached with
    | empty => exact .empty
    | step next _ ran ih => exact .step next ih ((dispatch_pure shape ih _).trans ran)

theorem reached_model (shape : FvapiSpec.Store.Formats.Sha256Output32) (st : State) :
    ModelReached st ↔ FrozenReached .model st := by
  constructor
  · intro reached
    induction reached with
    | empty => exact .empty
    | step next prior ran ih => exact .step next ih ((dispatch_model shape prior _).symm.trans ran)
  · intro reached
    induction reached with
    | empty => exact .empty
    | step next _ ran ih => exact .step next ih ((dispatch_model shape ih _).trans ran)

/-- The streamed step the session loop runs (`DevRuntime.serve`), either backend. -/
theorem dispatchStreamed_pure (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : State}
    (reached : Reached st) (batch : Nat) (frame : DevProtocol.Frame) :
    DevRuntime.dispatchStreamed .pure batch st frame =
      dispatchStreamedFrozen .pure batch st frame := by
  unfold DevRuntime.dispatchStreamed dispatchStreamedFrozen
  shared_names
  rw [dispatch_pure shape reached] <;> rfl

theorem dispatchStreamed_model (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : State}
    (reached : ModelReached st) (batch : Nat) (frame : DevProtocol.Frame) :
    DevRuntime.dispatchStreamed .model batch st frame =
      dispatchStreamedFrozen .model batch st frame := by
  unfold DevRuntime.dispatchStreamed dispatchStreamedFrozen
  shared_names
  rw [dispatch_model shape reached] <;> rfl

end Session

/-! ### The configured policy's public relations, no law assumed -/

section Policy

open FvapiProof.Store.Model in
/-- The policy-dependent conjuncts of `SurfaceConforms` at the driver's own policy, both values of
`config.allow`: typed proposals, the checked single decision, the checked batch. (`SurfaceConforms`
itself carries `policy.Laws`, false when `config.allow` is true.) -/
theorem configured_surface (config : DevConfig.Config) (base : FvapiSpec.Store.PureSurface) :
    let surface := bindPublicFields config.policy (bindTypedFields config.policy base)
    FvapiSpec.Store.TypedProposalExactFor (allowPolicy config.allow) surface ∧
      FvapiSpec.Store.ApplyExactFor (allowPolicy config.allow) surface ∧
      FvapiSpec.Store.BatchExactFor (allowPolicy config.allow) surface :=
  have bridge := configBridge config
  ⟨typedFieldsExactLawless config.policy _ bridge base,
    publicFieldsExact config.policy _ bridge _,
    publicBatchFieldsExactLawless config.policy _ bridge _⟩

end Policy

#print axioms dispatch_pure
#print axioms dispatch_model
#print axioms dispatchStreamed_model
#print axioms reached_pure
#print axioms reached_model
#print axioms configured_surface

end FvapiProof.Store.FrozenDriver
