import FvapiProof.Store.StartupViews

open private Fvapi.Store.Startup.graph Fvapi.Store.Startup.required Fvapi.Store.Startup.record
  Fvapi.Store.Startup.historyValues Fvapi.Store.Startup.contextOf
  Fvapi.Store.Startup.appendedAttempt Fvapi.Store.Startup.attemptAt Fvapi.Store.Startup.witness
  Fvapi.Store.Startup.bindMember Fvapi.Store.Startup.bindReceipt
  Fvapi.Store.Startup.bindDescriptor Fvapi.Store.Startup.bindEffect
  Fvapi.Store.Startup.replayEvents Fvapi.Store.Startup.replayGroup
  Fvapi.Store.Startup.replayGroups Fvapi.Store.Startup.history Fvapi.Store.Startup.chunkOccupancy
  Fvapi.Store.Startup.view Fvapi.Store.Startup.reconstruct Fvapi.Store.Startup.retainCache
  from Fvapi.Store.Startup

/-! S3 E1: after a successful closure visit, every `reconstruct` failure is `corrupt(graph)`
(the reviewed `Reconstructed.invalid` error). -/
namespace FvapiProof.Store.StartupErrors

open Fvapi.Store Fvapi.Json

/-- A computation whose only failure is `corrupt(graph)`. -/
def GraphOnly {α : Type} (r : Except ReadError α) : Prop :=
  ∀ e, r = .error e → e = .corrupt .graph

theorem graphOnly_ok {α : Type} (a : α) : GraphOnly (.ok a : Except ReadError α) := by
  intro e failed
  cases failed

theorem graphOnly_pure {α : Type} (a : α) : GraphOnly (pure a : Except ReadError α) := by
  intro e failed
  cases failed

theorem graphOnly_graph {α : Type} :
    GraphOnly (Fvapi.Store.Startup.graph : Except ReadError α) := by
  intro e failed
  simp only [Fvapi.Store.Startup.graph, Except.error.injEq] at failed
  exact failed.symm

theorem graphOnly_bind {α β : Type} {r : Except ReadError α} {f : α → Except ReadError β}
    (first : GraphOnly r) (rest : ∀ a, r = .ok a → GraphOnly (f a)) : GraphOnly (r >>= f) := by
  intro e failed
  cases hr : r with
  | error e' =>
    rw [hr] at failed
    simp only [bind, Except.bind, Except.error.injEq] at failed
    subst failed
    exact first _ hr
  | ok a =>
    rw [hr] at failed
    exact rest a hr e failed

theorem graphOnly_guard {β : Type} {c : Prop} [Decidable c] {k : PUnit → Except ReadError β}
    (rest : ¬c → GraphOnly (k ())) :
    GraphOnly (have jp := k; if c then Fvapi.Store.Startup.graph >>= jp else jp ()) := by
  by_cases yes : c
  · simp only [yes, reduceIte]
    exact graphOnly_bind graphOnly_graph (fun _ bad => by simp [Fvapi.Store.Startup.graph] at bad)
  · simp only [yes, reduceIte]
    exact rest yes

theorem graphOnly_required {α : Type} (o : Option α) :
    GraphOnly (Fvapi.Store.Startup.required o) := by
  cases o with
  | none => exact graphOnly_graph
  | some a => exact graphOnly_ok a

theorem graphOnly_record (world : World) (value : Value) (kind : Kind) :
    GraphOnly (Fvapi.Store.Startup.record world value kind) := by
  intro e failed
  unfold Fvapi.Store.Startup.record at failed
  split at failed
  · split at failed
    · simpa [Fvapi.Store.Startup.graph] using failed.symm
    · rename_i reference _ _
      cases recorded : world.records reference with
      | none =>
        simp only [recorded, Fvapi.Store.Startup.required, Fvapi.Store.Startup.graph, bind,
          Except.bind, Except.error.injEq] at failed
        exact failed.symm
      | some payload =>
        simp [recorded, Fvapi.Store.Startup.required, bind, Except.bind, pure,
          Except.pure] at failed
  · simpa [Fvapi.Store.Startup.graph] using failed.symm

theorem graphOnly_bindData (data : CandidateData) (logical : LogicalRef)
    (reference : AnyRecordRef) : GraphOnly (data.bind logical reference) := by
  intro e failed
  unfold CandidateData.bind at failed
  dsimp only at failed
  split at failed
  · split at failed
    · cases failed
    · simp only [Except.error.injEq] at failed
      exact failed.symm
  · cases failed


/-- Decompose a do-block into graph-only leaves. -/
macro "graph_only" : tactic => `(tactic| repeat (first
  | exact graphOnly_ok _
  | exact graphOnly_pure _
  | exact graphOnly_graph
  | exact graphOnly_required _
  | exact graphOnly_record _ _ _
  | exact graphOnly_bindData _ _ _
  | (apply graphOnly_guard; intro _)
  | (apply graphOnly_bind <;> intros)
  | split
  | dsimp only))

theorem graphOnly_bindMember (world : World) (data : CandidateData) (effect : Value)
    (name : String) (kind : Kind) (logical : Value → LogicalRef) :
    GraphOnly (Fvapi.Store.Startup.bindMember world data effect name kind logical) := by
  unfold Fvapi.Store.Startup.bindMember
  graph_only

theorem graphOnly_bindReceipt (world : World) (data : CandidateData) (effect : Value) :
    GraphOnly (Fvapi.Store.Startup.bindReceipt world data effect) := by
  unfold Fvapi.Store.Startup.bindReceipt
  graph_only

theorem graphOnly_bindDescriptor (data : CandidateData) (effect : Value) :
    GraphOnly (Fvapi.Store.Startup.bindDescriptor data effect) := by
  unfold Fvapi.Store.Startup.bindDescriptor
  graph_only

theorem graphOnly_bindEffect (state : State) (world : World) (data : CandidateData)
    (effect : Value) : GraphOnly (Fvapi.Store.Startup.bindEffect state world data effect) := by
  unfold Fvapi.Store.Startup.bindEffect
  refine graphOnly_bind (graphOnly_bindMember _ _ _ _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_bindMember _ _ _ _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_bindMember _ _ _ _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_bindMember _ _ _ _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_bindMember _ _ _ _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_bindReceipt _ _ _) fun _ _ => ?_
  exact graphOnly_bindDescriptor _ _

theorem graphOnly_historyValues (world : World) (head : Value) (stream : Stream) :
    GraphOnly (Fvapi.Store.Startup.historyValues world head stream) := by
  unfold Fvapi.Store.Startup.historyValues
  graph_only

theorem graphOnly_contextOf (world : World) (effect : Value) :
    GraphOnly (Fvapi.Store.Startup.contextOf world effect) := by
  unfold Fvapi.Store.Startup.contextOf
  graph_only

theorem graphOnly_appendedAttempt (world : World) (old : Row) (payload : Value) :
    GraphOnly (Fvapi.Store.Startup.appendedAttempt world old payload) := by
  unfold Fvapi.Store.Startup.appendedAttempt
  refine graphOnly_bind (graphOnly_historyValues _ _ _) fun _ _ => ?_
  graph_only

theorem graphOnly_attemptAt (world : World) (reference : Option Value) :
    GraphOnly (Fvapi.Store.Startup.attemptAt world reference) := by
  unfold Fvapi.Store.Startup.attemptAt
  graph_only


macro "graph_only_witness" : tactic => `(tactic| repeat (first
  | exact graphOnly_ok _
  | exact graphOnly_pure _
  | exact graphOnly_graph
  | exact graphOnly_required _
  | exact graphOnly_record _ _ _
  | exact graphOnly_contextOf _ _
  | exact graphOnly_appendedAttempt _ _ _
  | exact graphOnly_attemptAt _ _
  | (apply graphOnly_guard; intro _)
  | (apply graphOnly_bind <;> intros)
  | split
  | dsimp only))

set_option maxHeartbeats 4000000 in
theorem graphOnly_witness (state : State) (world : World) (effect : Value) :
    GraphOnly (Fvapi.Store.Startup.witness state world effect) := by
  unfold Fvapi.Store.Startup.witness
  graph_only_witness

theorem graphOnly_replayEvents (world : World) :
    ∀ (values : List Value) (working : State) (data : CandidateData),
      GraphOnly (Fvapi.Store.Startup.replayEvents world working data values)
  | [], working, data => by
    unfold Fvapi.Store.Startup.replayEvents
    exact graphOnly_ok _
  | value :: rest, working, data => by
    unfold Fvapi.Store.Startup.replayEvents
    refine graphOnly_bind (graphOnly_bindEffect _ _ _ _) fun _ _ => ?_
    refine graphOnly_bind (graphOnly_witness _ _ _) fun _ _ => ?_
    repeat (first
      | exact graphOnly_replayEvents world rest _ _
      | exact graphOnly_ok _
      | exact graphOnly_pure _
      | exact graphOnly_graph
      | exact graphOnly_required _
      | (apply graphOnly_guard; intro _)
      | (apply graphOnly_bind <;> intros)
      | split
      | dsimp only)

theorem graphOnly_replayGroup (world : World) (before : State) (initial : CandidateData)
    (values : List Value) :
    GraphOnly (Fvapi.Store.Startup.replayGroup world before initial values) := by
  unfold Fvapi.Store.Startup.replayGroup
  refine graphOnly_bind (graphOnly_replayEvents _ _ _ _) fun _ _ => ?_
  graph_only

theorem graphOnly_replayGroups (world : World) :
    ∀ (fuel : Nat) (state : State) (data : CandidateData) (values : List Value),
      GraphOnly (Fvapi.Store.Startup.replayGroups world fuel state data values)
  | _, state, data, [] => by
    unfold Fvapi.Store.Startup.replayGroups
    exact graphOnly_ok _
  | 0, _, _, _ :: _ => by
    unfold Fvapi.Store.Startup.replayGroups
    exact graphOnly_graph
  | fuel + 1, state, data, value :: rest => by
    unfold Fvapi.Store.Startup.replayGroups
    repeat (first
      | exact graphOnly_replayGroups world fuel _ _ _
      | exact graphOnly_replayGroup _ _ _ _
      | exact graphOnly_ok _
      | exact graphOnly_pure _
      | exact graphOnly_graph
      | (apply graphOnly_guard; intro _)
      | (apply graphOnly_bind <;> intros)
      | split
      | dsimp only)

theorem graphOnly_history (state : State) (world : World) (head : Value) (stream : Stream)
    (items : List Value) :
    GraphOnly (Fvapi.Store.Startup.history state world head stream items) := by
  unfold Fvapi.Store.Startup.history
  graph_only

theorem graphOnly_chunkOccupancy (world : World) (head : Value) (kind : IndexKind) :
    GraphOnly (Fvapi.Store.Startup.chunkOccupancy world head kind) := by
  unfold Fvapi.Store.Startup.chunkOccupancy
  graph_only

theorem graphOnly_view (limits : Limits) (state : State) (data : CandidateData) (world : World)
    (kind : IndexKind) (value : Value) :
    GraphOnly (Fvapi.Store.Startup.view limits state data world kind value) := by
  unfold Fvapi.Store.Startup.view
  repeat (first
    | exact graphOnly_ok _
    | exact graphOnly_pure _
    | exact graphOnly_graph
    | exact graphOnly_required _
    | exact graphOnly_record _ _ _
    | exact graphOnly_history _ _ _ _ _
    | exact graphOnly_chunkOccupancy _ _ _
    | (apply graphOnly_guard; intro _)
    | (apply graphOnly_bind <;> intros)
    | split
    | dsimp only)


theorem graphOnly_of_ok {α : Type} {r : Except ReadError α} {a : α} (done : r = .ok a) :
    GraphOnly r := by
  intro e failed
  rw [done] at failed
  cases failed

theorem graphOnly_forIn {α β : Type} (f : α → β → Except ReadError (ForInStep β))
    (each : ∀ x acc, GraphOnly (f x acc)) :
    ∀ (xs : List α) (init : β), GraphOnly (forIn xs init f)
  | [], init => by
    simp only [List.forIn_nil]
    exact graphOnly_pure _
  | x :: rest, init => by
    rw [List.forIn_cons]
    refine graphOnly_bind (each x init) fun step _ => ?_
    cases step with
    | done b => exact graphOnly_pure _
    | yield b => exact graphOnly_forIn f each rest b

/-- E1: after `retainCache` succeeds (every successful Visit cache, C1), `reconstruct` fails only
with `corrupt(graph)`. -/
theorem graphOnly_reconstruct (hash : Hash) (limits : Limits) (current generation : Value)
    (root : AnyRecordRef) (cache : ReadCache) (selected : List ObjectKey) {initial : CandidateData}
    (retained : Fvapi.Store.Startup.retainCache hash cache = .ok initial) :
    GraphOnly (Fvapi.Store.Startup.reconstruct hash limits current generation root cache
      selected) := by
  unfold Fvapi.Store.Startup.reconstruct
  refine graphOnly_guard fun _ => ?_
  refine graphOnly_bind (graphOnly_historyValues _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_of_ok retained) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_replayGroups _ _ _ _ _) fun ⟨_, _⟩ _ => ?_
  refine graphOnly_guard fun _ => ?_
  refine graphOnly_guard fun _ => ?_
  refine graphOnly_guard fun _ => ?_
  refine graphOnly_guard fun _ => ?_
  refine graphOnly_guard fun _ => ?_
  refine graphOnly_guard fun _ => ?_
  refine graphOnly_bind (graphOnly_history _ _ _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_history _ _ _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_history _ _ _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_history _ _ _ _ _) fun _ _ => ?_
  refine graphOnly_bind (graphOnly_forIn _ (fun _ _ =>
    graphOnly_bind (graphOnly_view _ _ _ _ _ _) fun _ _ => graphOnly_pure _) _ _) fun _ _ => ?_
  exact graphOnly_pure _

#print axioms graphOnly_reconstruct

#print axioms graphOnly_record

end FvapiProof.Store.StartupErrors
