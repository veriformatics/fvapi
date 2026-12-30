import FvapiProof.Store.A3Driver
import FvapiProof.Store.StartupReplay
import Fvapi.Store.Opening
import FvapiProof.Store.Texts

open private Fvapi.Store.Startup.witness Fvapi.Store.Startup.replayEvents
  Fvapi.Store.Startup.replayGroup Fvapi.Store.Startup.replayGroups from FvapiRef.Store.Startup
open private Fvapi.Store.typedProposal from FvapiRef.Store.Apply

/-! C1b: the opening's replay = the reference's, from every valid genesis. Inside a group its
overlay = the one of an accepted prefix from the group's base (`A3Agrees`), over a root whose
indexes are exact for that base; a published group's indexes are exact for the next base. -/
namespace FvapiProof.Store.OpeningReplay

open Fvapi.Store Fvapi.Json
open FvapiProof.Store.N6Index FvapiProof.Store.K2Seal FvapiProof.Store.K2Index
  FvapiProof.Store.A2Points FvapiProof.Store.A3Agrees FvapiProof.Store.SectionDelta
open FvapiProof.Store.A3Positions (PositionsExact)
open FvapiProof.Store.A5Basis (BasisExact Stamped)
open FvapiProof.Store.A7Facts (FactsExact)
open FvapiSpec.StoreModel (toState)

/-! ### What the overlay answers -/

/-- A root whose indexes are exact for `base`. -/
structure Exact (root : SealedRoot) (base : State) : Prop where
  rows : RowExact root.rows base
  chunks : ChunksExact root.chunks base
  points : PointsExact root.points base
  facts : FactsExact root.points.facts base
  positions : PositionsExact root.positions base
  basis : BasisExact root.basisIdx base
  gens : GenExact root.gens base

def isKeyed (caller : String) (origin : Origin) : Bool :=
  origin.caller == caller && origin.kind == .request && origin.idempotency.isSome

/-- The replay inside a group from `base`. -/
structure Inside (root : SealedRoot) (base : State) (replay : Opening.Replay) : Prop where
  exact : Exact root base
  overlay : A3Inv root base replay.state replay.overlay
  keyed : ∀ caller, replay.keyed.get? caller = replay.state.origins.find? (isKeyed caller)

theorem Inside.valid {root : SealedRoot} {base : State} {replay : Opening.Replay}
    (inside : Inside root base replay) : (toState replay.state).Valid := inside.overlay.2.2.1

theorem Inside.agrees {root : SealedRoot} {base : State} {replay : Opening.Replay}
    (inside : Inside root base replay) :
    FvapiProof.Store.A0Seam.OracleAgrees (a3Oracle replay.state replay.overlay) replay.state :=
  a3Inv_agrees inside.exact.rows inside.exact.chunks inside.exact.points inside.exact.facts
    inside.exact.basis inside.exact.gens _ _ inside.overlay

theorem note_get (xs : List Origin) (keyed : Opening.KeyedOrigins) (caller : String) :
    (xs.foldl Opening.noteOrigin keyed).get? caller =
      (keyed.get? caller).or (xs.find? (isKeyed caller)) := by
  induction xs generalizing keyed with
  | nil => simp
  | cons origin rest ih =>
    rw [List.foldl_cons, ih, List.find?_cons]
    unfold Opening.noteOrigin
    cases request : (origin.kind == .request && origin.idempotency.isSome) with
    | false =>
      have other : isKeyed caller origin = false := by
        unfold isKeyed
        rw [Bool.and_assoc, request, Bool.and_false]
      simp [other]
    | true =>
      simp only [↓reduceIte, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insertIfNew,
        Std.LawfulEqCmp.compare_eq_iff_eq, Std.TreeMap.mem_iff_contains,
        Std.TreeMap.contains_eq_isSome_getElem?]
      by_cases same : origin.caller = caller
      · subst same
        have own : isKeyed origin.caller origin = true := by
          unfold isKeyed
          rw [Bool.and_assoc, request, beq_self_eq_true, Bool.and_true]
        rw [own]
        cases keyed[origin.caller]? <;> simp
      · have other : isKeyed caller origin = false := by
          unfold isKeyed
          rw [beq_eq_false_iff_ne.mpr same, Bool.false_and, Bool.false_and]
        simp [same, other]

/-- One accepted event keeps the replay inside its group. -/
theorem Inside.step {root : SealedRoot} {base next : State} {replay : Opening.Replay}
    (inside : Inside root base replay) (data : CandidateData)
    (grown : Appends replay.state next) (valid : (toState next).Valid)
    (stamped : Stamped replay.state next) : Inside root base (replay.step next data) where
  exact := inside.exact
  overlay := a3Inv_step inside.overlay grown valid stamped
  keyed caller := by
    obtain ⟨added, whole⟩ := grown.origins
    show (((next.origins.drop replay.state.origins.length).foldl Opening.noteOrigin
      replay.keyed)).get? caller = next.origins.find? (isKeyed caller)
    rw [note_get, inside.keyed, FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq,
      FvapiProof.Store.Hist.find?_eq, FvapiProof.Store.Hist.find?_eq, ← whole, List.drop_left,
      List.find?_append]

/-- What the witness reads = the reference's scans. -/
theorem Inside.seen {root : SealedRoot} {base : State} {replay : Opening.Replay}
    (inside : Inside root base replay) : replay.seen =
      { latestRow := latestRow replay.state
        latestRevision := latestEntryRevision replay.state
        generation := prefixGeneration replay.state replay.state.counters.operation
        keyed := fun caller => replay.state.origins.find? (isKeyed caller) } := by
  obtain ⟨overlay, grows, valid, stamped⟩ := inside.overlay
  obtain ⟨_, ctx⟩ := FvapiProof.Store.A5Basis.ctx_of inside.exact.basis stamped valid
  unfold Opening.Replay.seen
  rw [overlay]
  have rows : latestRowA3 (overlayOf root base replay.state) = latestRow replay.state :=
    funext fun caller => funext fun id =>
      latestRowA3_overlayOf inside.exact.rows grows.revisions caller id
  have entries : latestEntryRevisionA1 (overlayOf root base replay.state) =
      latestEntryRevision replay.state :=
    funext fun id => latestEntryRevisionA1_overlayOf inside.exact.chunks grows valid id
  have head : headGenerationA5 (overlayOf root base replay.state).basis replay.state =
      prefixGeneration replay.state replay.state.counters.operation := ctx.headGeneration
  rw [rows, entries, head, funext inside.keyed]

theorem heldContext_eq (state : State) (world : World) (effect : Value) :
    Opening.heldContext state world effect = Fvapi.Store.Startup.contextOf world effect := by
  unfold Opening.heldContext
  simp only [FvapiProof.Store.Texts.heldActor_eq]
  cases Fvapi.Store.Startup.contextOf world effect <;> rfl

theorem witness_eq (state : State) (world : World) (effect : Value) :
    Opening.witness
        { latestRow := latestRow state
          latestRevision := latestEntryRevision state
          generation := prefixGeneration state state.counters.operation
          keyed := fun caller => state.origins.find? (isKeyed caller) } state world effect =
      Fvapi.Store.Startup.witness state world effect := by
  unfold Opening.witness Fvapi.Store.Startup.witness
  simp only [heldContext_eq]
  rfl

/-! ### The replay -/

/-- What the reference's replay returns. -/
def plain (replay : Opening.Replay) : State × CandidateData := (replay.state, replay.data)

theorem Inside.typed {root : SealedRoot} {base : State} {replay : Opening.Replay}
    (inside : Inside root base replay) (command : Command) (facts : Facts) :
    typedProposalBy (a3Oracle replay.state replay.overlay) structuralPolicy replay.state command
        facts = Fvapi.Store.typedProposal structuralPolicy replay.state command facts :=
  FvapiProof.Store.A0Seam.typedProposalBy_agrees inside.agrees _ _ _

theorem Inside.accepted {root : SealedRoot} {base next : State} {replay : Opening.Replay}
    (inside : Inside root base replay) {command : Command} {facts : Facts} {result : Result}
    {remaining : List Entropy} (data : CandidateData)
    (typed : Fvapi.Store.typedProposal structuralPolicy replay.state command facts =
      (next, .ok result, remaining)) : Inside root base (replay.step next data) := by
  have grows := typedProposal_appends structuralPolicy replay.state command facts
  have stays := FvapiProof.Store.K7Chain.typedProposal_valid structuralPolicy _
    FvapiProof.Store.StartupReplay.structuralBridge (command := command) inside.valid
    (FvapiProof.Store.K7Chain.facts_valid_of_ok typed)
  have shape := FvapiProof.Store.K7Step.typedProposal_shape structuralPolicy replay.state command
    facts
  rw [typed] at grows stays shape
  exact inside.step data grows stays (FvapiProof.Store.A5Basis.stamped_of_shape shape)

theorem events_eq (world : World) {root : SealedRoot} {base : State} :
    ∀ (values : List Value) (replay : Opening.Replay), Inside root base replay →
      (Opening.replayEvents world replay values).map plain =
          Fvapi.Store.Startup.replayEvents world replay.state replay.data values ∧
        ∀ after, Opening.replayEvents world replay values = .ok after → Inside root base after := by
  intro values
  induction values with
  | nil =>
    intro replay inside
    refine ⟨rfl, fun after ran => ?_⟩
    cases ran
    exact inside
  | cons value rest ih =>
    intro replay inside
    unfold Opening.replayEvents Fvapi.Store.Startup.replayEvents
    rw [inside.seen, witness_eq]
    cases Fvapi.Store.Startup.bindEffect replay.state world replay.data value with
    | error error => exact ⟨rfl, fun _ ran => by cases ran⟩
    | ok data =>
      cases Fvapi.Store.Startup.witness replay.state world value with
      | error error => exact ⟨rfl, fun _ ran => by cases ran⟩
      | ok found =>
        obtain ⟨command, facts⟩ := found
        simp only [bind, Except.bind, inside.typed, Fvapi.Store.replayTyped]
        rcases typed : Fvapi.Store.typedProposal structuralPolicy replay.state command facts with
          ⟨next, result, remaining⟩
        cases result with
        | error error => exact ⟨rfl, fun _ ran => by cases ran⟩
        | ok result =>
          dsimp only
          by_cases counted : next.counters.operation = replay.state.counters.operation + 1
          case neg =>
            simp only [ne_eq, counted, not_false_eq_true, ↓reduceIte]
            exact ⟨rfl, fun _ ran => by cases ran⟩
          simp only [ne_eq, counted, not_true_eq_false, ↓reduceIte]
          cases next.authority.getLast? with
          | none => exact ⟨rfl, fun _ ran => by cases ran⟩
          | some event =>
            simp only [Fvapi.Store.Startup.required]
            by_cases encoded : eventValue data.address event = value
            case neg =>
              simp only [encoded, not_false_eq_true, ↓reduceIte]
              exact ⟨rfl, fun _ ran => by cases ran⟩
            simp only [encoded, not_true_eq_false, ↓reduceIte]
            exact ih _ (inside.accepted data typed)

/-! ### Groups -/

/-- The root whose indexes are the ones of `next`: `root`'s extended by the published group. -/
def committed (root : SealedRoot) (base next : State) : SealedRoot :=
  let delta := StateDelta.of base next
  let fresh := next.authority.drop base.authority.length
  { root with
    rows := root.rows.extend delta.revisions
    chunks := root.chunks.extend base next
    positions := root.positions.extend delta.revisions
    points := root.points.extend delta
    basisIdx := (root.basisIdx.extend fresh).withHead next
    gens := root.gens.extend fresh }

theorem Exact.committed {root : SealedRoot} {base next : State} (exact : Exact root base)
    (grown : Appends base next) (valid : (toState next).Valid)
    (shape : FvapiProof.Store.A5Basis.SealShape base next) :
    Exact (committed root base next) next where
  rows := rowExact_extend exact.rows grown.revisions
  chunks := sidecar_extend grown.grows valid exact.chunks
  points := pointsExact_extend exact.points grown.origins grown.answers grown.entries
    grown.deliveries
  facts := FvapiProof.Store.A7Facts.factsExact_extend exact.facts grown.revisions valid
  positions := FvapiProof.Store.A3Positions.positionsExact_extend exact.positions grown.revisions
  basis := FvapiProof.Store.A5Basis.basisExact_seal exact.basis shape
  gens := genExact_extend exact.gens grown.authority

/-- A published group starts the next one. -/
theorem Inside.publish {root : SealedRoot} {before replay : Opening.Replay}
    (start : Inside root before.state before) (inside : Inside root before.state replay)
    (filled : before.state.counters.operation < replay.state.counters.operation)
    (room : before.state.generation < maxNumber) :
    let next := { replay.state with generation := before.state.generation + 1 }
    Inside (committed root before.state next) next (replay.publish before next) := by
  intro next
  obtain ⟨overlay, grows, valid, stamped⟩ := inside.overlay
  have grown : Appends before.state next := ⟨grows.entries, grows.origins, grows.revisions,
    grows.audits, grows.answers, grows.admissions, grows.deliveries, grows.descriptors,
    grows.authority⟩
  have nextValid : (toState next).Valid :=
    FvapiProof.Store.Model.validGeneration valid _ room
  have shape : FvapiProof.Store.A5Basis.SealShape before.state next := by
    obtain ⟨added, authority, _, operation, stamps⟩ := stamped
    refine .inr ⟨rfl, added, ?_, authority, stamps⟩
    intro empty
    rw [empty] at operation
    simp only [List.length_nil, Nat.add_zero] at operation
    omega
  refine ⟨start.exact.committed grown nextValid shape, ?_, inside.keyed⟩
  have own : (replay.publish before next).overlay =
      A3Overlay.ofRoot (committed root before.state next) := by
    have old : before.overlay = A3Overlay.ofRoot root := by
      rw [start.overlay.1, overlayOf_self]
    have miss := overlay_openMiss root before.state replay.state
    have idem := overlay_idempotency root before.state replay.state
    have heads := overlay_entryHeads root before.state replay.state
    unfold Opening.Replay.publish
    dsimp only
    rw [old, overlay]
    unfold A3Overlay.ofRoot committed
    dsimp only
    rw [miss, idem, heads]
    rfl
  rw [own]
  exact a3Inv_start _ nextValid

theorem events_count (world : World) : ∀ (values : List Value) (state after : State)
    (data data' : CandidateData),
    Fvapi.Store.Startup.replayEvents world state data values = .ok (after, data') →
      (toState state).Valid →
      after.counters.operation = state.counters.operation + values.length := by
  intro values state after data data' ran valid
  obtain ⟨_, _, _, _, _, count, _⟩ :=
    FvapiProof.Store.StartupReplay.replayEvents_sound world values state after data data' valid ran
  exact count

theorem group_eq (world : World) {root : SealedRoot} {before : Opening.Replay}
    (start : Inside root before.state before) {values : List Value} (filled : values ≠ []) :
    (Opening.replayGroup world before values).map plain =
        Fvapi.Store.Startup.replayGroup world before.state before.data values ∧
      ∀ after, Opening.replayGroup world before values = .ok after →
        ∃ root, Inside root after.state after := by
  obtain ⟨same, inside⟩ := events_eq world values before start
  unfold Opening.replayGroup Fvapi.Store.Startup.replayGroup
  rw [← same]
  cases ran : Opening.replayEvents world before values with
  | error error => exact ⟨rfl, fun _ ran => by cases ran⟩
  | ok replay =>
    have within := inside replay ran
    rw [ran] at same
    have count := events_count world values _ _ _ _ same.symm start.valid
    have positive : 0 < values.length := List.length_pos_iff.mpr filled
    simp only [bind, Except.bind, Except.map, plain]
    by_cases room : before.state.generation < maxNumber
    · simp only [room, ↓reduceIte, pure, Except.pure]
      refine ⟨rfl, fun after ran => ?_⟩
      cases ran
      refine ⟨_, start.publish within ?_ room⟩
      change replay.state.counters.operation = _ at count
      omega
    · simp only [room, ↓reduceIte]
      exact ⟨rfl, fun _ ran => by cases ran⟩

theorem groups_eq (world : World) : ∀ (fuel : Nat) (values : List Value)
    (replay : Opening.Replay) (root : SealedRoot), Inside root replay.state replay →
    (Opening.replayGroups world fuel replay values).map plain =
      Fvapi.Store.Startup.replayGroups world fuel replay.state replay.data values := by
  intro fuel
  induction fuel with
  | zero =>
    intro values replay root _
    cases values <;> rfl
  | succ fuel ih =>
    intro values replay root inside
    cases values with
    | nil => rfl
    | cons value rest =>
      unfold Opening.replayGroups Fvapi.Store.Startup.replayGroups
      dsimp only
      by_cases next : numberAt value "generation" = replay.state.generation + 1
      case neg =>
        simp only [ne_eq, next, not_false_eq_true, ↓reduceIte]
        rfl
      simp only [ne_eq, next, not_true_eq_false, ↓reduceIte]
      obtain ⟨same, inner⟩ := group_eq world inside (values := value :: rest.takeWhile fun v =>
        numberAt v "generation" == replay.state.generation + 1) (by simp)
      rw [← same]
      cases ran : Opening.replayGroup world replay (value :: rest.takeWhile fun v =>
          numberAt v "generation" == replay.state.generation + 1) with
      | error error => rfl
      | ok after =>
        obtain ⟨_, later⟩ := inner after ran
        simp only [bind, Except.bind, Except.map, plain]
        by_cases published : after.state.generation = replay.state.generation + 1
        case neg =>
          simp only [published, not_false_eq_true, ↓reduceIte]
          rfl
        simp only [published, not_true_eq_false, ↓reduceIte]
        exact ih _ after _ later

/-! ### Genesis -/

/-- No index holds anything. -/
def bare (state : State) : SealedRoot := {
  state
  data := {}
  layout := ⟨⟨.authority, 0, 0, none⟩, ⟨.requests, 0, 0, none⟩, ⟨.answers, 0, 0, none⟩,
    ⟨.changes, 0, 0, none⟩, {}⟩
  reference := ⟨.generation, ⟨""⟩, 0⟩
  current := .empty
  frozenSelected := []
  live := {} }

theorem genesis_exact (store founder : String) :
    Exact (bare { store, founder, generation := 0, counters := {} })
      { store, founder, generation := 0, counters := {} } where
  rows := rowExact_empty rfl
  chunks kind := by
    have none_ := index_nil (s := { store, founder, generation := 0, counters := {} }) rfl rfl rfl
      kind
    refine ⟨?_, ?_⟩
    · cases kind <;> exact shape_empty
    · rw [none_]
      cases kind <;> simp [bare, IndexSidecar.get, IndexChunks.flatten, empty_toList]
  points := pointsExact_empty rfl rfl rfl rfl
  facts := FvapiProof.Store.A7Facts.factsExact_empty rfl
  positions := FvapiProof.Store.A3Positions.positionsExact_empty rfl
  basis := ⟨rfl, rfl⟩
  gens := genExact_empty rfl

/-- The replay from genesis = the reference's. -/
theorem replay_eq (world : World) (fuel : Nat) (store founder : String) (data : CandidateData)
    (values : List Value)
    (valid : (toState { store, founder, generation := 0, counters := {} }).Valid) :
    (Opening.replayGroups world fuel
        { state := { store, founder, generation := 0, counters := {} }, data } values).map plain =
      Fvapi.Store.Startup.replayGroups world fuel
        { store, founder, generation := 0, counters := {} } data values :=
  groups_eq world fuel values _ _
    ⟨genesis_exact store founder, a3Inv_start _ valid, fun _ => by
      simp [Hist.find?, Hist.findScan, Hist.empty]⟩

end FvapiProof.Store.OpeningReplay
