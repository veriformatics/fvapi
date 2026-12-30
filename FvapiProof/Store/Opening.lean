import FvapiProof.Store.F2Startup
import FvapiProof.Store.OpeningKept
import FvapiProof.Store.OpeningReplay
import FvapiProof.Store.StartupSound

open private Fvapi.Store.Startup.replayGroups Fvapi.Store.Startup.history Fvapi.Store.Startup.view
  Fvapi.Store.Startup.sidecars Fvapi.Store.Startup.reconstruct from FvapiRef.Store.Startup

/-! C1b: the shipped opening = its reference (`startupBegin`, `startupResume`): the same demands,
result + reads on every suspension of a generation root, which is what `openingBegin` starts. -/
namespace FvapiProof.Store.Opening

open Fvapi.Store Fvapi.Json
open FvapiProof.Store.OpeningKeys
open FvapiSpec.StoreModel (toState)

theorem history_eq (state : State) (world : World) (head : Value) (stream : Stream)
    (items : List Value) :
    Opening.history (Opening.StateKeys.of state) world head stream items =
      Fvapi.Store.Startup.history state world head stream items := by
  unfold Opening.history Fvapi.Store.Startup.history
  rw [generation_eq, FvapiProof.Store.N6Chain.historyHeadBy_frozen]

theorem view_eq (limits : Limits) (state : State) (data : CandidateData) (world : World)
    (kind : IndexKind) (value : Value) :
    Opening.view limits (Opening.StateKeys.of state) state data world kind value =
      Fvapi.Store.Startup.view limits state data world kind value := by
  unfold Opening.view Fvapi.Store.Startup.view
  simp only [history_eq, restrictKeyed_eq]
  rfl

theorem sidecars_eq (state : State) (world : World) (views : IndexViews) :
    Opening.sidecars (Opening.StateKeys.of state) state world views =
      Fvapi.Store.Startup.sidecars state world views := by
  unfold Opening.sidecars Fvapi.Store.Startup.sidecars
  simp only [generation_eq, FvapiProof.Store.N6Chain.historyHeadBy_frozen, coveredChunks_eq]
  rfl

theorem reconstruct_eq (hash : Hash) (limits : Limits) (current generation : Value)
    (root : AnyRecordRef) (cache : ReadCache) (texts : Texts) (selected : List ObjectKey)
    (valid : (toState (FvapiProof.Store.StartupSound.genesisOf generation)).Valid) :
    Opening.reconstruct hash limits current generation root
        (Fvapi.Store.Startup.retainCache hash cache) (cache.map (Opening.visited texts none))
        (cacheWorld cache) selected =
      Fvapi.Store.Startup.reconstruct hash limits current generation root cache selected := by
  unfold Opening.reconstruct Fvapi.Store.Startup.reconstruct
  by_cases proper : limits.Valid
  case neg => simp only [proper, not_false_eq_true, ↓reduceIte]; rfl
  simp only [proper, not_true_eq_false, ↓reduceIte]
  cases Fvapi.Store.Startup.historyValues (cacheWorld cache) (field generation "authority")
      .authority with
  | error error => rfl
  | ok values =>
    cases Fvapi.Store.Startup.retainCache hash cache with
    | error error => rfl
    | ok initial =>
      simp only [bind, Except.bind]
      rw [← FvapiProof.Store.OpeningReplay.replay_eq (cacheWorld cache) values.length _ _ initial
        values valid]
      cases Opening.replayGroups (cacheWorld cache) values.length
          { state := FvapiProof.Store.StartupSound.genesisOf generation, data := initial }
          values with
      | error error => rfl
      | ok replay =>
        have meanings : (Opening.StateKeys.of replay.state).meaning replay.state.founder
            replay.data.address (cacheWorld cache) =
              logicalMeaning replay.state replay.data.address (cacheWorld cache) :=
          funext (meaning_eq _ _ _)
        simp only [Except.map, FvapiProof.Store.OpeningReplay.plain, deliveriesExact_eq,
          records_valid, history_eq, view_eq, sidecars_eq, meanings, live_eq]
        cases cross : cache.all (recordCrossValid hash replay.state (cacheWorld cache)) with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          repeat' split
          all_goals rfl
        | true =>
          simp only [Bool.true_and, not_true_eq_false, ↓reduceIte]
          rfl

theorem genesis_valid {cache : ReadCache} {root : AnyRecordRef} {generation : Value}
    (kind : root.kind = .generation) (found : (cacheWorld cache).records root = some generation) :
    (toState (FvapiProof.Store.StartupSound.genesisOf generation)).Valid := by
  have admissible := FvapiProof.Store.Formats.cache_world_payload_valid cache root generation found
  rw [kind] at admissible
  have identity := FvapiProof.Store.StartupIdentity.generation_identity generation
    ((FvapiProof.Store.Formats.payload_admissible _ generation).mp admissible)
  exact FvapiProof.Store.Model.Authority.genesisValid _ _
    (by simpa only [FvapiProof.Store.Formats.text_equal] using identity.1)
    (by simpa only [FvapiProof.Store.Formats.text_equal] using identity.2)

theorem afterVisit_eq (hash : Hash) (limits : Limits) (current : Value) {root : AnyRecordRef}
    (loaded : Except ReadError ReadCache) (kept : Array (Option Known))
    (reads : List ObjectKey) (kind : root.kind = .generation) :
    Opening.afterVisit hash limits current root loaded kept reads =
      ((Startup.afterVisit hash limits current root loaded reads).1,
        (Startup.afterVisit hash limits current root loaded reads).2.1) := by
  unfold Opening.afterVisit Startup.afterVisit
  cases loaded with
  | error error => rfl
  | ok cache =>
    dsimp only
    rw [FvapiProof.Store.OpeningKept.retain_eq, FvapiProof.Store.OpeningKept.seen_eq, world_eq]
    cases found : (cacheWorld cache).records root with
    | none => rfl
    | some generation =>
      dsimp only
      rw [reconstruct_eq hash limits current generation root cache _ reads
        (genesis_valid kind found)]
      split <;> rfl

/-- The shipped step = the reference's on every suspension of a generation root. -/
theorem openingResume_eq (hash : Hash) (limits : Limits)
    (acquired : ObjectKey → Option SourceRead) {suspended : StartupSuspended}
    (kind : suspended.root.kind = .generation) :
    openingResume hash limits acquired suspended =
      startupResume hash limits acquired suspended := by
  unfold openingResume startupResume
  cases traverseUntil hash acquired suspended.traversal.fuel suspended.traversal.cache
      suspended.traversal.kept suspended.traversal.tasks suspended.traversal.readsRev with
  | need key traversal => rfl
  | done result kept =>
    dsimp only
    rw [afterVisit_eq hash limits suspended.current _ _ _ kind]

/-- The shipped start = the reference's, always. -/
theorem openingBegin_eq (hash : Hash) (limits : Limits) (current : Bytes)
    (acquired : ObjectKey → Option SourceRead) :
    openingBegin hash limits current acquired = startupBegin hash limits current acquired := by
  unfold openingBegin startupBegin
  cases decoded : decodeCurrent current with
  | error error => rfl
  | ok value =>
    dsimp only
    cases chosen : objectRefOf (field value "generation") with
    | none => rfl
    | some reference => cases reference with
      | blob => rfl
      | record root =>
        exact openingResume_eq hash limits acquired
          (FvapiProof.Store.F2Startup.current_root_kind decoded chosen)

/-! ### The suspensions that it starts -/

theorem resume_root {hash : Hash} {limits : Limits} {acquired : ObjectKey → Option SourceRead}
    {suspended later : StartupSuspended} {key : ObjectKey}
    (step : startupResume hash limits acquired suspended = .need key later) :
    later.root = suspended.root := by
  unfold startupResume at step
  split at step
  · cases step
    rfl
  · cases step

theorem begin_root {hash : Hash} {limits : Limits} {current : Bytes}
    {acquired : ObjectKey → Option SourceRead} {later : StartupSuspended} {key : ObjectKey}
    (step : startupBegin hash limits current acquired = .need key later) :
    later.root.kind = .generation := by
  unfold startupBegin at step
  cases decoded : decodeCurrent current with
  | error error => simp [decoded] at step
  | ok value =>
    cases chosen : objectRefOf (field value "generation") with
    | none => simp [decoded, chosen] at step
    | some reference => cases reference with
      | blob => simp [decoded, chosen] at step
      | record root =>
        simp only [decoded, chosen] at step
        rw [resume_root step]
        exact FvapiProof.Store.F2Startup.current_root_kind decoded chosen

end FvapiProof.Store.Opening
