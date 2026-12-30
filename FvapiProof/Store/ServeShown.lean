import FvapiProof.Store.N22Crash
import FvapiProof.Store.ServeMade
import FvapiProof.Store.SnapshotCollections

/-! What the submitters are told (contract `docs/contracts/U4B-native.md` § 4, O7; V04b, V04c): the
answers of a run show the records of the root that stands behind it, as the reviewed text has them
(`FvapiSpec.StoreServe.Tells`). -/
open private Fvapi.Store.DevRuntime.renderOutcome from Fvapi.Store.DevRuntime
open private Fvapi.Store.DevRender.snapshot Fvapi.Store.DevRender.rowSnapshot
  Fvapi.Store.DevRender.optionalRow from Fvapi.Store.DevRender

namespace FvapiProof.Store.ServeShown

/-! ## What an answer shows is on record -/

section Inside

open FvapiSpec.Store FvapiSpec.StoreServe

/-- The facts whose records an answer shows or names. -/
def resultRefs (counters : Counters) : Result → List LogicalRef
  | .created row | .replay row | .updated row => [.row row.caller row.id row.revision]
  | .answer answer row => .answer answer.caller answer.id ::
      row.toList.map fun row => .row row.caller row.id row.revision
  | .admitted entry row => .admission entry ::
      row.toList.map fun row => .row row.caller row.id row.revision
  | .issued => [.delivery counters.operation]
  | .recordedFailure _ _ => [.audit counters.request]
  | .provisioned _ | .noop => []

theorem latest_inside {state : State} {caller id : String} {row : Row}
    (found : latestRow state caller id = some row) : row ∈ state.revisions :=
  List.mem_reverse.mp (List.mem_of_find?_eq_some found)

theorem extend_keeps {state : State} {tag caller : String} {audits : List Audit}
    {origins : List Origin} {rows : List Row} {entries : List Entry} {answers : List Answer}
    {admissions : List (EntryId × Fvapi.Json.Value)} {deliveries : List Fvapi.Json.Value}
    {descriptors : List AnyRecordRef} : ∀ logical ∈ logicalRefs state, logical ∈ logicalRefs
      (extend state tag caller audits origins rows entries answers admissions deliveries
        descriptors) := by
  intro logical inside
  simp only [logicalRefs, extend, List.map_append, List.mem_append] at inside ⊢
  grind

/-- An effect adds facts alone, in one operation; what its result tells of is among them. -/
theorem success_inside {state next : State} {facts : Facts} {ids : Selection} {command : Command}
    {result : Result} (success : Success state facts ids command next result) :
    (∀ logical ∈ logicalRefs state, logical ∈ logicalRefs next) ∧
      (next = state ∨ state.counters.operation < next.counters.operation) ∧
      ∀ logical ∈ resultRefs next.counters result, logical ∈ logicalRefs next := by
  cases success with
  | provisionExisting _ => exact ⟨fun _ inside => inside, .inl rfl, fun _ inside => by cases inside⟩
  | noop => exact ⟨fun _ inside => inside, .inl rfl, fun _ inside => by cases inside⟩
  | requestReplay _ _ found =>
    refine ⟨extend_keeps, .inr (Nat.lt_succ_self _), fun logical inside => ?_⟩
    have held := latest_inside found
    simp only [resultRefs, List.mem_singleton] at inside
    subst inside
    exact extend_keeps _ (FvapiProof.Store.SnapshotCollections.row_logical held)
  | _ =>
    refine ⟨extend_keeps, .inr (Nat.lt_succ_self _), fun logical inside => ?_⟩
    simp only [resultRefs, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      Option.mem_toList, logicalRefs, extend, auditFor, List.map_append, List.mem_append,
      List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.zero_add] at inside ⊢
      <;> grind

variable {hash : Hash} {now : Nat} {address : AddressMap} {more : List Entropy}
  {before final : State} {objects : ObjectObservations} {commands : List Fvapi.Json.Value}
  {tape : List Entropy} {outcomes : List (Except DecisionError Outcome)}

/-- The same of a run. Where it has counted no operation, it has changed nothing. -/
theorem serves_inside
    (serves : Serves hash now address more before objects commands tape final outcomes) :
    (∀ logical ∈ logicalRefs before, logical ∈ logicalRefs final) ∧
      (final = before ∨ before.counters.operation < final.counters.operation) ∧
      ∀ outcome, .ok outcome ∈ outcomes →
        ∀ logical ∈ resultRefs outcome.counters outcome.result, logical ∈ logicalRefs final := by
  induction serves with
  | nil => exact ⟨fun _ inside => inside, .inl rfl, fun _ inside => by cases inside⟩
  | refused _ _ rest =>
    obtain ⟨keeps, same, inside⟩ := rest
    refine ⟨keeps, same, fun outcome among => ?_⟩
    rcases List.mem_cons.mp among with wrong | later
    · cases wrong
    · exact inside outcome later
  | done turn _ rest =>
    obtain ⟨keeps, same, inside⟩ := rest
    cases turn with
    | done _ _ decided _ =>
      cases decided with
      | effect applied _ _ =>
        cases applied with
        | accepted _ _ success =>
          obtain ⟨own, grown, told⟩ := success_inside success
          refine ⟨fun logical held => keeps logical (own logical held), ?_, fun outcome among => ?_⟩
          · rcases same with rfl | up
            · exact grown
            · rcases grown with is | first
              · subst is
                exact .inr up
              · exact .inr (Nat.lt_trans first up)
          · rcases List.mem_cons.mp among with is | later
            · cases is
              exact fun logical shown => keeps logical (told logical shown)
            · exact inside outcome later

theorem settles_inside
    (settles : Settles hash now address more before objects commands tape final outcomes) :
    ∀ outcome, .ok outcome ∈ outcomes →
      ∀ logical ∈ resultRefs outcome.counters outcome.result, logical ∈ logicalRefs final := by
  cases settles with
  | same serves counted =>
    obtain ⟨-, same, inside⟩ := serves_inside serves
    rcases same with rfl | up
    · exact inside
    · exact absurd counted (Nat.ne_of_gt up)
  | commits serves _ => exact (serves_inside serves).2.2

end Inside

/-! ## What is shown is what the root holds -/

section Rendered

open Fvapi.Json (Value)
open Fvapi.Store
open FvapiSpec.StoreModel (toState toAddress toResult toCounters toLogicalRef toAnyRecordRef
  fromAnyRecordRef logicalRefRoundTrip)
open FvapiSpec.Store.Formats
open FvapiProof.Store.G4Step (DataGrows RootsBound)
open FvapiProof.Store.WriterInstalled (Installed)
open FvapiProof.Store.ServeMade (address_kept committed)
open FvapiProof.Store.TierB (bind_eq_ok)

variable {hash : Hash} {root : SealedRoot} {state : State} {data later : CandidateData}

theorem address_same (valid : (toState state).Valid) (bound : RootsBound state data)
    (grows : DataGrows data later) {logical : LogicalRef}
    (inside : toLogicalRef logical ∈ FvapiSpec.Store.logicalRefs (toState state)) :
    later.address logical = data.address logical := by
  have same := address_kept valid bound grows _ inside
  simp only [toAddress, logicalRefRoundTrip] at same
  simpa using congrArg fromAnyRecordRef same

/-- Only bytes can be shown. -/
theorem shown_bytes {reference : AnyRecordRef} {value : Value}
    (ran : recordSnapshot data reference hash = .ok value) :
    ∃ bytes, data.observe (objectKey (.record reference)) = .bytes bytes := by
  unfold recordSnapshot at ran
  cases observed : data.observe (objectKey (.record reference)) with
  | bytes bytes => exact ⟨bytes, rfl⟩
  | _ => by_cases good : (ObjectRef.record reference).Valid <;>
      simp [observed, readObject, good] at ran

/-- What stands behind a run: this root, over the state that the run has come to; its records +
those that the run has worked with are all kept in one place. -/
structure Behind (hash : Hash) (root : SealedRoot) (state : State) (data later : CandidateData) :
    Prop where
  installed : Installed hash root
  same : toState root.state = toState state
  bound : RootsBound state data
  mine : DataGrows data later
  its : DataGrows root.data later

theorem Behind.address (behind : Behind hash root state data later) {logical : LogicalRef}
    (inside : toLogicalRef logical ∈ FvapiSpec.Store.logicalRefs (toState state)) :
    root.data.address logical = data.address logical := by
  have valid := (committed behind.installed).1.1
  exact (address_same valid behind.installed.roots behind.its (behind.same ▸ inside)).symm.trans
    (address_same (behind.same ▸ valid) behind.bound behind.mine inside)

/-- A record as an answer shows it = the root's own. -/
theorem Behind.snapshot (behind : Behind hash root state data later) {logical : LogicalRef}
    (inside : toLogicalRef logical ∈ FvapiSpec.Store.logicalRefs (toState state)) {value : Value}
    (ran : Fvapi.Store.DevRender.snapshot hash data logical = .ok value) :
    FvapiSpec.Store.recordSnapshot (toAddress root.data.address) (Convert.world root.data.world)
      (toLogicalRef logical) value := by
  have valid : FvapiSpec.Store.Limits.Valid ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := by
    refine ⟨fun n inside => ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at inside
    subst inside
    decide
  have stored := FvapiProof.Store.SnapshotCollections.logical_stored
    (behind.installed.represents_ceilings valid) (behind.same ▸ inside)
  rw [← FvapiProof.Store.SnapshotCollections.to_address_model] at stored
  simp only [toAddress, logicalRefRoundTrip, FvapiProof.Store.Formats.model_record] at stored
  obtain ⟨payload, found, read⟩ := FvapiProof.Store.Snapshot.recordSnapshotStored _ _ _ stored
  rw [FvapiProof.Store.Formats.hash_roundtrip_prod] at read
  change recordSnapshot data (data.address logical) hash = .ok value at ran
  rw [behind.address inside] at read found
  obtain ⟨first, here⟩ := shown_bytes ran
  obtain ⟨second, there⟩ := shown_bytes read
  have one : first = second := by
    have := (behind.mine.1 _ _ here).symm.trans (behind.its.1 _ _ there)
    cases this
    rfl
  have equal : recordSnapshot data (data.address logical) hash =
      recordSnapshot root.data (data.address logical) hash := by
    unfold recordSnapshot
    rw [here, there, one]
  rw [equal, read] at ran
  cases ran
  refine ⟨payload, ?_, ?_⟩ <;>
    simp only [toAddress, logicalRefRoundTrip, FvapiProof.Store.Formats.model_record,
      behind.address inside]
  exact found

variable {settled : Settled} {value : Value}

theorem Behind.reference (behind : Behind hash root state data later) {logical : LogicalRef}
    (inside : toLogicalRef logical ∈ FvapiSpec.Store.logicalRefs (toState state)) :
    refValue (data.address logical) =
      FvapiSpec.Store.refValue (toAddress root.data.address (toLogicalRef logical)) := by
  simp only [toAddress, logicalRefRoundTrip, behind.address inside,
    FvapiProof.Store.Formats.model_record, FvapiProof.Store.Formats.ref_value_exact]

theorem Behind.row (behind : Behind hash root state data later) {row : Row}
    (inside : FvapiSpec.Store.LogicalRef.row row.caller row.id row.revision ∈
      FvapiSpec.Store.logicalRefs (toState state))
    (ran : Fvapi.Store.DevRender.rowSnapshot hash data row = .ok value) :
    FvapiSpec.StoreServe.RowShown (toAddress root.data.address) (Convert.world root.data.world)
      (FvapiSpec.StoreModel.toRow row) value :=
  behind.snapshot (logical := .row row.caller row.id row.revision) inside ran

theorem Behind.answer (behind : Behind hash root state data later) {caller id : String}
    (inside : FvapiSpec.Store.LogicalRef.answer caller id ∈
      FvapiSpec.Store.logicalRefs (toState state))
    (ran : Fvapi.Store.DevRender.snapshot hash data (.answer caller id) = .ok value) :
    FvapiSpec.Store.recordSnapshot (toAddress root.data.address) (Convert.world root.data.world)
      (.answer caller id) value :=
  behind.snapshot (logical := .answer caller id) inside ran

theorem Behind.result (behind : Behind hash root state data later)
    (each : ∀ logical ∈ resultRefs (toCounters settled.counters) (toResult settled.result),
      logical ∈ FvapiSpec.Store.logicalRefs (toState state))
    (ran : DevRender.commandResult hash data settled = .ok value) :
    FvapiSpec.StoreServe.ResultShown (toAddress root.data.address) (Convert.world root.data.world)
      (toCounters settled.counters) (toResult settled.result) value := by
  obtain ⟨result, counters⟩ := settled
  cases result with
  | created row =>
    obtain ⟨shown, rendered, ran⟩ := bind_eq_ok ran
    cases ran
    exact .created (behind.row (each _ List.mem_cons_self) rendered)
  | replay row =>
    obtain ⟨shown, rendered, ran⟩ := bind_eq_ok ran
    cases ran
    exact .replay (behind.row (each _ List.mem_cons_self) rendered)
  | updated row =>
    obtain ⟨shown, rendered, ran⟩ := bind_eq_ok ran
    cases ran
    exact .updated (behind.row (each _ List.mem_cons_self) rendered)
  | answer answer row =>
    obtain ⟨shown, rendered, ran⟩ := bind_eq_ok ran
    obtain ⟨rows, renderedRow, ran⟩ := bind_eq_ok ran
    cases ran
    have own := behind.answer (each _ List.mem_cons_self) rendered
    cases row with
    | none =>
      cases renderedRow
      exact .answer own
    | some row =>
      obtain ⟨shownRow, inner, is⟩ := bind_eq_ok renderedRow
      cases is
      exact .miss own (behind.row (each _ (List.mem_cons_of_mem _ List.mem_cons_self)) inner)
  | admitted entry row =>
    obtain ⟨rows, renderedRow, ran⟩ := bind_eq_ok ran
    cases ran
    have own := behind.reference (logical := .admission entry) (each _ List.mem_cons_self)
    cases row with
    | none =>
      cases renderedRow
      rw [own]
      exact .admitted
    | some row =>
      obtain ⟨shownRow, inner, is⟩ := bind_eq_ok renderedRow
      cases is
      rw [own]
      exact .resolved (behind.row (each _ (List.mem_cons_of_mem _ List.mem_cons_self)) inner)
  | issued =>
    cases ran
    rw [behind.reference (logical := .delivery counters.operation) (each _ List.mem_cons_self)]
    exact .issued
  | recordedFailure status outcome =>
    cases ran
    rw [behind.reference (logical := .audit counters.request) (each _ List.mem_cons_self)]
    exact .failure
  | provisioned reference =>
    cases ran
    have own : refValue reference = FvapiSpec.Store.refValue (toAnyRecordRef reference) := by
      simp only [FvapiProof.Store.Formats.model_record, FvapiProof.Store.Formats.ref_value_exact]
    rw [own]
    exact .provisioned
  | noop =>
    cases ran
    exact .noop

/-! The answers of a run. -/

theorem error_told (error : DecisionError) :
    DevRender.runtimeError (RuntimeError.ofDecision error) =
      FvapiSpec.StoreServe.errorValue (FvapiProof.Store.Model.decisionError error) := by
  cases error with
  | semantic error => cases error <;> rfl
  | object error =>
    cases error with
    | corrupt stage => cases stage <;> rfl
    | unsupported declaration => cases declaration <;> rfl
    | io operation errno secondary => cases secondary <;> rfl

theorem Behind.outcome (behind : Behind hash root state data later)
    {outcome : Except DecisionError Settled}
    (each : ∀ own, FvapiProof.Store.ServeLoop.told outcome = .ok own →
      ∀ logical ∈ resultRefs own.counters own.result,
        logical ∈ FvapiSpec.Store.logicalRefs (toState state))
    (ran : Fvapi.Store.DevRuntime.renderOutcome hash data outcome = .ok value) :
    FvapiSpec.StoreServe.Tells (toAddress root.data.address) (Convert.world root.data.world)
      (FvapiProof.Store.ServeLoop.told outcome) value := by
  cases outcome with
  | error error =>
    cases ran
    show FvapiSpec.StoreServe.Tells _ _ (.error _) (FvapiSpec.Store.jsonObject [("error", _)])
    rw [error_told]
    exact .error
  | ok settled =>
    unfold Fvapi.Store.DevRuntime.renderOutcome DevRender.outcome at ran
    dsimp only at ran
    cases rendered : DevRender.commandResult hash data settled with
    | error => simp only [rendered, Except.map] at ran; cases ran
    | ok shown =>
      simp only [rendered, Except.map] at ran
      cases ran
      exact .result (behind.result (each _ rfl) rendered)

theorem Behind.outcomes (behind : Behind hash root state data later) :
    ∀ {outcomes : List (Except DecisionError Settled)} {values : List Value},
      (∀ own, .ok own ∈ outcomes.map FvapiProof.Store.ServeLoop.told →
        ∀ logical ∈ resultRefs own.counters own.result,
          logical ∈ FvapiSpec.Store.logicalRefs (toState state)) →
      outcomes.mapM (Fvapi.Store.DevRuntime.renderOutcome hash data) = .ok values →
      FvapiSpec.Store.RelatedLists (FvapiSpec.StoreServe.Tells (toAddress root.data.address)
        (Convert.world root.data.world)) (outcomes.map FvapiProof.Store.ServeLoop.told) values
  | [], values, _, ran => by
    cases ran
    trivial
  | outcome :: rest, values, each, ran => by
    rw [List.mapM_cons] at ran
    obtain ⟨value, first, ran⟩ := bind_eq_ok ran
    obtain ⟨more, others, ran⟩ := bind_eq_ok ran
    cases ran
    exact ⟨behind.outcome (fun own is => each own (is ▸ List.mem_cons_self)) first,
      behind.outcomes (fun own among => each own (List.mem_cons_of_mem _ among)) others⟩

end Rendered

end FvapiProof.Store.ServeShown
