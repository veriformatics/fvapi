import FvapiProof.Store.WriterStartup


open private Fvapi.Store.Startup.reconstruct from FvapiRef.Store.Startup

/-! O1 end to end: `Installed` = what every root holds that a driver installs or opens. It is the
writer's own invariant, the recorded representation + control bytes that name this very generation;
genesis, both batches + startup give it, and it is the reviewed `Representation` of the root's state
under any limits the root's tails meet: the writer's thresholds, or a reader's ceilings (R9). -/
namespace FvapiProof.Store.WriterInstalled

open Fvapi.Store FvapiProof.Store.G4Step FvapiProof.Store.K2Clean FvapiProof.Store.LiveSeal
open FvapiProof.Store.SnapshotLocal (admissible_of_reached required_present)
open FvapiProof.Store.StartupSound (modelAddress)
open FvapiProof.Store.WriterRepresent
open FvapiSpec.StoreModel (OwnerBridge fromLimits toBytes toState)
open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

section Control

/-- The control value the writer encodes. -/
def controlValue (reference : AnyRecordRef) (number : Nat) : Fvapi.Json.Value :=
  .object [("format", .str "fvapi.store.current.v1"), ("generation", refValue reference),
    ("number", .int number)]

/-- The root's control bytes encode a value that names its generation's reference + number. -/
def Control (root : SealedRoot) : Prop :=
  ∃ value, FvapiSpec.Store.CurrentEncoding value (toBytes root.current) ∧
    FvapiSpec.Store.field value "generation" =
      FvapiSpec.Store.refValue (generationRef root).erase ∧
    FvapiSpec.Store.numberAt value "number" = (toState root.state).generation

theorem control_encoding {reference : AnyRecordRef} {number : Nat}
    (kindIs : reference.kind = .generation) (valid : (Convert.record reference).Valid)
    (small : number ≤ FvapiSpec.Store.maxNumber) :
    FvapiSpec.Store.CurrentEncoding (controlValue reference number)
      (toBytes (encodeCurrent (controlValue reference number))) := by
  obtain ⟨kind, ⟨hex⟩, bytes⟩ := reference
  cases kindIs
  obtain ⟨⟨size, digits⟩, positive, fits⟩ := valid
  simp only [Convert.record, Convert.digest] at size digits positive fits
  have literal : controlValue ⟨.generation, ⟨hex⟩, bytes⟩ number =
      .obj [("format", .str "fvapi.store.current.v1"),
        ("generation", .obj [("bytes", .int bytes), ("kind", .str "generation"),
          ("sha256", .str hex)]), ("number", .int number)] := by
    simp [controlValue, refValue, jsonObject, kindName, Fvapi.Json.Value.object,
      Fvapi.Json.Value.sortMembers, List.mergeSort]
  have accepted : Fvapi.Json.valid (controlValue ⟨.generation, ⟨hex⟩, bytes⟩ number) = true := by
    rw [literal]
    simp only [Fvapi.Json.valid, Fvapi.Json.maxDepth, Fvapi.Json.validIn, Fvapi.Json.validMembers]
    simp [Fvapi.Json.maxInt, Fvapi.Json.maxStringBytes, size]
    simp only [FvapiSpec.Store.maxNumber] at fits small
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, ⟨by decide, decide_eq_true fits⟩,
      ⟨by decide, by decide⟩, by decide⟩, by decide, decide_eq_true small⟩
  have back := FvapiSpec.StoreModel.bytesRoundTrip
    (encodeCurrent (controlValue ⟨.generation, ⟨hex⟩, bytes⟩ number))
  refine (FvapiProof.Store.Formats.current_value_iff _ _ (by
    rw [back]
    exact FvapiProof.Json.decode_print accepted)).mp ⟨by rw [back]; rfl, ?_⟩
  refine (FvapiProof.Store.Formats.schema_exact _ _).mpr ?_
  rw [literal, FvapiProof.Store.Formats.current_schema]
  simp [FvapiSpec.Store.currentSchema, FvapiSpec.Store.refSchema, FvapiSpec.Store.Denotes,
    FvapiSpec.Store.FieldsDenote, FvapiSpec.Store.required, FvapiSpec.Store.literal,
    FvapiSpec.Store.atom, FvapiSpec.Store.ScalarDenotes, FvapiSpec.Store.member]
  exact ⟨rfl, ⟨rfl, ⟨size, digits⟩, by omega, fits⟩, Int.natCast_nonneg _, Int.ofNat_le.mpr small⟩

theorem finishLive_current {founder : String} {hash : Hash} {state : State} {data : CandidateData}
    {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)} {now : Nat}
    {root : SealedRoot}
    (ran : Fvapi.Store.finishLive founder hash state data layout before now = .ok root) :
    root.current = encodeCurrent (controlValue root.reference root.state.generation) := by
  unfold Fvapi.Store.finishLive at ran
  dsimp only at ran
  by_cases same : founder = state.founder
  case neg =>
    simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at ran
  obtain ⟨⟨written, reference⟩, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨_, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  rfl

theorem chunks_current {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchChunks founder hash limits before state candidate now = .ok root) :
    root.current = encodeCurrent (controlValue root.reference root.state.generation) := by
  unfold sealBatchChunks at sealed
  dsimp only at sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨_, -, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  try dsimp only at sealed
  obtain ⟨sealedRoot, finished, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  show sealedRoot.current =
    encodeCurrent (controlValue sealedRoot.reference sealedRoot.state.generation)
  exact finishLive_current finished

theorem generation_admissible {root : SealedRoot} (inv : RootInv hash root)
    (kindIs : root.reference.kind = .generation) {g : Fvapi.Json.Value}
    (found : root.data.world.records root.reference = some g) :
    FvapiSpec.Store.PayloadAdmissible .generation g := by
  have shape := admissible_of_reached (FvapiProof.Store.WriterSeal.live_closure inv.live)
    (.root (List.mem_singleton.mpr rfl)) (r := Convert.record root.reference) (p := g) (by
      simpa [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using found)
  rwa [show (Convert.record root.reference).kind = .generation by
    simp only [Convert.record, kindIs]; rfl] at shape

/-- A stored number field is in the number range. -/
theorem number_fits {fields : List FvapiSpec.Store.Field} {v : Fvapi.Json.Value} {name : String}
    (shape : FvapiSpec.Store.Denotes (.record fields) v)
    (included : (name, true, FvapiSpec.Store.atom .number) ∈ fields) :
    FvapiSpec.Store.numberAt v name ≤ FvapiSpec.Store.maxNumber := by
  obtain ⟨child, childAt, childShape⟩ := required_present shape included
  cases child <;> simp only [FvapiSpec.Store.atom, FvapiSpec.Store.Denotes,
    FvapiSpec.Store.ScalarDenotes] at childShape
  simp only [FvapiSpec.Store.numberAt, childAt]
  omega

/-- Written control bytes name the root: its generation is stored + within the number range. -/
theorem control_written {root : SealedRoot} (inv : RootInv hash root)
    (recorded : Recorded hash root)
    (written : root.current =
      encodeCurrent (controlValue root.reference root.state.generation)) : Control root := by
  obtain ⟨kindIs, g, found, names⟩ := recorded.selected
  have closed := FvapiProof.Store.WriterSeal.live_closure inv.live
  have top : FvapiSpec.Store.Reachable (Convert.world root.data.world)
      [Convert.object (.record root.reference)] (.record (Convert.record root.reference)) :=
    .root (List.mem_singleton.mpr rfl)
  have small : root.state.generation ≤ FvapiSpec.Store.maxNumber := by
    rw [← names.number, ← FvapiProof.Store.Formats.number_equal]
    exact number_fits (generation_admissible inv kindIs found).1 (List.mem_of_getElem? (i := 2) rfl)
  refine ⟨controlValue root.reference root.state.generation, ?_, ?_, ?_⟩
  · rw [written]
    exact control_encoding kindIs (FvapiProof.Store.WriterLogical.stored_reach closed top).1 small
  · rw [generationRef_erase kindIs, FvapiProof.Store.Formats.field_equal,
      FvapiProof.Store.Formats.ref_value_exact]
    simp [controlValue, field, FvapiProof.Store.StartupProject.member_object]
  · rw [FvapiProof.Store.Formats.number_equal]
    simp [controlValue, numberAt, FvapiProof.Store.StartupProject.member_object, toState]

end Control

/-- What every root holds that a driver installs or opens. -/
structure Installed (hash : Fvapi.Store.Hash) (root : SealedRoot) : Prop
    extends RootInv hash root where
  recorded : Recorded hash root
  control : Control root

section Represents

/-- An installed root is the reviewed representation of its state under any limits its tails meet:
the thresholds its seal ran with (`batch_installed`, `demand_installed`). -/
theorem Installed.represents {limits : FvapiSpec.Store.Limits} {root : SealedRoot}
    (inv : Installed hash root) (limitsValid : limits.Valid)
    (caps : ∀ kind, (root.layout.views.get kind).tailCount ≤
        (fromLimits limits).tailOperations ∧
      (root.layout.views.get kind).tailBytes ≤ (fromLimits limits).tailBytes) :
    FvapiSpec.Store.Representation (Convert.hash hash) limits (toState root.state)
      (modelAddress root.data.address) (Convert.world root.data.world) (generationRef root) :=
  WriterRepresent.represents limitsValid inv.toRootInv inv.recorded caps

/-- The limits of a reader that takes a tail of any length (R9: the engine's own open). -/
def ceilings (limits : FvapiSpec.Store.Limits) : FvapiSpec.Store.Limits :=
  { limits with
    tailOperations := FvapiSpec.Store.maxNumber
    tailBytes := FvapiSpec.Store.maxNumber }

/-- Every installed root's tails fit those ceilings: its generation stores them as numbers. -/
theorem Installed.represents_ceilings {limits : FvapiSpec.Store.Limits} {root : SealedRoot}
    (inv : Installed hash root) (limitsValid : limits.Valid) :
    FvapiSpec.Store.Representation (Convert.hash hash) (ceilings limits) (toState root.state)
      (modelAddress root.data.address) (Convert.world root.data.world) (generationRef root) := by
  obtain ⟨kindIs, g, found, names⟩ := inv.recorded.selected
  have shape := generation_admissible inv.toRootInv kindIs found
  refine inv.represents ?_ fun kind => ?_
  · obtain ⟨each, commands, bytes⟩ := limitsValid
    refine ⟨fun n inside => ?_, commands, bytes⟩
    simp only [ceilings, List.mem_cons, List.not_mem_nil, or_false] at inside each
    rcases inside with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (rw [h]; decide)
      | exact each n (by simp only [h, true_or, or_true])
  · obtain ⟨-, count, size, -⟩ := names.views kind
    rw [← count, ← size]
    obtain ⟨views, viewsAt, viewsShape⟩ := required_present (name := "views") shape.1
      (List.mem_of_getElem? (i := 14) rfl)
    have named : indexName kind ∈ FvapiSpec.Store.indexNames := by cases kind <;> decide
    obtain ⟨view, viewAt, viewShape⟩ := required_present (name := indexName kind) viewsShape
      (List.mem_map_of_mem (f := fun n => FvapiSpec.Store.required n FvapiSpec.Store.viewSchema)
        named)
    have viewIs : field (field g "views") (indexName kind) = view := by
      simp only [field, ← FvapiProof.Store.Formats.member_equal, viewsAt, viewAt,
        Option.getD_some]
    rw [viewIs, ← FvapiProof.Store.Formats.number_equal, ← FvapiProof.Store.Formats.number_equal]
    exact ⟨number_fits viewShape (List.mem_of_getElem? (i := 2) rfl),
      number_fits viewShape (List.mem_of_getElem? (i := 3) rfl)⟩

end Represents

section Producers

/-- `batch_seal_inv_points` over an installed root. -/
theorem batch_installed (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.HashShape hash) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : PreparedBatch}
    (inv : Installed hash before) (stagedGrows : DataGrows before.data staged)
    (ran : decideBatchPreparedWith (constructionValidIdx before.gens before.rows before.state)
      implementation hash before.state now entropy staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder hash) =
        .ok batch)
    (sealed : sealBatchPoints before.state.founder hash limits before batch.state batch.data clock =
      .ok root) :
    Installed hash root ∧ DataGrows before.data root.data ∧ root.state.founder =
      before.state.founder ∧
      (∀ kind, (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
        (root.layout.views.get kind).tailBytes ≤ limits.tailBytes) ∧
      FvapiProof.Store.FrozenRun.Published hash before root := by
  obtain ⟨rootInv, rest⟩ := batch_seal_inv_points implementation policy bridge shape inv.toRootInv
    stagedGrows ran sealed
  have recorded := driver_recorded implementation policy bridge shape inv.toRootInv inv.recorded
    stagedGrows ran sealed
  obtain ⟨inner, innerRan, stateIs, -, -, referenceIs, currentIs⟩ :=
    points_inner inv.toRootInv sealed
  exact ⟨⟨rootInv, recorded, control_written rootInv recorded (by
    rw [currentIs, stateIs, referenceIs]
    exact chunks_current innerRan)⟩, rest⟩

/-- `demand_seal_inv_points` over an installed root. -/
theorem demand_installed (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.HashShape hash) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {ids tape rest : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : DemandBatch}
    (inv : Installed hash before) (stagedGrows : DataGrows before.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx before.gens before.rows
      before.state) implementation hash before.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder hash)).run
        tape = (.ok batch, rest))
    (sealed : sealBatchPoints before.state.founder hash limits before batch.state batch.data clock =
      .ok root) :
    Installed hash root ∧ DataGrows before.data root.data ∧ root.state.founder =
      before.state.founder ∧
      (∀ kind, (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
        (root.layout.views.get kind).tailBytes ≤ limits.tailBytes) ∧
      FvapiProof.Store.FrozenRun.Published hash before root := by
  obtain ⟨rootInv, more⟩ := demand_seal_inv_points implementation policy bridge shape
    inv.toRootInv stagedGrows hids htape ran sealed
  have recorded := demand_recorded implementation policy bridge shape inv.toRootInv inv.recorded
    stagedGrows hids htape ran sealed
  obtain ⟨inner, innerRan, stateIs, -, -, referenceIs, currentIs⟩ :=
    points_inner inv.toRootInv sealed
  exact ⟨⟨rootInv, recorded, control_written rootInv recorded (by
    rw [currentIs, stateIs, referenceIs]
    exact chunks_current innerRan)⟩, more⟩

theorem genesis_installed {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder hash store now = .ok root)
    (storeValid : FvapiSpec.Store.Hex 32 store)
    (founderValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) : Installed hash root := by
  have rootInv := genesis_inv sealed storeValid founderValid
  have recorded := genesis_recorded sealed storeValid founderValid
  exact ⟨rootInv, recorded, control_written rootInv recorded (finishLive_current sealed)⟩

theorem reconstruct_current {hash : Hash} {limits : Limits} {current generation : Fvapi.Json.Value}
    {root : AnyRecordRef} {cache : ReadCache} {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache selected =
      .ok sealed) :
    sealed.current = encodeCurrent current ∧
      sealed.state.generation = numberAt generation "number" := by
  open FvapiProof.Store.StartupSound in
  refine ⟨?_, (reconstruct_ok accepted).counters.1⟩
  unfold Fvapi.Store.Startup.reconstruct at accepted
  obtain ⟨-, accepted⟩ := FvapiProof.Store.StartupSound.guard_ok accepted
  iterate 3 obtain ⟨_, -, accepted⟩ := FvapiProof.Store.StartupSound.bind_ok.mp accepted
  iterate 6 obtain ⟨-, accepted⟩ := FvapiProof.Store.StartupSound.guard_ok accepted
  iterate 5 obtain ⟨_, -, accepted⟩ := FvapiProof.Store.StartupSound.bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  rfl

/-- Startup re-encodes the control value it read: the root keeps the very bytes, which name it. -/
theorem startup_current {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    sealed.current = current ∧ Control sealed := by
  obtain ⟨value, generation, cache, selected, decoded, chosen, numbers, -, recon, -, -⟩ :=
    FvapiProof.Store.K2Covered.startup_opened opened
  obtain ⟨currentIs, numberIs⟩ := reconstruct_current recon
  have outcome : FvapiSpec.Store.CurrentOutcome (toBytes current) (.ok value) :=
    (FvapiProof.Store.Formats.decode_current_exact (toBytes current) (.ok value)).mp
      (by rw [FvapiSpec.StoreModel.bytesRoundTrip, decoded]; rfl)
  have encoded : FvapiSpec.Store.CurrentEncoding value (toBytes current) := by
    cases outcome with
    | ok encoded => exact encoded
  have same : sealed.current = current := by
    have printed := (FvapiProof.Store.Formats.current_decoded encoded).2.1
    rw [FvapiSpec.StoreModel.bytesRoundTrip] at printed
    rw [currentIs]
    exact printed.symm
  refine ⟨same, value, by rw [same]; exact encoded, ?_, ?_⟩
  · obtain ⟨root, fieldIs, -⟩ := FvapiProof.Store.Startup.current_generation
      (.bytes (toBytes current)) value (.bytes outcome)
    have kindIs := (FvapiProof.Store.F2Startup.startup_authority opened).selected.1
    have bridge := FvapiProof.Store.Formats.object_ref_of (field value "generation")
    rw [chosen, ← FvapiProof.Store.Formats.field_equal, fieldIs,
      FvapiProof.Store.SnapshotLocal.object_ref_value] at bridge
    have inner : Convert.object (.record sealed.reference) = .record root.erase :=
      Option.some.inj bridge
    injection inner with records
    rw [fieldIs, generationRef_erase kindIs, records]
  · rw [FvapiProof.Store.Formats.number_equal, numbers]
    exact numberIs.symm

theorem startup_installed {limits : Limits} {current : Bytes} {objects : ObjectObservations}
    {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) : Installed
      hash sealed := by
  have recorded := FvapiProof.Store.WriterStartup.startup_recorded opened
  exact ⟨startup_inv opened recorded.replayable.committed.1, recorded, (startup_current opened).2⟩

end Producers

end FvapiProof.Store.WriterInstalled
