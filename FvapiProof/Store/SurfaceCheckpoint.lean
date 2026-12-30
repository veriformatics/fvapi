import FvapiProof.Json.Size
import FvapiProof.Store.SurfaceIndex
import FvapiProof.Store.HistModel

open private FvapiProof.Store.Model.decideMapEq from FvapiProof.Store.Model.GuardBridge
open private Fvapi.Store.chunks from FvapiRef.Store.Views

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

theorem logicalRefBeqExact (a b : Fvapi.Store.LogicalRef) :
    (toLogicalRef a == toLogicalRef b) = (a == b) := by
  change decide (toLogicalRef a = toLogicalRef b) = decide (a = b)
  exact FvapiProof.Store.Model.decideMapEq _ _ logicalRefRoundTrip _ _

theorem logicalRefsContains (items : List Fvapi.Store.LogicalRef)
    (reference : Fvapi.Store.LogicalRef) :
    (items.map toLogicalRef).contains (toLogicalRef reference) = items.contains reference := by
  induction items with
  | nil => rfl
  | cons head rest ih => simp only [List.map_cons, List.contains_cons, logicalRefBeqExact, ih]

theorem logicalRefsContainsBack (items : List Fvapi.Store.LogicalRef) (reference : LogicalRef) :
    (items.map toLogicalRef).contains reference = items.contains (fromLogicalRef reference) := by
  simpa only [logicalRefSpecRoundTrip] using logicalRefsContains items (fromLogicalRef reference)

theorem selectedRootsExact (state : Fvapi.Store.State) (covered : Nat) :
    selectedRoots (toState state) covered =
      (Fvapi.Store.selectedRoots state covered).map toLogicalRef := by
  simp only [selectedRoots, FvapiProof.Store.TierB.selectedRoots_listMeaning, chron_eq, toState,
    ← List.map_take, List.flatMap_map, List.map_flatMap, toEvent]

theorem restrictExact (state : Fvapi.Store.State) (covered : Nat) :
    toState (Fvapi.Store.restrict state covered) = restrict (toState state) covered := by
  simp only [Fvapi.Store.restrict, restrict, selectedRootsExact]
  simp only [chron_eq, toState, FvapiProof.Store.Hist.toList_keep,
    FvapiProof.Store.Hist.toList_keepPrefix, FvapiProof.Store.Hist.length_eq, List.filter_map,
    Function.comp_def, logicalRefsContainsBack, fromLogicalRef,
    toEntry, toOrigin, toRow, toAudit, toAnswer, entryIdRoundTrip,
    anyRecordRefRoundTrip, List.length_map, toCounters, ← List.map_take]

theorem restrictRowVersions (state : State) (valid : state.Valid) (covered : Nat)
    (a b : Row) (left : a ∈ (restrict state covered).revisions)
    (right : b ∈ (restrict state covered).revisions) (caller : a.caller = b.caller)
    (id : a.id = b.id) (revision : a.revision = b.revision) : a = b := by
  exact rowVersionUnique state valid a b (List.mem_filter.mp left).1
    (List.mem_filter.mp right).1 caller id revision

theorem restrictRequestOrigins (state : State) (valid : state.Valid) (covered : Nat)
    (a : Origin) (left : a ∈ (restrict state covered).origins)
    (b : Origin) (right : b ∈ (restrict state covered).origins) (key : String)
    (caller : a.caller = b.caller) (aRequest : a.kind = .request) (bRequest : b.kind = .request)
    (aKey : a.idempotency = some key) (bKey : b.idempotency = some key) : a = b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, unique, _⟩ := valid
  exact unique a (List.mem_filter.mp left).1 b (List.mem_filter.mp right).1 key caller
    aRequest bRequest aKey bKey

theorem restrictIndexOfOpenMiss (state : Fvapi.Store.State) (valid : (toState state).Valid)
    (covered : Nat) (kind : Fvapi.Store.IndexKind)
    (openUnique : ∀ a b, a ∈ currentRows (restrict (toState state) covered) →
      b ∈ currentRows (restrict (toState state) covered) → a.origin.kind = .miss →
      b.origin.kind = .miss → a.Open → b.Open → a.caller = b.caller →
      a.origin.keys = b.origin.keys → a.id = b.id) :
    IndexExact (restrict (toState state) covered) (toIndexKind kind)
      ((Fvapi.Store.index (Fvapi.Store.restrict state covered) kind).map toIndexItem) := by
  have current := currentRowSelectedOfVersions (restrict (toState state) covered)
    (restrictRowVersions (toState state) valid covered)
  have miss := currentMissSelectedOfSelection (restrict (toState state) covered) current openUnique
  have request := requestOriginSelectedOfUnique (restrict (toState state) covered)
    (restrictRequestOrigins (toState state) valid covered)
  have candidates := indexCandidatesMemOfSelections (Fvapi.Store.restrict state covered)
    (by simpa only [restrictExact] using current)
    (by simpa only [restrictExact] using miss)
    (by simpa only [restrictExact] using request) kind
  simpa only [restrictExact] using
    indexExactOfDenotation (Fvapi.Store.restrict state covered) kind candidates

private theorem filterMapPrefix {α β : Type} [BEq β] [LawfulBEq β]
    (encode : α → β) (items : List α) (selected remaining : List β)
    (unique : (items.map encode).Nodup) (split : items.map encode = selected ++ remaining) :
    items.filter (fun item => selected.contains (encode item)) = items.take selected.length := by
  induction items generalizing selected remaining with
  | nil =>
    cases selected with
    | nil => rfl
    | cons first rest => simp at split
  | cons head tail ih =>
    cases selected with
    | nil => simp
    | cons first rest =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at split
      obtain ⟨absent, unique⟩ := List.nodup_cons.mp unique
      have trim : tail.filter (fun item => (first :: rest).contains (encode item)) =
          tail.filter (fun item => rest.contains (encode item)) := by
        apply List.filter_congr
        intro item member
        have different : encode item ≠ first := by
          intro same
          exact absent (List.mem_map.mpr ⟨item, member, same.trans split.1.symm⟩)
        simp only [List.contains_cons, beq_eq_false_iff_ne.mpr different, Bool.false_or]
      have atHead : (first :: rest).contains (encode head) = true := by
        simp only [List.contains_cons, split.1, beq_self_eq_true, Bool.true_or]
      simp only [List.filter_cons, atHead, ↓reduceIte, List.length_cons,
        List.take_succ_cons]
      rw [trim, ih rest remaining unique split.2]

private theorem filterAlways {α : Type} (items : List α) :
    items.filter (fun _ => true) = items := by simp only [List.filter_eq_self, implies_true]

private theorem filterNever {α : Type} (items : List α) :
    items.filter (fun _ => false) = [] := by simp only [List.filter_eq_nil_iff, Bool.false_eq_true,
      not_false_eq_true, implies_true]

theorem authorityRowReferences (state : State) (authority : AuthorityExact state) :
    (state.authority.flatMap Event.roots).filter (fun reference => logicalFamily reference == 2) =
      state.revisions.map (fun row => LogicalRef.row row.caller row.id row.revision) := by
  have projection := authority.2.2.2.1 2 (by decide)
  simpa [logicalRefs, logicalFamily, List.filter_map, Function.comp_def, filterAlways, filterNever]
    using projection.symm

private theorem rowRootsContains (roots : List LogicalRef) (row : Row) :
    (roots.filter (fun reference => logicalFamily reference == 2)).contains
      (.row row.caller row.id row.revision) =
      roots.contains (.row row.caller row.id row.revision) := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    cases root <;> simp [logicalFamily]

theorem restrictRowsPrefix (state : State) (authority : AuthorityExact state) (covered : Nat) :
    ∃ count, (restrict state covered).revisions = state.revisions.take count := by
  let selected := (selectedRoots state covered).filter
    (fun reference => logicalFamily reference == 2)
  let remaining := ((state.authority.drop covered).flatMap Event.roots).filter
    (fun reference => logicalFamily reference == 2)
  have roots : state.authority.flatMap Event.roots =
      selectedRoots state covered ++ (state.authority.drop covered).flatMap Event.roots := by
    simp only [selectedRoots, ← List.flatMap_append, List.take_append_drop]
  have split : state.revisions.map (fun row => LogicalRef.row row.caller row.id row.revision) =
      selected ++ remaining := by
    rw [← authorityRowReferences state authority, roots, List.filter_append]
  have unique : (state.revisions.map (fun row =>
      LogicalRef.row row.caller row.id row.revision)).Nodup := by
    rw [← authorityRowReferences state authority]
    exact authority.2.1.sublist List.filter_sublist
  refine ⟨selected.length, ?_⟩
  have filtered := filterMapPrefix (fun row => LogicalRef.row row.caller row.id row.revision)
    state.revisions selected remaining unique split
  change state.revisions.filter (fun row =>
    (selectedRoots state covered).contains (.row row.caller row.id row.revision)) = _
  simpa only [selected, rowRootsContains] using filtered

theorem authorityEntryReferences (state : State) (authority : AuthorityExact state) :
    (state.authority.flatMap Event.roots).filter (fun reference => logicalFamily reference == 0) =
      state.entries.map (fun entry => LogicalRef.entry entry.identity) := by
  have projection := authority.2.2.2.1 0 (by decide)
  simpa [logicalRefs, logicalFamily, List.filter_map, Function.comp_def, filterAlways, filterNever]
    using projection.symm

private theorem entryRootsContains (roots : List LogicalRef) (entry : Entry) :
    (roots.filter (fun reference => logicalFamily reference == 0)).contains
      (.entry entry.identity) = roots.contains (.entry entry.identity) := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    cases root <;> simp [logicalFamily]

/-- SW-K2 startup seed: a restricted state's entries = a prefix of the state's (authority order). -/
theorem restrictEntriesPrefix (state : State) (authority : AuthorityExact state) (covered : Nat) :
    ∃ count, (restrict state covered).entries = state.entries.take count := by
  let selected := (selectedRoots state covered).filter
    (fun reference => logicalFamily reference == 0)
  let remaining := ((state.authority.drop covered).flatMap Event.roots).filter
    (fun reference => logicalFamily reference == 0)
  have roots : state.authority.flatMap Event.roots =
      selectedRoots state covered ++ (state.authority.drop covered).flatMap Event.roots := by
    simp only [selectedRoots, ← List.flatMap_append, List.take_append_drop]
  have split : state.entries.map (fun entry => LogicalRef.entry entry.identity) =
      selected ++ remaining := by
    rw [← authorityEntryReferences state authority, roots, List.filter_append]
  have unique : (state.entries.map (fun entry => LogicalRef.entry entry.identity)).Nodup := by
    rw [← authorityEntryReferences state authority]
    exact authority.2.1.sublist List.filter_sublist
  refine ⟨selected.length, ?_⟩
  have filtered := filterMapPrefix (fun entry => LogicalRef.entry entry.identity)
    state.entries selected remaining unique split
  change state.entries.filter (fun entry =>
    (selectedRoots state covered).contains (.entry entry.identity)) = _
  simpa only [selected, entryRootsContains] using filtered

theorem authorityOriginReferences (state : State) (authority : AuthorityExact state) :
    (state.authority.flatMap Event.roots).filter (fun reference => logicalFamily reference == 1) =
      state.origins.map (fun origin => LogicalRef.origin origin.caller origin.id) := by
  have projection := authority.2.2.2.1 1 (by decide)
  simpa [logicalRefs, logicalFamily, List.filter_map, Function.comp_def, filterAlways, filterNever]
    using projection.symm

private theorem originRootsContains (roots : List LogicalRef) (origin : Origin) :
    (roots.filter (fun reference => logicalFamily reference == 1)).contains
      (.origin origin.caller origin.id) = roots.contains (.origin origin.caller origin.id) := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    cases root <;> simp [logicalFamily]

/-- SW-K2 startup seed: a restricted state's origins = a prefix of the state's (authority order). -/
theorem restrictOriginsPrefix (state : State) (authority : AuthorityExact state) (covered : Nat) :
    ∃ count, (restrict state covered).origins = state.origins.take count := by
  let selected := (selectedRoots state covered).filter
    (fun reference => logicalFamily reference == 1)
  let remaining := ((state.authority.drop covered).flatMap Event.roots).filter
    (fun reference => logicalFamily reference == 1)
  have roots : state.authority.flatMap Event.roots =
      selectedRoots state covered ++ (state.authority.drop covered).flatMap Event.roots := by
    simp only [selectedRoots, ← List.flatMap_append, List.take_append_drop]
  have split : state.origins.map (fun origin => LogicalRef.origin origin.caller origin.id) =
      selected ++ remaining := by
    rw [← authorityOriginReferences state authority, roots, List.filter_append]
  have unique : (state.origins.map
      (fun origin => LogicalRef.origin origin.caller origin.id)).Nodup := by
    rw [← authorityOriginReferences state authority]
    exact authority.2.1.sublist List.filter_sublist
  refine ⟨selected.length, ?_⟩
  have filtered := filterMapPrefix (fun origin => LogicalRef.origin origin.caller origin.id)
    state.origins selected remaining unique split
  change state.origins.filter (fun origin =>
    (selectedRoots state covered).contains (.origin origin.caller origin.id)) = _
  simpa only [selected, originRootsContains] using filtered

theorem chunksExact (fuel : Nat) (items : List Fvapi.Store.IndexItem)
    (adequate : items.length ≤ fuel) :
    (Fvapi.Store.chunks fuel items).flatten = items ∧
      ∀ chunk ∈ Fvapi.Store.chunks fuel items, 0 < chunk.length ∧ chunk.length ≤ 1024 := by
  induction fuel generalizing items with
  | zero =>
    have empty : items = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [empty, Fvapi.Store.chunks, List.flatten_nil, List.not_mem_nil, false_implies,
      implies_true, and_self]
  | succ fuel ih =>
    cases items with
    | nil => simp [Fvapi.Store.chunks]
    | cons head tail =>
      have remaining : ((head :: tail).drop 1024).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at adequate ⊢
        omega
      have rest := ih _ remaining
      constructor
      · simp only [Fvapi.Store.chunks, List.flatten_cons, rest.1, List.take_append_drop]
      · intro chunk member
        simp only [Fvapi.Store.chunks, List.mem_cons] at member
        rcases member with rfl | retained
        · simp only [List.length_take, List.length_cons]
          exact ⟨by omega, Nat.min_le_left _ _⟩
        · exact rest.2 chunk retained

/-- E-A56 occupancy: mapping items keeps every chunk's length, so the short-chunk count. -/
private theorem mappedChunksShort {α β : Type} (encode : α → β) (chunks : List (List α)) :
    ((chunks.map (List.map encode)).filter fun chunk => chunk.length < 512).length =
      (chunks.filter fun chunk => chunk.length < 512).length := by
  induction chunks with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons, List.filter_cons, List.length_map]
    split <;> simp_all

/-- E-A56 occupancy of the pure partition: every chunk but the last holds 1,024 items. -/
theorem chunksShort : ∀ (fuel : Nat) (items : List Fvapi.Store.IndexItem),
    ((Fvapi.Store.chunks fuel items).filter fun chunk => chunk.length < 512).length ≤ 1
  | 0, _ => by simp [Fvapi.Store.chunks]
  | _ + 1, [] => by simp [Fvapi.Store.chunks]
  | fuel + 1, item :: rest => by
    have step : Fvapi.Store.chunks (fuel + 1) (item :: rest) =
        (item :: rest).take 1024 :: Fvapi.Store.chunks fuel ((item :: rest).drop 1024) := rfl
    rw [step, List.filter_cons]
    by_cases long : 1024 ≤ (item :: rest).length
    · have notShort : ¬ ((item :: rest).take 1024).length < 512 := by
        rw [List.length_take]
        omega
      simp only [notShort, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact chunksShort fuel _
    · have empty : (item :: rest).drop 1024 = [] := List.drop_eq_nil_of_le (by omega)
      have nothing : Fvapi.Store.chunks fuel ([] : List Fvapi.Store.IndexItem) = [] := by
        cases fuel <;> rfl
      rw [empty, nothing]
      split <;> simp

private theorem mappedChunksFlatten {α β : Type} (encode : α → β) (chunks : List (List α)) :
    (chunks.map (List.map encode)).flatten = chunks.flatten.map encode := by
  induction chunks with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

theorem tailBytesExact (encode : Event → Value) (events : List Fvapi.Store.Event) :
    Fvapi.Store.tailBytes (fun event => encode (toEvent event)) events =
      tailBytes encode (events.map toEvent) := by
  simp only [Fvapi.Store.tailBytes, tailBytes, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro event _
  rw [FvapiProof.Json.Size.printSize_eq, ← FvapiProof.Json.print_exact, Array.length_toList]
  rfl

theorem checkpointRequestExact (encode : Event → Value) (state : Fvapi.Store.State)
    (covered : Nat) (limits : Limits) :
    (covered ≤ state.counters.operation ∧
      (state.authority.drop covered).length ≤ limits.tailOperations ∧
      Fvapi.Store.tailBytes (fun event => encode (toEvent event)) (state.authority.drop covered) ≤
        limits.tailBytes) ↔ CheckpointRequest encode (toState state) covered limits := by
  simp only [CheckpointRequest, FvapiProof.Store.Hist.drop_eq, chron_eq, toState, toCounters,
      ← List.map_drop,
    List.length_map,
    tailBytesExact]

theorem checkpointSuccessOfIndex (encode : Event → Value) (state : Fvapi.Store.State)
    (kind : Fvapi.Store.IndexKind) (covered : Nat) (limits : Limits)
    (request : CheckpointRequest encode (toState state) covered limits)
    (indexCorrect : IndexExact (restrict (toState state) covered) (toIndexKind kind)
      ((Fvapi.Store.index (Fvapi.Store.restrict state covered) kind).map toIndexItem)) :
    ∃ checkpoint,
      ((Fvapi.Store.checkpoint (fun event => encode (toEvent event)) state kind covered
        limits.tailOperations limits.tailBytes).mapError toError).map toCheckpoint =
          .ok checkpoint ∧
      checkpoint.kind = toIndexKind kind ∧ checkpoint.covered = covered ∧
      CheckpointExact encode (toState state) checkpoint limits.tailOperations limits.tailBytes := by
  let items := Fvapi.Store.index (Fvapi.Store.restrict state covered) kind
  let native : Fvapi.Store.Checkpoint := ⟨kind, covered, state.authority.take covered,
    Fvapi.Store.chunks items.length items, state.authority.drop covered⟩
  have produced : Fvapi.Store.checkpoint (fun event => encode (toEvent event)) state kind covered
      limits.tailOperations limits.tailBytes = .ok native := by
    rw [Fvapi.Store.checkpoint, ite_eq_left
      ((checkpointRequestExact encode state covered limits).mpr request)]
  have chunkFacts := chunksExact items.length items (Nat.le_refl _)
  refine ⟨toCheckpoint native, ?_, rfl, rfl, ?_⟩
  · simp only [produced, Except.mapError, Except.map]
  · refine ⟨request.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [toCheckpoint, native, FvapiProof.Store.Hist.take_eq, FvapiProof.Store.Hist.drop_eq,
      chron_eq, toState, ← List.map_take]
    · simp only [toCheckpoint, native, FvapiProof.Store.Hist.take_eq, FvapiProof.Store.Hist.drop_eq,
      chron_eq, toState, ← List.map_drop]
    · intro chunk member
      obtain ⟨source, present, rfl⟩ := List.mem_map.mp member
      simpa only [List.length_map] using chunkFacts.2 source present
    · show (((Fvapi.Store.chunks items.length items).map (List.map toIndexItem)).filter
          fun chunk => chunk.length < 512).length ≤ 1
      rw [mappedChunksShort]
      exact chunksShort items.length items
    · change IndexExact (restrict (toState state) covered) (toIndexKind kind)
        (((Fvapi.Store.chunks items.length items).map (List.map toIndexItem)).flatten)
      rw [mappedChunksFlatten, chunkFacts.1]
      exact indexCorrect
    · simpa only [toCheckpoint, native, FvapiProof.Store.Hist.take_eq,
        FvapiProof.Store.Hist.drop_eq,
      chron_eq, toState, ← List.map_drop, List.length_map] using request.2.1
    · simpa only [toCheckpoint, native, FvapiProof.Store.Hist.take_eq,
        FvapiProof.Store.Hist.drop_eq,
      chron_eq, toState, ← List.map_drop] using request.2.2

theorem checkpointReject (encode : Event → Value) (state : Fvapi.Store.State)
    (kind : Fvapi.Store.IndexKind) (covered : Nat) (limits : Limits)
    (rejected : ¬ CheckpointRequest encode (toState state) covered limits) :
    ((Fvapi.Store.checkpoint (fun event => encode (toEvent event)) state kind covered
      limits.tailOperations limits.tailBytes).mapError toError).map toCheckpoint =
        .error .invalid := by
  have guard := mt (checkpointRequestExact encode state covered limits).mp rejected
  rw [Fvapi.Store.checkpoint, ite_eq_right guard]
  rfl

private theorem mappedListEq {α β : Type} (encode : α → β) (back : β → α)
    (roundtrip : ∀ item, back (encode item) = item) (a b : List α) :
    a.map encode = b.map encode ↔ a = b := by
  constructor
  · intro same
    simpa [List.map_map, Function.comp_def, roundtrip] using congrArg (List.map back) same
  · intro same
    exact congrArg (List.map encode) same

private theorem indexKindEq (a b : Fvapi.Store.IndexKind) :
    toIndexKind a = toIndexKind b ↔ a = b := by
  constructor
  · intro same
    simpa only [indexKindRoundTrip] using congrArg fromIndexKind same
  · exact congrArg toIndexKind

private theorem indexExactEquals (state : State) (kind : IndexKind) (oracle : List IndexItem)
    (correct : IndexExact state kind oracle) (items : List IndexItem) :
    IndexExact state kind items ↔ items = oracle := by
  constructor
  · intro exactness
    exact indexExactUnique exactness correct
  · intro same
    cases same
    exact correct

theorem adoptionGuardExact (encode : Event → Value) (state : Fvapi.Store.State)
    (old proposed : Fvapi.Store.Checkpoint) (limits : Limits)
    (indexCorrect : IndexExact (restrict (toState state) proposed.covered)
      (toIndexKind proposed.kind)
      ((Fvapi.Store.index (Fvapi.Store.restrict state proposed.covered) proposed.kind).map
        toIndexItem)) :
    (old.kind = proposed.kind ∧ old.covered ≤ proposed.covered ∧
      proposed.covered ≤ state.authority.length ∧ proposed.covered ≤ state.counters.operation ∧
      proposed.source = state.authority.take proposed.covered ∧
      proposed.tail = state.authority.drop proposed.covered ∧
      (∀ chunk ∈ proposed.chunks, 0 < chunk.length ∧ chunk.length ≤ 1024) ∧
      (proposed.chunks.filter fun chunk => chunk.length < 512).length ≤ 1 ∧
      proposed.chunks.flatten = Fvapi.Store.index (Fvapi.Store.restrict state proposed.covered)
        proposed.kind ∧
      proposed.tail.length ≤ limits.tailOperations ∧
      Fvapi.Store.tailBytes (fun event => encode (toEvent event)) proposed.tail ≤
        limits.tailBytes) ↔
      CheckpointAdoption encode (toState state) (toCheckpoint old) (toCheckpoint proposed)
        limits.tailOperations limits.tailBytes := by
  simp only [CheckpointAdoption, TailPreserved, CheckpointExact, toCheckpoint,
    mappedChunksFlatten, mappedChunksShort, indexExactEquals _ _ _ indexCorrect]
  simp only [chron_eq, toState, FvapiProof.Store.Hist.take_eq, FvapiProof.Store.Hist.drop_eq,
    FvapiProof.Store.Hist.length_eq, toCounters, ← List.map_take, ← List.map_drop, List.length_map,
    FvapiProof.Store.Formats.forall_mem_map_exact, mappedListEq _ _ eventRoundTrip,
    mappedListEq _ _ indexItemRoundTrip, indexKindEq, ← tailBytesExact]
  simp [and_assoc, and_left_comm, and_comm]

theorem adoptCheckpointOfIndex (encode : Event → Value) (state : Fvapi.Store.State)
    (old proposed : Fvapi.Store.Checkpoint) (limits : Limits)
    (indexCorrect : IndexExact (restrict (toState state) proposed.covered)
      (toIndexKind proposed.kind)
      ((Fvapi.Store.index (Fvapi.Store.restrict state proposed.covered) proposed.kind).map
        toIndexItem)) :
    (((Fvapi.Store.adoptCheckpoint (fun event => encode (toEvent event)) state old proposed
      limits.tailOperations limits.tailBytes).mapError toError).map toCheckpoint =
        .ok (toCheckpoint proposed) ↔
      CheckpointAdoption encode (toState state) (toCheckpoint old) (toCheckpoint proposed)
        limits.tailOperations limits.tailBytes) ∧
    (¬ CheckpointAdoption encode (toState state) (toCheckpoint old) (toCheckpoint proposed)
      limits.tailOperations limits.tailBytes →
      ((Fvapi.Store.adoptCheckpoint (fun event => encode (toEvent event)) state old proposed
        limits.tailOperations limits.tailBytes).mapError toError).map toCheckpoint =
          .error .invalid) := by
  have exactness := adoptionGuardExact encode state old proposed limits indexCorrect
  by_cases accepted : CheckpointAdoption encode (toState state) (toCheckpoint old)
      (toCheckpoint proposed) limits.tailOperations limits.tailBytes
  · have guard := exactness.mpr accepted
    simp only [Fvapi.Store.adoptCheckpoint, ite_eq_left guard, Except.mapError, Except.map,
      accepted, not_true_eq_false, false_implies, and_self]
  · have guard := mt exactness.mp accepted
    simp only [Fvapi.Store.adoptCheckpoint, ite_eq_right guard, Except.mapError, Except.map,
      toError, accepted, reduceCtorEq, iff_self, not_false_eq_true, true_implies, and_self]

theorem checkpointFieldsOfPrefixes (base : PureSurface)
    (prefixes : ∀ state : State, state.Valid → ∀ covered a b,
      a ∈ currentRows (restrict state covered) → b ∈ currentRows (restrict state covered) →
      a.origin.kind = .miss → b.origin.kind = .miss → a.Open → b.Open →
      a.caller = b.caller → a.origin.keys = b.origin.keys → a.id = b.id) :
    CheckpointExactFor (FvapiSpec.Store.Formats.bindCheckpoint base) := by
  have indexFor (state : State) (valid : state.Valid) (covered : Nat)
      (kind : Fvapi.Store.IndexKind) :
      IndexExact (restrict (toState (fromState state)) covered) (toIndexKind kind)
        ((Fvapi.Store.index (Fvapi.Store.restrict (fromState state) covered) kind).map
          toIndexItem) := by
    apply restrictIndexOfOpenMiss (fromState state) (by simpa only [stateSpecRoundTrip] using valid)
    simpa only [stateSpecRoundTrip] using prefixes state valid covered
  constructor
  · intro encode state kind covered limits valid _
    constructor
    · intro request
      simpa only [FvapiSpec.Store.Formats.bindCheckpoint, stateSpecRoundTrip,
        indexKindSpecRoundTrip] using checkpointSuccessOfIndex encode (fromState state)
          (fromIndexKind kind) covered limits
          (by simpa only [stateSpecRoundTrip] using request)
          (indexFor state valid covered (fromIndexKind kind))
    · intro rejected
      exact checkpointReject encode (fromState state) (fromIndexKind kind) covered limits
        (by simpa only [stateSpecRoundTrip] using rejected)
  · intro encode state old proposed limits valid _
    simpa only [FvapiSpec.Store.Formats.bindCheckpoint, stateSpecRoundTrip,
      checkpointSpecRoundTrip] using adoptCheckpointOfIndex encode (fromState state)
        (fromCheckpoint old) (fromCheckpoint proposed) limits
        (indexFor state valid proposed.covered (fromIndexKind proposed.kind))

theorem restrictOpenMissUnique (state : State) (valid : state.Valid) (covered : Nat) :
    OpenMissUnique (restrict state covered) := by
  obtain ⟨count, rows⟩ := restrictRowsPrefix state valid.2.2.1 covered
  have selected := stateOpenMissHistory state valid (min count state.revisions.length)
    (Nat.min_le_right _ _)
  let selectedState : State := { state with
    revisions := state.revisions.take (min count state.revisions.length) }
  have sameRows : selectedState.revisions = (restrict state covered).revisions := by
    change state.revisions.take (min count state.revisions.length) = _
    rw [rows, ← List.take_take, List.take_length]
  exact (openMissUniqueRows _ _ sameRows).mp selected

theorem checkpointFieldExact (base : PureSurface) :
    CheckpointExactFor (FvapiSpec.Store.Formats.bindCheckpoint base) :=
  checkpointFieldsOfPrefixes base restrictOpenMissUnique

#print axioms checkpointFieldExact
#print axioms restrictOpenMissUnique
#print axioms checkpointFieldsOfPrefixes
#print axioms adoptCheckpointOfIndex
#print axioms checkpointReject
#print axioms checkpointSuccessOfIndex
#print axioms chunksExact
#print axioms restrictRowsPrefix
#print axioms restrictIndexOfOpenMiss
#print axioms logicalRefBeqExact
#print axioms selectedRootsExact
#print axioms restrictExact

end FvapiProof.Store.Model
