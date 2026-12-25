import FvapiProof.Store.Formats.ModelValues
import FvapiSpec.StoreModel
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

@[simp] theorem factsValidExact (facts : Fvapi.Store.Facts) :
    facts.Valid ↔ (toFacts facts).Valid := by
  constructor
  · rintro ⟨clock, entropy⟩
    refine ⟨clock, ?_⟩
    intro event member
    rcases List.mem_map.mp member with ⟨source, found, rfl⟩
    cases source <;> exact entropy _ found
  · rintro ⟨clock, entropy⟩
    refine ⟨clock, ?_⟩
    intro event member
    have valid := entropy (toEntropy event) (List.mem_map.mpr ⟨event, member, rfl⟩)
    cases event <;> exact valid

@[simp] theorem actorValidExact (actor : Fvapi.Store.Actor) : actor.Valid ↔ (toActor actor).Valid :=
  Iff.rfl

@[simp] theorem contextValidExact (context : Fvapi.Store.Context) (route : String) :
    context.Valid route ↔ (toContext context).Valid route := by
  simp only [Fvapi.Store.Context.Valid, Context.Valid, toContext, Formats.text_equal,
    actorValidExact]
  rw [Formats.payload_admissible]
  rfl

@[simp] theorem intentValidExact (intent : Fvapi.Store.Intent) :
    intent.Valid ↔ (toIntent intent).Valid := Iff.rfl

@[simp] theorem keysValidExact (keys : Fvapi.Store.Keys) :
    keys.Valid ↔ (toKeys keys).Valid := Iff.rfl

@[simp] theorem keysNonemptyExact (keys : Fvapi.Store.Keys) :
    keys.Nonempty ↔ (toKeys keys).Nonempty := by
  cases keys
  simp [Fvapi.Store.Keys.Nonempty, Keys.Nonempty, toKeys]

@[simp] theorem entryIdValidExact (entry : Fvapi.Store.EntryId) :
    Fvapi.Store.entryIdValid entry ↔ entryIdValid (toEntryId entry) := Iff.rfl

@[simp] theorem blobValidExact (ref : Fvapi.Store.BlobRef) :
    ref.Valid ↔ (toBlobRef ref).Valid := Iff.rfl

@[simp] theorem recordValidExact (ref : Fvapi.Store.AnyRecordRef) :
    ref.Valid ↔ (toAnyRecordRef ref).Valid := Iff.rfl

theorem commandWellFormedExact (facts : Fvapi.Store.Facts) (command : Fvapi.Store.Command) :
    Fvapi.Store.commandWellFormed facts command ↔ commandWellFormed (toFacts facts)
      (toCommand command) := by
  cases command <;>
    simp [Fvapi.Store.commandWellFormed, commandWellFormed, toCommand, toLookup, toCheck,
      toUpdate, toAdmission, toSemanticFailure, toFacts, toEntry, toResolved,
      Formats.payload_admissible, Fvapi.Store.entryIdValid, entryIdValid]
  all_goals first | (intros; rfl) | skip
  case check request =>
    cases request.verification <;> simp [toCheckVerification]
    all_goals intros; rfl
  case provision caller ref =>
    cases ref with
    | mk kind digest bytes =>
      cases kind <;> simp [Formats.Convert.record, Formats.Convert.kind]
      all_goals intros; rfl

private theorem decideMapEq {α β : Type} [DecidableEq α] [DecidableEq β]
    (forward : α → β) (back : β → α) (roundtrip : ∀ value, back (forward value) = value)
    (left right : α) : decide (forward left = forward right) = decide (left = right) := by
  by_cases same : left = right
  · subst right
    simp
  · have different : forward left ≠ forward right := by
      intro equal
      exact same (by simpa only [roundtrip] using congrArg back equal)
    simp [same, different]

@[simp] theorem originKindBeq (left right : Fvapi.Store.OriginKind) :
    (toOriginKind left == toOriginKind right) = (left == right) := by
  change decide (toOriginKind left = toOriginKind right) = decide (left = right)
  exact decideMapEq _ _ originKindRoundTrip _ _

@[simp] theorem rowStateBeq (left right : Fvapi.Store.RowState) :
    (toRowState left == toRowState right) = (left == right) := by
  change decide (toRowState left = toRowState right) = decide (left = right)
  exact decideMapEq _ _ rowStateRoundTrip _ _

@[simp] theorem keysBeq (left right : Fvapi.Store.Keys) :
    (toKeys left == toKeys right) = (left == right) := by
  change decide (toKeys left = toKeys right) = decide (left = right)
  exact decideMapEq _ _ keysRoundTrip _ _

theorem latestRowExact (state : Fvapi.Store.State) (caller id : String) :
    (Fvapi.Store.latestRow state caller id).map toRow = latestRow (toState state) caller id := by
  simp only [Fvapi.Store.latestRow, FvapiProof.Store.Hist.findNewest?_eq, latestRow, chron_eq,
      toState,
    ← List.map_reverse, List.find?_map, Function.comp_def, toRow]

theorem currentRowsExact (state : Fvapi.Store.State) :
    (Fvapi.Store.currentRows state).map toRow = currentRows (toState state) := by
  simp only [FvapiProof.Store.TierB.currentRows_listMeaning, currentRows, chron_eq, toState,
    List.filter_map, Function.comp_def]
  congr 2
  funext row
  change ((Fvapi.Store.latestRow state row.caller row.id).map
    (fun selected => selected.revision == row.revision)).getD false =
    ((latestRow (toState state) row.caller row.id).map
      (fun selected => selected.revision == row.revision)).getD false
  rw [← latestRowExact]
  simp only [Option.map_map, Function.comp_def, toRow]

theorem idempotentOriginExact (state : Fvapi.Store.State) (caller key : String) :
    (Fvapi.Store.idempotentOrigin state caller key).map toOrigin =
      idempotentOrigin (toState state) caller key := by
  simp only [FvapiProof.Store.TierB.idempotentOrigin_listMeaning, idempotentOrigin,
    chron_eq, toState, List.find?_map, Function.comp_def, toOrigin]
  have requests : toOriginKind Fvapi.Store.OriginKind.request = OriginKind.request := rfl
  simp only [← requests, originKindBeq]

theorem coalescingRowExact (state : Fvapi.Store.State) (caller : String) (keys : Fvapi.Store.Keys) :
    (Fvapi.Store.coalescingRow state caller keys).map toRow =
      coalescingRow (toState state) caller (toKeys keys) := by
  simp only [FvapiProof.Store.TierB.coalescingRow_listMeaning, coalescingRow, ← currentRowsExact,
      List.find?_map,
    Function.comp_def, toRow, toOrigin]
  have misses : toOriginKind Fvapi.Store.OriginKind.miss = OriginKind.miss := rfl
  have queued : toRowState Fvapi.Store.RowState.queued = RowState.queued := rfl
  have proving : toRowState Fvapi.Store.RowState.beingProved = RowState.beingProved := rfl
  simp only [← misses, ← queued, ← proving, originKindBeq, rowStateBeq, keysBeq]

theorem latestEntryRevisionExact (state : Fvapi.Store.State) (id : String) :
    Fvapi.Store.latestEntryRevision state id = latestEntryRevision (toState state) id := by
  simp only [FvapiProof.Store.TierB.latestEntryRevision_listMeaning, latestEntryRevision,
      chron_eq, toState,
    List.filter_map, List.map_map, Function.comp_def, toEntry, toEntryId]

theorem requestReplayExact (state : Fvapi.Store.State) (context : Fvapi.Store.Context)
    (key : Option String) : (Fvapi.Store.requestReplay state context key).map toOrigin =
      requestReplay (toState state) (toContext context) key := by
  cases key <;> simp only [Fvapi.Store.requestReplay, requestReplay, Option.bind_none,
    Option.bind_some, Option.map_none, idempotentOriginExact, toContext, toActor]

@[simp] theorem allocatedIdsExact (state : Fvapi.Store.State) :
    Fvapi.Store.allocatedIds state = allocatedIds (toState state) := by
  simp only [Fvapi.Store.allocatedIds, allocatedIds, Fvapi.Store.rowIds, rowIds,
    Fvapi.Store.answerIds, answerIds, FvapiProof.Store.Hist.map_eq, chron_eq, toState, List.map_map,
    Function.comp_def, toOrigin, toAnswer]

theorem needsRowExact (state : Fvapi.Store.State) (command : Fvapi.Store.Command) :
    Fvapi.Store.needsRow state command = needsRow (toState state) (toCommand command) := by
  cases command <;> simp only [Fvapi.Store.needsRow, needsRow, toCommand, toLookup,
    ← requestReplayExact, ← coalescingRowExact, Option.isNone_map]
  rfl

theorem needsAnswerExact (command : Fvapi.Store.Command) :
    Fvapi.Store.needsAnswer command = needsAnswer (toCommand command) := by
  cases command <;> rfl

end FvapiProof.Store.Model
