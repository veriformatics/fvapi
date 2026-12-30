import FvapiProof.Store.Model.StructureBridge
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

@[simp] theorem fromEntryIdEq (left right : EntryId) :
    fromEntryId left = fromEntryId right ↔ left = right := by
  constructor
  · intro equal
    simpa only [entryIdSpecRoundTrip] using congrArg toEntryId equal
  · exact congrArg fromEntryId

@[simp] theorem fromEntryIdBeq (left right : EntryId) :
    (fromEntryId left == fromEntryId right) = (left == right) := by
  change decide (fromEntryId left = fromEntryId right) = decide (left = right)
  simp only [fromEntryIdEq]

@[simp] theorem fromKindEq (left right : Kind) : fromKind left = fromKind right ↔ left = right := by
  constructor
  · intro equal
    simpa only [kindSpecRoundTrip] using congrArg toKind equal
  · exact congrArg fromKind

@[simp] theorem fromLogicalRefEq (left right : LogicalRef) :
    fromLogicalRef left = fromLogicalRef right ↔ left = right := by
  constructor
  · intro equal
    simpa only [logicalRefSpecRoundTrip] using congrArg toLogicalRef equal
  · exact congrArg fromLogicalRef

@[simp] theorem entryAtFrom (state : State) (identity : EntryId) :
    Fvapi.Store.entryAt (fromState state) (fromEntryId identity) =
      (entryAt state identity).map fromEntry := by
  simp [Fvapi.Store.entryAt, entryAt, fromState, List.find?_map, Function.comp_def,
    fromEntry, fromEntryIdBeq]

@[simp] theorem latestEntryRevisionFrom (state : State) (id : String) :
    Fvapi.Store.latestEntryRevision (fromState state) id = latestEntryRevision state id := by
  simpa only [stateSpecRoundTrip] using latestEntryRevisionExact (fromState state) id

@[simp] theorem deliveriesFrom (state : State) :
    (fromState state).deliveries.toList = state.deliveries := by
  simp [fromState]

@[simp] theorem blobMatchesFrom (value : Fvapi.Json.Value) (ref : BlobRef) :
    Fvapi.Store.BlobMatches value (fromBlobRef ref) ↔ BlobMatches value ref := Iff.rfl

@[simp] theorem actorMatchesFrom (actor : Actor) (value : Fvapi.Json.Value) :
    Fvapi.Store.ActorMatches (fromActor actor) value ↔ ActorMatches actor value := Iff.rfl

@[simp] theorem keyMatchesFrom (keys : Keys) (entry : Entry) :
    Fvapi.Store.keyMatches (fromKeys keys) (fromEntry entry) ↔ keyMatches keys entry := Iff.rfl

@[simp] theorem committedChallengeFrom (state : State) (receipt : Fvapi.Json.Value) :
    Fvapi.Store.CommittedChallenge (fromState state) receipt ↔
      CommittedChallenge state receipt := by
  simp only [Fvapi.Store.CommittedChallenge, CommittedChallenge, fromState,
    FvapiProof.Store.Hist.mem_ofList]
  constructor
  · rintro ⟨ref, member, kind, digest, bytes, event, eventMember, command, generation, rooted⟩
    change ref ∈ state.descriptors.map fromAnyRecordRef at member
    rcases List.mem_map.mp member with ⟨source, selected, rfl⟩
    change event ∈ state.authority.map fromEvent at eventMember
    rcases List.mem_map.mp eventMember with ⟨sourceEvent, eventSelected, rfl⟩
    refine ⟨source, selected, ?_, digest, bytes, sourceEvent, eventSelected,
      command, generation, ?_⟩
    · change fromKind source.kind = fromKind Kind.challenge at kind
      exact (fromKindEq _ _).mp kind
    · change fromLogicalRef (.descriptor source) ∈ sourceEvent.roots.map fromLogicalRef at rooted
      rcases List.mem_map.mp rooted with ⟨reference, referenceMember, equal⟩
      exact (fromLogicalRefEq _ _).mp equal ▸ referenceMember
  · rintro ⟨ref, member, kind, digest, bytes, event, eventMember, command, generation, rooted⟩
    refine ⟨fromAnyRecordRef ref, List.mem_map.mpr ⟨ref, member, rfl⟩,
      ?_, digest, bytes, fromEvent event, List.mem_map.mpr ⟨event, eventMember, rfl⟩,
      command, generation, ?_⟩
    · change fromKind ref.kind = fromKind Kind.challenge
      exact congrArg fromKind kind
    · exact List.mem_map.mpr ⟨.descriptor ref, rooted, rfl⟩

@[simp] theorem issueEntryRetainedFrom (state : State) (receipt : Fvapi.Json.Value) :
    Fvapi.Store.IssueEntryRetained (fromState state) receipt ↔
      IssueEntryRetained state receipt := by
  simp only [Fvapi.Store.IssueEntryRetained, IssueEntryRetained, fromState,
    FvapiProof.Store.Hist.mem_ofList]
  constructor
  · rintro ⟨entry, member, matching⟩
    change entry ∈ state.entries.map fromEntry at member
    obtain ⟨source, selected, rfl⟩ := List.mem_map.mp member
    exact ⟨source, selected, matching⟩
  · rintro ⟨entry, member, matching⟩
    exact ⟨fromEntry entry, List.mem_map.mpr ⟨entry, member, rfl⟩, matching⟩

@[simp] theorem checkOffersFrom (state : State) (request : Check) :
    Fvapi.Store.CheckOffers (fromState state) (fromCheck request) ↔ CheckOffers state request := by
  cases chosen : request.verification <;>
    simp [Fvapi.Store.CheckOffers, CheckOffers, fromCheck, fromCheckVerification, chosen,
      entryAtFrom, fromEntry, blobMatchesFrom]
  all_goals intros; rfl

/-- E-A53: the content/actor caller join carries over the context conversion verbatim. -/
theorem callerBoundFrom (context : Context) :
    (fromContext context).CallerBound ↔ context.CallerBound := by
  simp [Fvapi.Store.Context.CallerBound, Context.CallerBound, fromContext, fromActor]

theorem callerBindingsFrom (state : State) (command : Command) :
    Fvapi.Store.callerBindings (fromState state) (fromCommand command) ↔
      callerBindings state command := by
  cases command <;>
    simp only [Fvapi.Store.callerBindings, callerBindings, fromCommand]
  all_goals first | rfl | exact callerBoundFrom _ | skip
  case lookup request =>
    cases chosen : request.selected <;>
      simp [fromLookup, chosen, entryAtFrom, fromEntry,
        Fvapi.Store.ActorMatches, ActorMatches, Fvapi.Store.BlobMatches, BlobMatches,
        Fvapi.Store.keyMatches, keyMatches, fromContext, fromActor, fromBlobRef, fromDigest,
        fromKeys, Fvapi.Store.Context.CallerBound, Context.CallerBound]
    all_goals intros; rfl
  case check request =>
    change ((fromContext request.context).CallerBound ∧
      Fvapi.Store.ActorMatches (fromActor request.context.actor) request.issuance ∧ _) ↔ _
    rw [callerBoundFrom, actorMatchesFrom request.context.actor request.issuance,
      checkOffersFrom state request]
    simp [fromCheck, entryAtFrom, fromEntry, fromContext, fromBlobRef, fromDigest]
    intros
    rfl
  case admit request =>
    rw [committedChallengeFrom]
    simp [fromAdmission, fromEntry, fromContext, fromActor, Fvapi.Store.Context.CallerBound,
      Context.CallerBound]
  case issue caller receipt =>
    exact and_congr (issueEntryRetainedFrom state receipt) Iff.rfl

theorem ownerAllowedFrom (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (state : State) (command : Command) :
    Fvapi.Store.ownerAllowed implementation (fromState state) (fromCommand command) ↔
      ownerAllowed policy state command := by
  cases command with
  | request => rfl
  | lookup request =>
    simpa only [Fvapi.Store.ownerAllowed, ownerAllowed, fromCommand, stateSpecRoundTrip,
      lookupSpecRoundTrip] using bridge.1 (fromState state) (fromLookup request)
  | check request =>
    simpa only [Fvapi.Store.ownerAllowed, ownerAllowed, fromCommand, stateSpecRoundTrip,
      checkSpecRoundTrip] using bridge.2.1 (fromState state) (fromCheck request)
  | update request =>
    change (∀ old ∈ Fvapi.Store.latestRow (fromState state) request.context.actor.caller request.id,
      implementation.workflow (fromState state) old (fromUpdate request) = true) ↔ _
    rw [latestRowFrom]
    simp only [ownerAllowed, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall_congr' fun old => imp_congr_right fun _ => by
      simpa only [stateSpecRoundTrip, rowSpecRoundTrip, updateSpecRoundTrip] using
        bridge.2.2.1 (fromState state) (fromRow old) (fromUpdate request)
  | admit request =>
    simpa only [Fvapi.Store.ownerAllowed, ownerAllowed, fromCommand, stateSpecRoundTrip,
      admissionSpecRoundTrip] using bridge.2.2.2.1 (fromState state) (fromAdmission request)
  | issue caller receipt =>
    simpa only [Fvapi.Store.ownerAllowed, ownerAllowed, fromCommand, stateSpecRoundTrip] using
      bridge.2.2.2.2.1 (fromState state) caller receipt
  | semanticFailure request =>
    simpa only [Fvapi.Store.ownerAllowed, ownerAllowed, fromCommand, stateSpecRoundTrip,
      semanticFailureSpecRoundTrip] using
        bridge.2.2.2.2.2.1 (fromState state) (fromSemanticFailure request)
  | provision caller ref =>
    simpa only [Fvapi.Store.ownerAllowed, ownerAllowed, fromCommand, stateSpecRoundTrip,
      anyRecordRefSpecRoundTrip] using bridge.2.2.2.2.2.2 (fromState state) (fromAnyRecordRef ref)
  | noop => rfl

end FvapiProof.Store.Model
