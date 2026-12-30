import FvapiProof.Store.SnapshotAcquire
import FvapiProof.Store.SnapshotReadLists
import FvapiProof.Store.SnapshotReadBridge
import FvapiProof.Store.SurfaceIndex
import FvapiProof.Store.SnapshotFactoryBasic
import FvapiProof.Store.StartupProject
import FvapiProof.Store.StartupCurrent

open private Fvapi.Store.rowSnapshot Fvapi.Store.selectedRows Fvapi.Store.knownMembers
  from FvapiRef.Store.ReadValues

/-! Collection reads over a sealed root: `readCollectionWithSelector` returns exactly the items
the reviewed `CollectionDenotes` fixes, read from the root's own world + bindings. -/
namespace FvapiProof.Store.SnapshotCollections

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreModel

theorem to_address_model (a : Fvapi.Store.AddressMap) :
    toAddress a = FvapiProof.Store.StartupSound.modelAddress a := by
  funext logical
  simp only [toAddress, FvapiProof.Store.StartupSound.modelAddress,
    FvapiProof.Store.Formats.model_record]

section Common

variable {hash : Hash} {limits : Limits} {S : State} {A : AddressMap} {W : World}
  {r : RecordRef .generation}

/-- A state object's logical name is an authority root, hence reachable and stored. -/
theorem logical_stored (rep : Representation hash limits S A W r) {logical : LogicalRef}
    (inside : logical ∈ logicalRefs S) : Stored hash W (.record (A logical)) := by
  have rootIn : logical ∈ S.authority.flatMap Event.roots :=
    rep.2.1.1.2.2.1.2.2.1.subset inside
  have reached := FvapiProof.Store.SnapshotLocal.roots_reachable rep logical rootIn
  obtain ⟨_, _, members, stored, _⟩ := rep.2.2.2.2.1
  exact stored _ ((members _).mpr reached)

theorem audit_logical {a : Audit} (inside : a ∈ S.audits) : LogicalRef.audit a.ordinal ∈
    logicalRefs S := by
  simp only [logicalRefs, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inr ⟨a, inside, rfl⟩))))

theorem answer_logical {a : Answer} (inside : a ∈ S.answers) :
    LogicalRef.answer a.caller a.id ∈ logicalRefs S := by
  simp only [logicalRefs, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inr ⟨a, inside, rfl⟩)))

theorem row_logical {row : Row} (inside : row ∈ S.revisions) :
    LogicalRef.row row.caller row.id row.revision ∈ logicalRefs S := by
  simp only [logicalRefs, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inl (.inr ⟨row, inside, rfl⟩)))))

theorem entry_logical {e : Entry} (inside : e ∈ S.entries) :
    LogicalRef.entry e.identity ∈ logicalRefs S := by
  simp only [logicalRefs, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨e, inside, rfl⟩))))))

end Common

theorem guard_pass {query : Query} (valid : query.Valid) :
    ¬ (¬ Fvapi.Store.ScalarDenotes .token (.str query.caller) ∨
      ¬ Fvapi.Store.collectionFilterValid (fromCollection query.collection).name
        query.filters = true ∨
      ¬ Fvapi.Store.JsonValid query.filters) := by
  have native : (fromQuery query).Valid :=
    (FvapiProof.Store.Snapshot.queryValidExact (fromQuery query)).mpr
      (by rw [querySpecRoundTrip]; exact valid)
  obtain ⟨token, json, filter⟩ := native
  rintro (bad | bad | bad)
  · exact bad token
  · exact bad filter
  · exact bad json

theorem entry_id_beq (a b : Fvapi.Store.EntryId) : (toEntryId a == toEntryId b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  cases a
  cases b
  simp [toEntryId]

/-- Reviewed and production entry lookup agree. -/
theorem entry_at_exact (s : Fvapi.Store.State) (e : Fvapi.Store.EntryId) :
    entryAt (toState s) (toEntryId e) = (Fvapi.Store.entryAt s e).map toEntry := by
  simp only [entryAt, Fvapi.Store.entryAt, toState, chron_eq, FvapiProof.Store.Hist.find?_eq,
    List.find?_map, Function.comp_def]
  have same : (fun x => (toEntry x).identity == toEntryId e) = (fun x => x.identity == e) := by
    funext x
    simp only [toEntry, entry_id_beq]
  rw [same]

theorem entry_from_value (v : Fvapi.Json.Value) :
    entryFromValue v = toEntryId (Fvapi.Store.entryId v) := rfl

/-- An optional ident filter field is absent or a string. -/
theorem ident_member {fields : List Field} {v : Fvapi.Json.Value} {name : String}
    {needed : Bool} (shape : Denotes (.record fields) v)
    (included : (name, needed, atom .ident) ∈ fields) :
    member v name = none ∨ ∃ text, member v name = some (.str text) := by
  cases found : member v name with
  | none => exact .inl rfl
  | some c =>
    have denotes := FvapiProof.Store.SnapshotLocal.field_denotes shape included found
    cases c <;> simp only [atom, Denotes, ScalarDenotes] at denotes
    exact .inr ⟨_, rfl⟩

theorem missing_exact (s : Fvapi.Store.State) (query : Query) (valid : query.Valid) :
    (Fvapi.Store.collectionMissingTarget s query.caller (fromCollection query.collection).name
      query.filters).map toPinError = missingTarget (toState s) query := by
  obtain ⟨collection, caller, filters⟩ := query
  cases collection
  case attempts =>
    simp [Fvapi.Store.collectionMissingTarget, missingTarget, fromCollection,
      Fvapi.Store.Collection.name, toState, List.any_map, Function.comp_def, toRow]
    split <;> rfl
  case otherMatches =>
    simp only [Fvapi.Store.collectionMissingTarget, missingTarget, fromCollection,
      Fvapi.Store.Collection.name, entry_from_value, entry_at_exact, Option.isSome_map]
    cases found : Fvapi.Store.entryAt s (Fvapi.Store.entryId (Fvapi.Store.field filters "hit")) <;>
      simp [found, toPinError]
  case entries | entryHeads =>
    rcases ident_member (name := "id") valid.2.1 (List.mem_cons_self ..) with absent |
      ⟨text, present⟩
    · have absentP : Fvapi.Store.member filters "id" = none := absent
      simp [Fvapi.Store.collectionMissingTarget, missingTarget, fromCollection,
        Fvapi.Store.Collection.name, Fvapi.Store.present, absentP]
    · have presentP : Fvapi.Store.member filters "id" = some (.str text) := present
      have presentSpec : FvapiSpec.Store.present filters "id" := by
        simp [FvapiSpec.Store.present, presentP]
      have revIff : ∀ (P : Prop),
          (@decide (FvapiSpec.Store.present filters "revision")
            (Fvapi.Store.instDecidablePresent filters "revision") = false ∨ P) ↔
          (Fvapi.Store.member filters "revision" = none ∨ P) := by
        intro P
        show (decide (Fvapi.Store.present filters "revision") = false ∨ P) ↔ _
        rw [decide_eq_false_iff_not]
        cases h : Fvapi.Store.member filters "revision" <;> simp [Fvapi.Store.present, h]
      simp [Fvapi.Store.collectionMissingTarget, missingTarget, fromCollection,
        Fvapi.Store.Collection.name, presentP, presentSpec, Fvapi.Store.textAt, toState,
        List.any_map, Function.comp_def, toEntry, toEntryId]
      simp only [revIff]
      split <;> simp [toPinError, *]
  all_goals
    simp [Fvapi.Store.collectionMissingTarget, missingTarget, fromCollection,
      Fvapi.Store.Collection.name]

theorem mapM_map {α β γ ε : Type} (f : α → β) (g : β → Except ε γ) :
    ∀ (l : List α), (l.map f).mapM g = l.mapM (fun x => g (f x))
  | [] => rfl
  | x :: rest => by simp only [List.map_cons, List.mapM_cons, mapM_map f g rest]

section Reads

variable {hash : Hash} {limits : Limits} {root : Fvapi.Store.SealedRoot}
  {rootRef : RecordRef .generation}

/-- Snapshots of state objects read from the root: every one is stored, so the read succeeds and
returns exactly the reviewed snapshots. -/
theorem snapshot_read (rep : Representation hash limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) rootRef)
    (refs : List Fvapi.Store.LogicalRef)
    (inside : ∀ logical ∈ refs, toLogicalRef logical ∈ logicalRefs (toState root.state)) :
    ∃ items, refs.mapM (fun logical => Fvapi.Store.logicalSnapshot root logical
      (Convert.hashBack hash)) = .ok items ∧
      snapshots (toAddress root.data.address) (Convert.world root.data.world)
        (refs.map toLogicalRef) items := by
  have ready : ∀ logical ∈ refs, Stored hash (Convert.world root.data.world)
      (.record (Convert.record (root.data.address logical))) := by
    intro logical member
    have stored := logical_stored rep (inside logical member)
    simpa only [toAddress, logicalRefRoundTrip, FvapiProof.Store.Formats.model_record] using stored
  have reads : ∀ logical ∈ refs, ∃ value, Fvapi.Store.logicalSnapshot root logical
      (Convert.hashBack hash) = .ok value ∧ True := by
    intro logical member
    obtain ⟨_, _, read⟩ := FvapiProof.Store.Snapshot.recordSnapshotStored hash root.data
      (root.data.address logical) (ready logical member)
    exact ⟨_, read, trivial⟩
  obtain ⟨values, computed, _⟩ := FvapiProof.Store.Snapshot.mapMRelatedSound _ (fun _ _ => True)
    refs reads
  exact ⟨values, computed,
    (FvapiProof.Store.Snapshot.snapshotsNativeExact hash root refs values ready).mp computed⟩

variable (select : Fvapi.Store.CollectionSelector) (policy : CollectionPolicy)
  (caller : String) (filters : Fvapi.Json.Value)

theorem read_requests (rep : Representation hash limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) rootRef)
    (valid : (⟨.requests, caller, filters⟩ : Query).Valid) :
    ∃ items, Fvapi.Store.readCollectionWithSelector root caller "requests" filters select
      (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState root.state) (toAddress root.data.address)
        (Convert.world root.data.world) ⟨.requests, caller, filters⟩ items := by
  have guard : ¬ (¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
      ¬ Fvapi.Store.collectionFilterValid "requests" filters = true ∨
      ¬ Fvapi.Store.JsonValid filters) := guard_pass valid
  have missing : Fvapi.Store.collectionMissingTarget root.state caller "requests" filters =
      none := by simp [Fvapi.Store.collectionMissingTarget]
  have kind : Fvapi.Store.internalKind "requests" = none := rfl
  obtain ⟨items, computed, related⟩ := snapshot_read rep
    ((root.state.audits.filter fun audit => audit.context.actor.caller == caller).map
      fun audit => .audit audit.ordinal) (by
        intro logical member
        simp only [List.mem_map, FvapiProof.Store.Hist.filter_eq, List.mem_filter] at member
        obtain ⟨audit, ⟨auditIn, _⟩, rfl⟩ := member
        exact audit_logical (S := toState root.state) (a := toAudit audit)
          (List.mem_map_of_mem auditIn))
  refine ⟨items, ?_, valid, ?_⟩
  · unfold Fvapi.Store.readCollectionWithSelector
    simp only [guard, ↓reduceIte, missing, kind, bind_pure]
    rw [mapM_map] at computed
    exact computed
  · have same : (((root.state.audits.filter fun audit => audit.context.actor.caller == caller).map
        fun audit => Fvapi.Store.LogicalRef.audit audit.ordinal).map toLogicalRef) =
        ((toState root.state).audits.filter fun audit =>
          audit.context.actor.caller == caller).map fun audit => .audit audit.ordinal := by
      simp [toState, List.filter_map, Function.comp_def, toAudit, toContext, toActor,
        toLogicalRef]
    rw [same] at related
    exact related

theorem read_answers (rep : Representation hash limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) rootRef)
    (valid : (⟨.answers, caller, filters⟩ : Query).Valid) :
    ∃ items, Fvapi.Store.readCollectionWithSelector root caller "answers" filters select
      (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState root.state) (toAddress root.data.address)
        (Convert.world root.data.world) ⟨.answers, caller, filters⟩ items := by
  have guard : ¬ (¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
      ¬ Fvapi.Store.collectionFilterValid "answers" filters = true ∨
      ¬ Fvapi.Store.JsonValid filters) := guard_pass valid
  have missing : Fvapi.Store.collectionMissingTarget root.state caller "answers" filters =
      none := by simp [Fvapi.Store.collectionMissingTarget]
  have kind : Fvapi.Store.internalKind "answers" = none := rfl
  obtain ⟨items, computed, related⟩ := snapshot_read rep
    ((root.state.answers.filter fun answer => answer.caller == caller).map
      fun answer => .answer answer.caller answer.id) (by
        intro logical member
        simp only [List.mem_map, FvapiProof.Store.Hist.filter_eq, List.mem_filter] at member
        obtain ⟨answer, ⟨answerIn, _⟩, rfl⟩ := member
        exact answer_logical (S := toState root.state) (a := toAnswer answer)
          (List.mem_map_of_mem answerIn))
  refine ⟨items, ?_, valid, ?_⟩
  · unfold Fvapi.Store.readCollectionWithSelector
    simp only [guard, ↓reduceIte, missing, kind, bind_pure]
    rw [mapM_map] at computed
    exact computed
  · have same : (((root.state.answers.filter fun answer => answer.caller == caller).map
        fun answer => Fvapi.Store.LogicalRef.answer answer.caller answer.id).map toLogicalRef) =
        ((toState root.state).answers.filter fun answer => answer.caller == caller).map
          fun answer => .answer answer.caller answer.id := by
      simp [toState, List.filter_map, Function.comp_def, toAnswer, toLogicalRef]
    rw [same] at related
    exact related

theorem read_changes (rep : Representation hash limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) rootRef)
    (valid : (⟨.changes, caller, filters⟩ : Query).Valid) :
    ∃ items, Fvapi.Store.readCollectionWithSelector root caller "changes" filters select
      (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState root.state) (toAddress root.data.address)
        (Convert.world root.data.world) ⟨.changes, caller, filters⟩ items := by
  have guard : ¬ (¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
      ¬ Fvapi.Store.collectionFilterValid "changes" filters = true ∨
      ¬ Fvapi.Store.JsonValid filters) := guard_pass valid
  have missing : Fvapi.Store.collectionMissingTarget root.state caller "changes" filters =
      none := by simp [Fvapi.Store.collectionMissingTarget]
  have kind : Fvapi.Store.internalKind "changes" = none := rfl
  obtain ⟨items, computed, related⟩ := snapshot_read rep
    ((root.state.revisions.filter fun row => row.caller == caller &&
      Fvapi.Store.numberAt filters "since" < row.seq).map
        fun row => .row row.caller row.id row.revision) (by
        intro logical member
        simp only [List.mem_map, FvapiProof.Store.Hist.filter_eq, List.mem_filter] at member
        obtain ⟨row, ⟨rowIn, _⟩, rfl⟩ := member
        exact row_logical (S := toState root.state) (row := toRow row)
          (List.mem_map_of_mem rowIn))
  refine ⟨items, ?_, valid, ?_⟩
  · unfold Fvapi.Store.readCollectionWithSelector
    simp only [guard, ↓reduceIte, missing, kind, bind_pure]
    rw [mapM_map] at computed
    exact computed
  · have same : (((root.state.revisions.filter fun row => row.caller == caller &&
        Fvapi.Store.numberAt filters "since" < row.seq).map
          fun row => Fvapi.Store.LogicalRef.row row.caller row.id row.revision).map toLogicalRef) =
        ((toState root.state).revisions.filter fun row => row.caller == caller &&
          numberAt filters "since" < row.seq).map
            fun row => .row row.caller row.id row.revision := by
      simp [toState, List.filter_map, Function.comp_def, toRow, toLogicalRef]
      rfl
    rw [same] at related
    exact related

end Reads

section Members

variable {hash : Hash} {limits : Limits} {root : Fvapi.Store.SealedRoot}
  {rootRef : RecordRef .generation} (selectS : CollectionSelector) (policy : CollectionPolicy)
  (caller : String) (filters : Fvapi.Json.Value)

theorem from_entry_id_injective : Function.Injective fromEntryId := fun a b same => by
  have back := congrArg toEntryId same
  simpa only [entryIdSpecRoundTrip] using back

/-- Reviewed known members are production-known. -/
theorem known_members (s : Fvapi.Store.State) {members : List EntryId}
    (known : KnownMembers (toState s) members) :
    Fvapi.Store.knownMembers s (members.map fromEntryId) = true := by
  obtain ⟨nodup, present⟩ := known
  simp only [Fvapi.Store.knownMembers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨nodup.map fromEntryId (fun _ _ different same => different
    (from_entry_id_injective same)), fun identity inside => ?_⟩
  obtain ⟨e, eIn, rfl⟩ := List.mem_map.mp inside
  obtain ⟨entry, found⟩ := present e eIn
  have mapped := entry_at_exact s (fromEntryId e)
  rw [entryIdSpecRoundTrip, found] at mapped
  cases nativeFound : Fvapi.Store.entryAt s (fromEntryId e) with
  | none => rw [nativeFound] at mapped; cases mapped
  | some _ => rfl

theorem known_logical {S : State} {e : EntryId} {entry : Entry} (found : entryAt S e = some entry) :
    LogicalRef.entry e ∈ logicalRefs S := by
  have entryIn := List.mem_of_find?_eq_some found
  have same : entry.identity = e := by simpa using List.find?_some found
  rw [← same]
  exact entry_logical entryIn

theorem read_catalog (rep : Representation hash limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) rootRef)
    (laws : policy.Laws) (bridge : FvapiSpec.Store.CollectionBridge selectS policy)
    (valid : (⟨.catalog, caller, filters⟩ : Query).Valid) :
    ∃ items, Fvapi.Store.readCollectionWithSelector root caller "catalog" filters
      (fromCollectionSelector selectS) (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState root.state) (toAddress root.data.address)
        (Convert.world root.data.world) ⟨.catalog, caller, filters⟩ items := by
  have stateValid := rep.2.1.1
  obtain ⟨members, holds, known, _⟩ := laws.2.1 (toState root.state) caller stateValid
  have selected := (bridge.2.1 (toState root.state) caller members stateValid).mp holds
  have guard : ¬ (¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
      ¬ Fvapi.Store.collectionFilterValid "catalog" filters = true ∨
      ¬ Fvapi.Store.JsonValid filters) := guard_pass valid
  have missing : Fvapi.Store.collectionMissingTarget root.state caller "catalog" filters =
      none := by simp [Fvapi.Store.collectionMissingTarget]
  have kind : Fvapi.Store.internalKind "catalog" = none := rfl
  have nativeMembers : (fromCollectionSelector selectS).catalog root.state caller =
      members.map fromEntryId := by
    simp only [fromCollectionSelector, selected]
  have knownNative := known_members root.state known
  obtain ⟨items, computed, related⟩ := snapshot_read rep
    ((members.map fromEntryId).map Fvapi.Store.LogicalRef.entry) (by
      intro logical member
      simp only [List.map_map, List.mem_map, Function.comp_def] at member
      obtain ⟨e, eIn, rfl⟩ := member
      obtain ⟨entry, found⟩ := known.2 e eIn
      simpa only [toLogicalRef, entryIdSpecRoundTrip] using known_logical found)
  refine ⟨items, ?_, valid, members, holds, known.1, known.2, ?_⟩
  · unfold Fvapi.Store.readCollectionWithSelector
    simp only [guard, ↓reduceIte, missing, kind, bind_pure, nativeMembers, knownNative,
      not_true_eq_false]
    rw [mapM_map] at computed
    exact computed
  · have same : ((members.map fromEntryId).map Fvapi.Store.LogicalRef.entry).map toLogicalRef =
        members.map LogicalRef.entry := by
      simp [Function.comp_def, toLogicalRef]
    rw [same] at related
    exact related

theorem entry_values (members : List EntryId) :
    (members.map fromEntryId).map Fvapi.Store.entryValue = members.map entryValue := by
  induction members with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, ih]
    rw [← FvapiProof.Store.Formats.entry_value_exact, entryIdSpecRoundTrip]

theorem read_matches (rep : Representation hash limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) rootRef)
    (laws : policy.Laws) (bridge : FvapiSpec.Store.CollectionBridge selectS policy)
    (collection : Collection) (named : collection = .otherMatches ∨ collection = .keyMatches)
    (valid : (⟨collection, caller, filters⟩ : Query).Valid)
    (missingNone : missingTarget (toState root.state) ⟨collection, caller, filters⟩ = none) :
    ∃ items, Fvapi.Store.readCollectionWithSelector root caller (fromCollection collection).name
      filters (fromCollectionSelector selectS) (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState root.state) (toAddress root.data.address)
        (Convert.world root.data.world) ⟨collection, caller, filters⟩ items := by
  have stateValid := rep.2.1.1
  have guard := guard_pass valid
  have missing : Fvapi.Store.collectionMissingTarget root.state caller
      (fromCollection collection).name filters = none := by
    have mapped := missing_exact root.state ⟨collection, caller, filters⟩ valid
    rw [missingNone] at mapped
    exact Option.map_eq_none_iff.mp mapped
  rcases named with rfl | rfl
  · obtain ⟨members, holds, known, _⟩ := laws.2.2.1 (toState root.state) caller
      (keysFromValue (field filters "keys")) (entryFromValue (field filters "hit")) stateValid
    have selected := (bridge.2.2.1 _ _ _ _ members stateValid).mp holds
    have kind : Fvapi.Store.internalKind "other_matches" = none := rfl
    have nativeMembers : (fromCollectionSelector selectS).otherMatches root.state caller
        ⟨(Fvapi.Store.member (Fvapi.Store.field filters "keys") "spec_id").bind
          Fvapi.Json.Value.asStr?, (Fvapi.Store.member (Fvapi.Store.field filters "keys")
            "artifact_sha256").bind Fvapi.Json.Value.asStr?,
          (Fvapi.Store.member (Fvapi.Store.field filters "keys") "statement_digest").bind
            Fvapi.Json.Value.asStr?⟩ (Fvapi.Store.entryId (Fvapi.Store.field filters "hit")) =
        members.map fromEntryId := by
      show (selectS.otherMatches (toState root.state) caller (keysFromValue (field filters "keys"))
        (entryFromValue (field filters "hit"))).map fromEntryId = _
      rw [← selected]
    have knownNative := known_members root.state known
    refine ⟨members.map entryValue, ?_, valid, members, ?_, known.1, known.2, rfl⟩
    · have guard' : ¬ (¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
          ¬ Fvapi.Store.collectionFilterValid "other_matches" filters = true ∨
          ¬ Fvapi.Store.JsonValid filters) := guard
      have missing' : Fvapi.Store.collectionMissingTarget root.state caller "other_matches"
          filters = none := missing
      unfold Fvapi.Store.readCollectionWithSelector
      simp only [fromCollection, Fvapi.Store.Collection.name, guard', ↓reduceIte, missing', kind,
        nativeMembers, knownNative, not_true_eq_false, entry_values]
      rfl
    · simpa only [↓reduceIte] using holds
  · obtain ⟨members, holds, known, _⟩ := laws.2.2.2 (toState root.state) caller
      (keysFromValue (field filters "keys")) (textAt filters "key_name") stateValid
    have selected := (bridge.2.2.2 _ _ _ _ members stateValid).mp holds
    have kind : Fvapi.Store.internalKind "key_matches" = none := rfl
    have nativeMembers : (fromCollectionSelector selectS).keyMatches root.state caller
        ⟨(Fvapi.Store.member (Fvapi.Store.field filters "keys") "spec_id").bind
          Fvapi.Json.Value.asStr?, (Fvapi.Store.member (Fvapi.Store.field filters "keys")
            "artifact_sha256").bind Fvapi.Json.Value.asStr?,
          (Fvapi.Store.member (Fvapi.Store.field filters "keys") "statement_digest").bind
            Fvapi.Json.Value.asStr?⟩ (Fvapi.Store.textAt filters "key_name") =
        members.map fromEntryId := by
      show (selectS.keyMatches (toState root.state) caller (keysFromValue (field filters "keys"))
        (textAt filters "key_name")).map fromEntryId = _
      rw [← selected]
    have knownNative := known_members root.state known
    refine ⟨members.map entryValue, ?_, valid, members, ?_, known.1, known.2, rfl⟩
    · have guard' : ¬ (¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
          ¬ Fvapi.Store.collectionFilterValid "key_matches" filters = true ∨
          ¬ Fvapi.Store.JsonValid filters) := guard
      have missing' : Fvapi.Store.collectionMissingTarget root.state caller "key_matches"
          filters = none := missing
      have notOther : ¬ ("key_matches" = "other_matches") := by decide
      unfold Fvapi.Store.readCollectionWithSelector
      simp only [fromCollection, Fvapi.Store.Collection.name, guard', ↓reduceIte, missing', kind,
        notOther, nativeMembers, knownNative, not_true_eq_false, entry_values]
      rfl
    · have different : ¬ (Collection.keyMatches = Collection.otherMatches) := by decide
      simpa only [different, ↓reduceIte] using holds

theorem selected_rows_exact (s : Fvapi.Store.State) (caller : String)
    (filters : Fvapi.Json.Value) :
    (Fvapi.Store.selectedRows s caller filters).map toRow =
      (currentRows (toState s)).filter fun row => decide (row.caller = caller ∧
        ∀ wanted ∈ member filters "state", wanted = .str (rowStateName row.state)) := by
  unfold Fvapi.Store.selectedRows
  rw [← FvapiProof.Store.Model.currentRowsExact, List.filter_map]
  congr 1
  congr 1
  funext row
  by_cases same : row.caller = caller <;>
    simp [toRow, FvapiProof.Store.Snapshot.optionalEqualExact, same,
      FvapiProof.Store.Formats.row_state_name_exact]

theorem read_rows (rep : Representation hash limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) rootRef)
    (laws : policy.Laws) (bridge : FvapiSpec.Store.CollectionBridge selectS policy)
    (valid : (⟨.rows, caller, filters⟩ : Query).Valid) :
    ∃ items, Fvapi.Store.readCollectionWithSelector root caller "rows" filters
      (fromCollectionSelector selectS) (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState root.state) (toAddress root.data.address)
        (Convert.world root.data.world) ⟨.rows, caller, filters⟩ items := by
  have stateValid := rep.2.1.1
  have filterShape : Denotes (purposeFilterSchema .rows) filters := valid.2.1
  obtain ⟨rows, holds, nodup, members, _⟩ := laws.1 (toState root.state) caller filters
    stateValid filterShape
  have selected := (bridge.1 _ _ _ rows stateValid filterShape).mp holds
  have nativeRows : (fromCollectionSelector selectS).rows root.state caller filters =
      rows.map fromRow := by
    simp only [fromCollectionSelector, selected]
  have expectedMap := selected_rows_exact root.state caller filters
  have memberIff : ∀ row, row ∈ Fvapi.Store.selectedRows root.state caller filters ↔
      row ∈ rows.map fromRow := by
    intro row
    constructor
    · intro inside
      have mapped := List.mem_map_of_mem (f := toRow) inside
      rw [expectedMap, List.mem_filter, decide_eq_true_eq] at mapped
      have rowIn := (members (toRow row)).mpr ⟨mapped.1, mapped.2.1, mapped.2.2⟩
      exact List.mem_map.mpr ⟨toRow row, rowIn, rowRoundTrip row⟩
    · intro inside
      obtain ⟨r, rIn, rfl⟩ := List.mem_map.mp inside
      obtain ⟨current, callerAt, stateAt⟩ := (members r).mp rIn
      have mapped : r ∈ (Fvapi.Store.selectedRows root.state caller filters).map toRow := by
        rw [expectedMap, List.mem_filter, decide_eq_true_eq]
        exact ⟨current, callerAt, stateAt⟩
      obtain ⟨row, rowIn, rfl⟩ := List.mem_map.mp mapped
      simpa only [rowRoundTrip] using rowIn
  have rowInjective : Function.Injective fromRow := fun a b same => by
    simpa only [rowSpecRoundTrip] using congrArg toRow same
  have guardRows : ¬ (¬ (rows.map fromRow).Nodup ∨
      ¬ ((rows.map fromRow).all fun row =>
        decide (row ∈ Fvapi.Store.selectedRows root.state caller filters)) = true ∨
      ¬ ((Fvapi.Store.selectedRows root.state caller filters).all fun row =>
        decide (row ∈ rows.map fromRow)) = true) := by
    rintro (bad | bad | bad)
    · exact bad (nodup.map fromRow (fun _ _ different same => different (rowInjective same)))
    · exact bad (List.all_eq_true.mpr fun row inside => decide_eq_true ((memberIff row).mpr inside))
    · exact bad (List.all_eq_true.mpr fun row inside => decide_eq_true ((memberIff row).mp inside))
  have guard : ¬ (¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
      ¬ Fvapi.Store.collectionFilterValid "rows" filters = true ∨
      ¬ Fvapi.Store.JsonValid filters) := guard_pass valid
  have missing : Fvapi.Store.collectionMissingTarget root.state caller "rows" filters =
      none := by simp [Fvapi.Store.collectionMissingTarget]
  have kind : Fvapi.Store.internalKind "rows" = none := rfl
  obtain ⟨items, computed, related⟩ := snapshot_read rep
    ((rows.map fromRow).map fun row => .row row.caller row.id row.revision) (by
      intro logical member
      simp only [List.map_map, List.mem_map, Function.comp_def] at member
      obtain ⟨r, rIn, rfl⟩ := member
      have current := ((members r).mp rIn).1
      have revisionIn := (List.mem_filter.mp current).1
      simpa [toLogicalRef, fromRow] using row_logical revisionIn)
  refine ⟨items, ?_, valid, rows, holds, nodup, members, ?_⟩
  · unfold Fvapi.Store.readCollectionWithSelector
    simp only [guard, ↓reduceIte, missing, kind, bind_pure, nativeRows, guardRows]
    rw [mapM_map] at computed
    exact computed
  · have same : ((rows.map fromRow).map fun row =>
        Fvapi.Store.LogicalRef.row row.caller row.id row.revision).map toLogicalRef =
        rows.map fun row => .row row.caller row.id row.revision := by
      simp [Function.comp_def, toLogicalRef, fromRow]
    rw [same] at related
    exact related

end Members

section Index

variable {hash : Hash} {limits : Limits} {root : Fvapi.Store.SealedRoot}
  {rootRef : RecordRef .generation}

/-- A string-scalar filter field is absent or a string. -/
theorem string_member {fields : List Field} {v : Fvapi.Json.Value} {name : String}
    {needed : Bool} {scalar : Scalar} (shape : Denotes (.record fields) v)
    (included : (name, needed, atom scalar) ∈ fields)
    (stringy : ∀ c : Fvapi.Json.Value, ScalarDenotes scalar c → ∃ text, c = .str text) :
    member v name = none ∨ ∃ text, member v name = some (.str text) := by
  cases found : member v name with
  | none => exact .inl rfl
  | some c =>
    obtain ⟨text, rfl⟩ := stringy c (FvapiProof.Store.SnapshotLocal.field_denotes shape included
      found)
    exact .inr ⟨text, rfl⟩

section KeysEval

attribute [local simp] Fvapi.Store.keysValue Fvapi.Store.optionalValue Fvapi.Store.jsonObject
  Fvapi.Json.Value.object Fvapi.Json.Value.sortMembers List.mergeSort
  List.MergeSort.Internal.splitInTwo List.splitAt List.splitAt.go

theorem keys_value_ascend (k : Fvapi.Store.Keys) :
    FvapiSpec.Json.keysAscend (Fvapi.Store.keysValue k) = true := by
  rcases k with ⟨spec, artifact, digest⟩
  cases spec <;> cases artifact <;> cases digest <;>
    simp [FvapiSpec.Json.keysAscend, FvapiSpec.Json.keysAscendMembers] <;> decide

theorem keys_value_member (k : Fvapi.Store.Keys) (name : String) :
    member (Fvapi.Store.keysValue k) name =
      if name = "spec_id" then k.spec.map .str
      else if name = "artifact_sha256" then k.artifact.map .str
      else if name = "statement_digest" then k.statement.map .str else none := by
  rcases k with ⟨spec, artifact, digest⟩
  by_cases n1 : name = "spec_id"
  · subst n1
    cases spec <;> cases artifact <;> cases digest <;> simp [member]
  by_cases n2 : name = "artifact_sha256"
  · subst n2
    cases spec <;> cases artifact <;> cases digest <;> simp [member]
  by_cases n3 : name = "statement_digest"
  · subst n3
    cases spec <;> cases artifact <;> cases digest <;> simp [member]
  · simp only [n1, n2, n3, ↓reduceIte]
    cases spec <;> cases artifact <;> cases digest <;>
      simp [member, Ne.symm n1, Ne.symm n2, Ne.symm n3]

end KeysEval

theorem keys_value_iff (k : Fvapi.Store.Keys) (v : Fvapi.Json.Value) (shape : Denotes keysSchema v)
    (ordered : FvapiSpec.Json.keysAscend v = true) :
    Fvapi.Store.keysValue k = v ↔ toKeys k = keysFromValue v := by
  constructor
  · rintro rfl
    exact (congrArg toKeys (FvapiProof.Store.StartupProject.keys_roundtrip k)).symm
  · intro same
    have stringy : ∀ c : Fvapi.Json.Value, ∀ scalar ∈ [Scalar.ident, .sha256, .digest],
        ScalarDenotes scalar c → ∃ text, c = .str text := by
      intro c scalar named denotes
      simp only [List.mem_cons, List.not_mem_nil, or_false] at named
      rcases named with rfl | rfl | rfl <;> cases c <;> simp_all [ScalarDenotes]
    have fieldAt : ∀ (name : String) (scalar : Scalar) (projection : FvapiSpec.Store.Keys →
        Option String), (name, false, atom scalar) ∈
          (match keysSchema with | .record fields => fields | _ => []) →
        scalar ∈ [Scalar.ident, .sha256, .digest] →
        projection (keysFromValue v) = (member v name).bind Fvapi.Json.Value.asStr? →
        projection (toKeys k) = projection (keysFromValue v) →
        member v name = (projection (toKeys k)).map .str := by
      intro name scalar projection included scalarIn projected agrees
      rw [agrees, projected]
      rcases string_member (scalar := scalar) shape included
        (fun c denotes => stringy c scalar scalarIn denotes) with absent | ⟨text, present⟩
      · rw [absent]
        rfl
      · rw [present]
        rfl
    have specAt := fieldAt "spec_id" .ident FvapiSpec.Store.Keys.spec (List.mem_cons_self ..)
      (by simp) rfl (congrArg FvapiSpec.Store.Keys.spec same)
    have artifactAt := fieldAt "artifact_sha256" .sha256 FvapiSpec.Store.Keys.artifact
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp) rfl
      (congrArg FvapiSpec.Store.Keys.artifact same)
    have digestAt := fieldAt "statement_digest" .digest FvapiSpec.Store.Keys.statement
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by simp) rfl
      (congrArg FvapiSpec.Store.Keys.statement same)
    cases v with
    | null | bool _ | int _ | str _ | arr _ => cases shape
    | obj ms =>
      have keysIn := shape.2.1
      obtain ⟨left, leftAt⟩ : ∃ left, Fvapi.Store.keysValue k = .obj left := ⟨_, rfl⟩
      rw [leftAt]
      apply FvapiProof.Store.Startup.sorted_object_ext left ms
        (by rw [← leftAt]; exact keys_value_ascend k) ordered
      intro name
      rw [← leftAt, keys_value_member]
      by_cases n1 : name = "spec_id"
      · subst n1
        simp only [↓reduceIte]
        rw [specAt]
        rfl
      by_cases n2 : name = "artifact_sha256"
      · subst n2
        simp only [↓reduceIte, n1]
        rw [artifactAt]
        rfl
      by_cases n3 : name = "statement_digest"
      · subst n3
        simp only [↓reduceIte, n1, n2]
        rw [digestAt]
        rfl
      · simp only [n1, n2, n3, ↓reduceIte]
        symm
        simp only [member, Option.map_eq_none_iff, List.find?_eq_none]
        intro kv inside sameName
        have named : kv.1 = name := by simpa using sameName
        have listed : kv.1 ∈ ["spec_id", "artifact_sha256", "statement_digest"] := keysIn kv inside
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with h | h | h
        · exact n1 (named.symm.trans h)
        · exact n2 (named.symm.trans h)
        · exact n3 (named.symm.trans h)

theorem selection_exact (s : Fvapi.Store.State) (stateValid : (toState s).Valid)
    (collection : Collection) (kindN : Fvapi.Store.IndexKind)
    (specKind : collectionIndex collection = some (toIndexKind kindN))
    (caller : String) (filters : Fvapi.Json.Value)
    (valid : (⟨collection, caller, filters⟩ : Query).Valid)
    (item : Fvapi.Store.IndexItem) (inside : item ∈ Fvapi.Store.index s kindN) :
    Fvapi.Store.matchesIndex caller filters item = true ↔
      indexSelected ⟨collection, caller, filters⟩ (toIndexItem item) := by
  have denotes : IndexDenotes (toState s) (toIndexKind kindN) (toIndexItem item) :=
    ((FvapiProof.Store.Model.indexExact s kindN stateValid).2.2 _).mp
      (List.mem_map_of_mem inside)
  cases collection
  case openMiss =>
    obtain ⟨keysValue, keysAt, keysShape⟩ :=
      FvapiProof.Store.SnapshotLocal.required_present (name := "keys") valid.2.1
      (List.mem_cons_self ..)
    have ordered := FvapiProof.Store.Startup.member_keys_ascend filters keysValue "keys"
      valid.2.2.1.2.2.2 keysAt
    have fieldAt : field filters "keys" = keysValue := by
      unfold field
      rw [keysAt]
      rfl
    cases kindN <;> simp only [collectionIndex, toIndexKind, Option.some.injEq,
      reduceCtorEq] at specKind
    cases item <;> simp only [IndexDenotes, toIndexItem, toIndexKind] at denotes
    rename_i owner keys id revision
    have keysIff := keys_value_iff keys keysValue keysShape ordered
    simp only [Fvapi.Store.matchesIndex, indexSelected, toIndexItem, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]
    rw [← FvapiProof.Store.Formats.field_equal, fieldAt, keysIff]
  all_goals
    cases kindN <;> simp only [collectionIndex, toIndexKind, Option.some.injEq,
      reduceCtorEq] at specKind
  all_goals
    cases item <;> simp only [IndexDenotes, toIndexItem, toIndexKind] at denotes
  all_goals
    simp [Fvapi.Store.matchesIndex, indexSelected, toIndexItem,
      FvapiProof.Store.Snapshot.optionalEqualExact, toEntryId]

theorem read_index (rep : Representation hash limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) rootRef)
    (select : Fvapi.Store.CollectionSelector) (policy : CollectionPolicy)
    (collection : Collection) (kindN : Fvapi.Store.IndexKind)
    (kindAt : Fvapi.Store.internalKind (fromCollection collection).name = some kindN)
    (specKind : collectionIndex collection = some (toIndexKind kindN))
    (caller : String) (filters : Fvapi.Json.Value)
    (valid : (⟨collection, caller, filters⟩ : Query).Valid)
    (missingNone : missingTarget (toState root.state) ⟨collection, caller, filters⟩ = none) :
    ∃ items, Fvapi.Store.readCollectionWithSelector root caller (fromCollection collection).name
      filters select (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState root.state) (toAddress root.data.address)
        (Convert.world root.data.world) ⟨collection, caller, filters⟩ items := by
  have stateValid := rep.2.1.1
  have guard := guard_pass valid
  have missing : Fvapi.Store.collectionMissingTarget root.state caller
      (fromCollection collection).name filters = none := by
    have mapped := missing_exact root.state ⟨collection, caller, filters⟩ valid
    rw [missingNone] at mapped
    exact Option.map_eq_none_iff.mp mapped
  have exact := FvapiProof.Store.Model.indexExact root.state kindN stateValid
  have filterAt : ((Fvapi.Store.index root.state kindN).map toIndexItem).filter
      (fun item => @decide (indexSelected ⟨collection, caller, filters⟩ item)
        (Classical.propDecidable _)) =
      ((Fvapi.Store.index root.state kindN).filter
        (Fvapi.Store.matchesIndex caller filters)).map toIndexItem := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro item inside
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_iff]
    exact (selection_exact root.state stateValid collection kindN specKind caller filters valid
      item inside).symm
  have valuesAt : (((Fvapi.Store.index root.state kindN).filter
      (Fvapi.Store.matchesIndex caller filters)).map toIndexItem).map
        (indexItemValue (toAddress root.data.address)) =
      ((Fvapi.Store.index root.state kindN).filter
        (Fvapi.Store.matchesIndex caller filters)).map
          (Fvapi.Store.indexItemValue root.data.address) := by
    rw [List.map_map, to_address_model]
    congr 1
    funext item
    exact FvapiProof.Store.StartupViews.index_item_value_exact root.data.address item
  refine ⟨((Fvapi.Store.index root.state kindN).filter
      (Fvapi.Store.matchesIndex caller filters)).map
        (Fvapi.Store.indexItemValue root.data.address), ?_, valid, ?_⟩
  · unfold Fvapi.Store.readCollectionWithSelector
    simp only [guard, ↓reduceIte, missing, kindAt]
    rfl
  · cases collection <;> simp only [collectionIndex, reduceCtorEq] at specKind
    all_goals
      refine ⟨toIndexKind kindN, _, _, specKind, exact, rfl, ?_⟩
      unfold selectedIndexItems
      rw [filterAt, valuesAt]

end Index

section Attempts

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α} {a b : α}, (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, inside, _, _ => by cases inside
  | head :: rest, a, b, unique, aIn, bIn, same => by
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp aIn with rfl | aRest <;> rcases List.mem_cons.mp bIn with rfl | bRest
    · rfl
    · exact absurd (same ▸ List.mem_map_of_mem (f := f) bRest) unique.1
    · exact absurd (same.symm ▸ List.mem_map_of_mem (f := f) aRest) unique.1
    · exact nodup_map_inj unique.2 aRest bRest same

/-- A valid state's revisions are keyed by caller, id + revision. -/
theorem row_key_unique {S : State} (valid : S.Valid) {first second : Row}
    (firstIn : first ∈ S.revisions) (secondIn : second ∈ S.revisions)
    (caller : first.caller = second.caller) (id : first.id = second.id)
    (revision : first.revision = second.revision) : first = second := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, origins, rows, _⟩ := valid
  obtain ⟨firstValid, originIn, _⟩ := rows first firstIn
  obtain ⟨_, _, _, numbered⟩ := origins first.origin originIn
  have shape := firstValid.1
  have secondShape := (rows second secondIn).1.1
  let group := S.revisions.filter fun r => r.caller == first.origin.caller &&
    r.id == first.origin.id
  have unique : (group.map Row.revision).Nodup := by
    rw [numbered]
    exact List.nodup_range'
  have firstGroup : first ∈ group := List.mem_filter.mpr ⟨firstIn, by simp [shape.1, shape.2.1]⟩
  have secondGroup : second ∈ group := List.mem_filter.mpr ⟨secondIn, by
    simp [← caller, ← id, shape.1, shape.2.1]⟩
  exact nodup_map_inj unique firstGroup secondGroup revision

theorem attempt_events : ∀ {past : List Attempt} {xs : List Attempt},
    AttemptHistoryFrom past xs → ∀ (i : Nat) (h : i < xs.length),
      xs[i].event = past.length + i + 1
  | _, [], _, i, h => absurd h (Nat.not_lt_zero _)
  | past, next :: rest, ⟨_, evolution, later⟩, i, h => by
    cases i with
    | zero => simpa using evolution.2.1
    | succ i =>
      have step := attempt_events later i (by simpa using h)
      simp only [List.length_append, List.length_cons, List.length_nil] at step
      simp only [List.getElem_cons_succ]
      omega

theorem attempts_nodup {row : Row} (history : AttemptHistoryFrom [] row.attempts) :
    row.attempts.Nodup := by
  have events : row.attempts.map Attempt.event = List.range' 1 row.attempts.length := by
    apply List.ext_getElem (by simp)
    intro i first second
    simp only [List.getElem_map, List.getElem_range']
    have event := attempt_events history i (by simpa using first)
    simp only [List.length_nil] at event
    omega
  have unique : (row.attempts.map Attempt.event).Nodup := by
    rw [events]
    exact List.nodup_range'
  exact List.Pairwise.of_map Attempt.event
    (fun _ _ different same => different (congrArg Attempt.event same)) unique

/-- Production's latest-attempt list is the reviewed projection. -/
theorem projection_exact (row : Row) (history : AttemptHistoryFrom [] row.attempts) :
    AttemptProjection row ((((Fvapi.Store.Hist.ofList (row.attempts.map fromAttempt)).filter
      fun attempt => Fvapi.Store.latestAttempt
        (Fvapi.Store.Hist.ofList (row.attempts.map fromAttempt)) attempt.number == some attempt
        ).mergeSort fun a b => decide (b.number ≤ a.number)).map toAttempt) := by
  have latestAt : ∀ a : Fvapi.Store.Attempt,
      Fvapi.Store.latestAttempt (Fvapi.Store.Hist.ofList (row.attempts.map fromAttempt)) a.number =
          some a ↔
        latestAttempt row.attempts a.number = some (toAttempt a) := by
    intro a
    rw [FvapiProof.Store.Model.latestAttemptFrom]
    constructor
    · intro found
      obtain ⟨x, located, same⟩ := Option.map_eq_some_iff.mp found
      subst same
      simpa only [attemptSpecRoundTrip] using located
    · intro found
      have number : (toAttempt a).number = a.number := rfl
      rw [found]
      simp only [Option.map_some, attemptRoundTrip]
  let picked := (Fvapi.Store.Hist.ofList (row.attempts.map fromAttempt)).filter
    fun attempt =>
    Fvapi.Store.latestAttempt (Fvapi.Store.Hist.ofList (row.attempts.map fromAttempt))
      attempt.number == some attempt
  have pickedAt : ∀ a, a ∈ picked ↔ a ∈ row.attempts.map fromAttempt ∧
      Fvapi.Store.latestAttempt (Fvapi.Store.Hist.ofList (row.attempts.map fromAttempt)) a.number =
        some a := by
    intro a
    simp only [picked, FvapiProof.Store.Hist.filter_eq, FvapiProof.Store.Hist.toList_ofList,
      List.mem_filter, beq_iff_eq]
  have attemptInjective : Function.Injective fromAttempt := fun a b same => by
    simpa only [attemptSpecRoundTrip] using congrArg toAttempt same
  have nodup : picked.Nodup := by
    simp only [picked, FvapiProof.Store.Hist.filter_eq, FvapiProof.Store.Hist.toList_ofList]
    exact ((attempts_nodup history).map fromAttempt
      (fun _ _ different same => different (attemptInjective same))).filter _
  let sorted := picked.mergeSort fun a b => decide (b.number ≤ a.number)
  have sortedNodup : sorted.Nodup := (List.mergeSort_perm picked _).symm.nodup_iff.mp nodup
  have ordered : sorted.Pairwise fun a b => decide (b.number ≤ a.number) = true :=
    List.pairwise_mergeSort (fun a b c first second => by simp at first second ⊢; omega)
      (fun a b => by simp; omega) picked
  have distinct : ∀ a ∈ sorted, ∀ b ∈ sorted, a.number = b.number → a = b := by
    intro a aIn b bIn same
    have aLatest := ((pickedAt a).mp (List.mem_mergeSort.mp aIn)).2
    have bLatest := ((pickedAt b).mp (List.mem_mergeSort.mp bIn)).2
    rw [same] at aLatest
    exact Option.some.inj (aLatest.symm.trans bLatest)
  refine ⟨?_, fun item => ?_⟩
  · rw [List.pairwise_map]
    have both := sortedNodup.and ordered
    refine both.imp_of_mem fun {a b} aIn bIn holds => ?_
    obtain ⟨different, le⟩ := holds
    simp only [decide_eq_true_eq] at le
    show b.number < a.number
    rcases Nat.lt_or_eq_of_le le with lt | same
    · exact lt
    · exact absurd (distinct a aIn b bIn same.symm) different
  · constructor
    · intro inside
      obtain ⟨a, aIn, rfl⟩ := List.mem_map.mp inside
      exact (latestAt a).mp ((pickedAt a).mp (List.mem_mergeSort.mp aIn)).2
    · intro found
      have back : Fvapi.Store.latestAttempt (Fvapi.Store.Hist.ofList (row.attempts.map fromAttempt))
          (fromAttempt item).number = some (fromAttempt item) :=
        (latestAt (fromAttempt item)).mpr (by
          have number : (fromAttempt item).number = item.number := rfl
          rw [number, attemptSpecRoundTrip]
          exact found)
      have member : fromAttempt item ∈ row.attempts.map fromAttempt := by
        have located := back
        unfold Fvapi.Store.latestAttempt Fvapi.Store.Hist.findNewest? Fvapi.Store.Hist.ofList
          at located
        exact List.mem_reverse.mp (List.mem_of_find?_eq_some located)
      have inSorted : fromAttempt item ∈ sorted :=
        List.mem_mergeSort.mpr ((pickedAt _).mpr ⟨member, back⟩)
      exact List.mem_map.mpr ⟨_, inSorted, attemptSpecRoundTrip item⟩

/-- Cache-world payloads were decoded from canonical JSON: their keys ascend. -/
theorem cache_world_ascend (cache : Fvapi.Store.ReadCache) (ref : Fvapi.Store.AnyRecordRef)
    (payload : Fvapi.Json.Value)
    (found : (Fvapi.Store.cacheWorld cache).records ref = some payload) :
    FvapiSpec.Json.keysAscend payload = true := by
  simp only [Fvapi.Store.cacheWorld] at found
  cases selected : Fvapi.Store.cached cache (Fvapi.Store.objectKey (.record ref)) with
  | none => simp [selected] at found
  | some entry =>
    cases decoded : Fvapi.Store.decodeRecord ref.kind entry.bytes with
    | error error => simp [selected, decoded] at found
    | ok actual =>
      simp [selected, decoded] at found
      cases found
      have outcome : EnvelopeOutcome (Convert.kind ref.kind)
          (FvapiSpec.StoreModel.toBytes entry.bytes) (.ok payload) :=
        (FvapiProof.Store.Formats.decode_record_exact ref.kind
          (FvapiSpec.StoreModel.toBytes entry.bytes) (.ok payload)).mp
          (by rw [FvapiSpec.StoreModel.bytesRoundTrip, decoded]; rfl)
      cases outcome with
      | @ok v generic _ _ =>
        have ordered := generic.2.1.2.2.2
        unfold field
        cases located : member v "payload" with
        | none => rfl
        | some c =>
          exact FvapiProof.Store.Startup.member_keys_ascend v c "payload" ordered located

def plainBranch : Schema → Bool
  | .record fields => !(fields.map Prod.fst).contains "sha256"
  | _ => false

theorem branch_plain : ∀ {bs : List Schema} {v : Fvapi.Json.Value}, BranchDenotes bs v →
    bs.all plainBranch = true → objectRefOf v = none
  | [], _, absent, _ => absent.elim
  | b :: rest, v, denotes, plain => by
    simp only [List.all_cons, Bool.and_eq_true] at plain
    simp only [BranchDenotes] at denotes
    rcases denotes with here | later
    · cases b with
      | record fields =>
        exact FvapiProof.Store.SnapshotLocal.record_plain here
          (by simpa [plainBranch] using plain.1)
      | _ => simp [plainBranch] at plain
    · exact branch_plain later plain.2

theorem refs_branch : ∀ {ks : List Kind} {v : Fvapi.Json.Value},
    BranchDenotes (ks.map refSchema) v → ∃ k ∈ ks, Denotes (refSchema k) v
  | [], _, absent => absent.elim
  | k :: rest, v, denotes => by
    simp only [List.map_cons, BranchDenotes] at denotes
    rcases denotes with here | later
    · exact ⟨k, List.mem_cons_self .., here⟩
    · obtain ⟨k', inside, shape⟩ := refs_branch later
      exact ⟨k', List.mem_cons_of_mem _ inside, shape⟩

theorem ascend_elem : ∀ {xs : List Fvapi.Json.Value} {x : Fvapi.Json.Value},
    FvapiSpec.Json.keysAscendList xs = true → x ∈ xs → FvapiSpec.Json.keysAscend x = true
  | [], _, _, inside => by cases inside
  | head :: rest, x, ordered, inside => by
    simp only [FvapiSpec.Json.keysAscendList, Bool.and_eq_true] at ordered
    rcases List.mem_cons.mp inside with rfl | later
    · exact ordered.1
    · exact ascend_elem ordered.2 later

/-- A segment item naming a record is the canonical reference value of that record. -/
theorem segment_item_canonical {seg item : Fvapi.Json.Value} {r : AnyRecordRef}
    (admissible : PayloadAdmissible .segment seg)
    (ordered : FvapiSpec.Json.keysAscend seg = true) (inside : item ∈ arrayAt seg "items")
    (shape : objectRefOf item = some (.record r)) : item = refValue r := by
  unfold arrayAt at inside
  cases located : member seg "items" with
  | none =>
    have nativeLocated : Fvapi.Store.member seg "items" = none := located
    simp [nativeLocated] at inside
  | some c =>
    rw [located] at inside
    cases c with
    | arr xs =>
      have arrayShape := FvapiProof.Store.SnapshotLocal.field_denotes admissible.1
        (List.mem_of_getElem? (i := 6) rfl) located
      have itemShape := arrayShape.2.2 item inside
      have arrayOrdered := FvapiProof.Store.Startup.member_keys_ascend seg (.arr xs) "items"
        ordered located
      have itemOrdered : FvapiSpec.Json.keysAscend item = true :=
        ascend_elem (by simpa only [FvapiSpec.Json.keysAscend] using arrayOrdered) inside
      simp only [Denotes, BranchDenotes] at itemShape
      rcases itemShape with effect | refs | impossible
      · exfalso
        have plain : objectRefOf item = none := branch_plain (bs := match effectSchema with
          | .union bs => bs | _ => []) (by simpa only [effectSchema, Denotes] using effect)
          (by decide)
        rw [plain] at shape
        cases shape
      · obtain ⟨k, _, refShape⟩ := refs_branch (by simpa only [refsSchema, Denotes] using refs)
        obtain ⟨reference, same, _⟩ := FvapiProof.Store.Startup.reference_value k item refShape
          itemOrdered
        rw [same, FvapiProof.Store.SnapshotLocal.object_ref_value] at shape
        cases shape
        exact same
      · cases impossible
    | _ => cases inside

/-- Attempt-history items come from segment records' item arrays. -/
theorem history_segment_items {S : State} {W : World} {head : Fvapi.Json.Value}
    {caller id : String} {items : List Fvapi.Json.Value}
    (history : HistoryAt S W head (.attempts caller id) items) :
    ∀ item ∈ items, ∃ ref seg, W.records ref = some seg ∧ ref.kind = .segment ∧
      item ∈ arrayAt seg "items" := by
  rcases history with ⟨_, _, rfl⟩ | ⟨d, ⟨_, _, _, _, _, _, _, itemsAt⟩, ⟨_, generations⟩⟩
  · intro item inside
    cases inside
  · intro item inside
    rw [itemsAt] at inside
    simp only [List.mem_flatMap] at inside
    obtain ⟨block, blockIn, itemIn⟩ := inside
    have generation := generations block blockIn
    unfold BlockGeneration at generation
    unfold blockItems at itemIn
    cases found : W.records block.ref with
    | none => simp [found] at itemIn
    | some seg =>
      rw [found] at generation itemIn
      simp only [Option.map_some, Option.getD_some] at itemIn
      by_cases segment : block.ref.kind = .segment
      · exact ⟨block.ref, seg, found, segment, itemIn⟩
      · simp [segment] at generation

theorem find_index {α : Type} {p : α → Bool} : ∀ {l : List α} {j : Nat} (hj : j < l.length),
    (∀ (i : Nat) (h : i < l.length), p l[i] = decide (i = j)) → l.find? p = some l[j]
  | [], _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | head :: rest, j, hj, holds => by
    cases j with
    | zero =>
      have first := holds 0 (by simp)
      simp only [List.getElem_cons_zero, decide_true] at first
      simp [first]
    | succ j =>
      have first := holds 0 (by simp)
      simp only [List.getElem_cons_zero] at first
      have restHolds : ∀ (i : Nat) (h : i < rest.length), p rest[i] = decide (i = j) := by
        intro i h
        have shifted := holds (i + 1) (by simp; omega)
        simpa using shifted
      have tail := find_index (l := rest) (by simp at hj; omega) restHolds
      simp only [List.find?_cons, first, List.getElem_cons_succ]
      simpa using tail

theorem attempt_at_event {xs : List Attempt} (history : AttemptHistoryFrom [] xs) {a : Attempt}
    (inside : a ∈ xs) : ∃ h : a.event - 1 < xs.length, xs[a.event - 1] = a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inside
  have event := attempt_events history i hi
  simp only [List.length_nil] at event
  have index : xs[i].event - 1 = i := by omega
  exact ⟨by rw [index]; exact hi, by simp only [index]⟩

theorem attempt_value_event (caller row : String) (a : Attempt) :
    Fvapi.Store.numberAt (attemptValue caller row a) "event" = a.event := by
  rw [← FvapiProof.Store.Formats.number_equal]
  rcases a with ⟨number, version, event, state, claimed, expires, ended⟩
  unfold numberAt attemptValue
  cases ended with
  | none =>
    rw [FvapiProof.Store.SnapshotLocal.member_json (name := "event") (c := .int event)
      (by
        show (["caller_id", "row", "number", "version", "event", "state", "claimed_ms",
          "expires_ms"] : List String).Nodup
        decide) (by simp [optionalValue])]
    simp
  | some ended =>
    rw [FvapiProof.Store.SnapshotLocal.member_json (name := "event") (c := .int event)
      (by
        show (["caller_id", "row", "number", "version", "event", "state", "claimed_ms",
          "expires_ms", "ended_ms"] : List String).Nodup
        decide) (by simp [optionalValue])]
    simp

theorem related_index {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    RelatedLists R xs ys → xs.length = ys.length ∧
      ∀ (i : Nat) (h : i < xs.length) (h' : i < ys.length), R xs[i] ys[i]
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, y :: ys, ⟨first, rest⟩ => by
    obtain ⟨length, each⟩ := related_index rest
    refine ⟨by simp [length], fun i h h' => ?_⟩
    cases i with
    | zero => exact first
    | succ i => exact each i (by simpa using h) (by simpa using h')
  | [], _ :: _, related => related.elim
  | _ :: _, [], related => related.elim

theorem exists_mapM {α β ε : Type} {g : α → Except ε β} {R : α → β → Prop} {Q : List β → Prop}
    (l : List α) (each : ∀ a ∈ l, ∃ b, g a = .ok b ∧ R a b)
    (finish : ∀ bs, RelatedLists R l bs → Q bs) : ∃ bs, l.mapM g = .ok bs ∧ Q bs := by
  obtain ⟨bs, computed, related⟩ := FvapiProof.Store.Snapshot.mapMRelatedSound g R l each
  exact ⟨bs, computed, finish bs related⟩

theorem exists_mapM_bind {α β ε : Type} {g : α → Except ε β} {R : α → β → Prop}
    {Q : List β → Prop} (l : List α) (each : ∀ a ∈ l, ∃ b, g a = .ok b ∧ R a b)
    (finish : ∀ bs, RelatedLists R l bs → Q bs) :
    ∃ bs, Except.bind (l.mapM g) (fun v => pure v) = .ok bs ∧ Q bs := by
  obtain ⟨bs, computed, related⟩ := FvapiProof.Store.Snapshot.mapMRelatedSound g R l each
  exact ⟨bs, by rw [computed]; rfl, finish bs related⟩

theorem bind_ok_left {α β ε : Type} (x : α) (f : α → Except ε β) :
    Except.bind (Except.ok x) f = f x := rfl

/-- A value naming a record (reviewed parse) names it in production too. -/
theorem native_ref_of {v : Fvapi.Json.Value} {r : AnyRecordRef}
    (shape : objectRefOf v = some (.record r)) :
    Fvapi.Store.objectRefOf v = some (.record (Convert.recordBack r)) := by
  have bridged := FvapiProof.Store.Formats.object_ref_of v
  rw [shape] at bridged
  cases native : Fvapi.Store.objectRefOf v with
  | none => rw [native] at bridged; cases bridged
  | some o =>
    rw [native] at bridged
    have same := congrArg Convert.objectBack (Option.some.inj bridged)
    simp only [FvapiProof.Store.Formats.object_roundtrip_prod] at same
    rw [same]
    rfl

/-- What the root stores for the attempts of one of its row revisions: its record, and one record
per attempt event in their order. -/
structure AttemptFacts (hash : Hash) (root : Fvapi.Store.SealedRoot) (row : Fvapi.Store.Row)
    (payload : Fvapi.Json.Value) (items : List Fvapi.Json.Value) : Prop where
  present : (Convert.world root.data.world).records (toAddress root.data.address
    (.row (toRow row).caller (toRow row).id (toRow row).revision)) = some payload
  numbered : AttemptHistoryFrom [] (toRow row).attempts
  history : HistoryAt (toState root.state) (Convert.world root.data.world)
    (field payload "attempts") (.attempts (toRow row).caller (toRow row).id) items
  length : items.length = (toRow row).attempts.length
  reads : ∀ (i : Nat) (h : i < items.length), ∃ r stored attempt,
    (toRow row).attempts[i]? = some attempt ∧
    objectRefOf items[i] = some (.record r) ∧
    (Convert.world root.data.world).records r = some stored ∧
    stored = attemptValue (toRow row).caller (toRow row).id attempt ∧
    Fvapi.Store.recordSnapshot root.data (Convert.recordBack r) (Convert.hashBack hash) =
      .ok (jsonObject [("record", items[i]), ("payload", stored)])
  snapshot : ∃ value, Fvapi.Store.rowSnapshot root row (Convert.hashBack hash) = .ok value ∧
    Fvapi.Store.field (Fvapi.Store.field value "payload") "attempts" =
      Fvapi.Store.field payload "attempts"
  headLocal : Fvapi.Store.HeadLocal (Fvapi.Store.field payload "attempts")
  native : Fvapi.Store.historyItems? root.state root.data.world
    (Fvapi.Store.field payload "attempts") (.attempts row.caller row.id) = some items

theorem attempt_facts {hash : Hash} {limits : Limits} {root : Fvapi.Store.SealedRoot}
    {rootRef : RecordRef .generation}
    (rep : Representation hash limits (toState root.state) (toAddress root.data.address)
      (Convert.world root.data.world) rootRef)
    (locals : ∀ ref payload, root.data.world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (ascend : ∀ ref payload, root.data.world.records ref = some payload →
      FvapiSpec.Json.keysAscend payload = true)
    {rowN : Fvapi.Store.Row} (rowIn : rowN ∈ root.state.revisions.toList) :
    ∃ payload items, AttemptFacts hash root rowN payload items := by
  have stateValid := rep.2.1.1
  have rowSIn : toRow rowN ∈ (toState root.state).revisions := List.mem_map_of_mem rowIn
  have history0 : AttemptHistoryFrom [] (toRow rowN).attempts := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := stateValid
    exact (rows (toRow rowN) rowSIn).1.2.2.2.2
  have logicalIn := row_logical (S := toState root.state) rowSIn
  have rootIn := stateValid.2.2.1.2.2.1.subset logicalIn
  have reached := FvapiProof.Store.SnapshotLocal.roots_reachable rep _ rootIn
  obtain ⟨p, _, present, kindAt, r, rIn, rCaller, rId, rRev, _, attemptItems, history, related⟩ :=
    rep.2.2.2.2.2.1 _ rootIn
  have sameRow : r = toRow rowN := row_key_unique stateValid rIn rowSIn rCaller rId rRev
  subst sameRow
  have closure := rep.2.2.2.2.1
  have specAdmissible :=
    FvapiProof.Store.SnapshotLocal.admissible_of_reached closure reached present
  have plain := FvapiProof.Store.SnapshotLocal.payload_plain specAdmissible
  rw [kindAt] at specAdmissible
  have headWithin := FvapiProof.Store.SnapshotLocal.within_payload_field reached present plain
    (name := "attempts") (by decide)
  have headPlain : objectRefOf (field p "attempts") = none :=
    FvapiProof.Store.SnapshotLocal.field_plain specAdmissible.1 (List.mem_of_getElem? (i := 7) rfl)
      (by decide)
  have itemsWithin := FvapiProof.Store.SnapshotLocal.history_items_within closure headWithin
    headPlain history
  have itemsSegments := history_segment_items history
  have storedRow := logical_stored rep logicalIn
  have refNative : toAddress root.data.address
      (LogicalRef.row (toRow rowN).caller (toRow rowN).id (toRow rowN).revision) =
      Convert.record (root.data.address (.row rowN.caller rowN.id rowN.revision)) := by
    simp only [toAddress, toRow, fromLogicalRef, FvapiProof.Store.Formats.model_record]
  have presentSpec := present
  rw [refNative] at storedRow present kindAt
  obtain ⟨payload, payloadAt, snapshotAt⟩ := FvapiProof.Store.Snapshot.recordSnapshotStored hash
    root.data _ storedRow
  obtain rfl : payload = p := Option.some.inj (payloadAt.symm.trans present)
  have presentN : root.data.world.records (root.data.address (.row rowN.caller rowN.id
      rowN.revision)) = some payload := by
    simpa only [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using present
  have kindN :
      (root.data.address (.row rowN.caller rowN.id rowN.revision)).kind = .rowRevision := by
    have mapped := congrArg Convert.kindBack kindAt
    simp only [Convert.record, FvapiProof.Store.Formats.kind_roundtrip_prod] at mapped
    exact mapped
  have admissibleN := locals _ payload presentN
  rw [kindN] at admissibleN
  have headLocal : Fvapi.Store.HeadLocal (Fvapi.Store.field payload "attempts") := admissibleN.2.1
  have historyN : Fvapi.Store.historyItems? root.state root.data.world
      (Fvapi.Store.field payload "attempts") (.attempts rowN.caller rowN.id) = some attemptItems :=
    (FvapiProof.Store.Formats.history_items_exact root.state root.data.world locals _ headLocal
      (.attempts rowN.caller rowN.id) attemptItems).mpr (by
        simpa [toStream, toRow] using history)
  have attemptsField : Fvapi.Store.field (Fvapi.Store.field (jsonObject [("record", refValue
      (Convert.record (root.data.address (.row rowN.caller rowN.id rowN.revision)))),
        ("payload", payload)]) "payload") "attempts" = Fvapi.Store.field payload "attempts" := by
    have inner : Fvapi.Store.field (jsonObject [("record", refValue (Convert.record
        (root.data.address (.row rowN.caller rowN.id rowN.revision)))), ("payload", payload)])
          "payload" = payload := by
      rw [← FvapiProof.Store.Formats.field_equal]
      unfold field
      rw [FvapiProof.Store.SnapshotLocal.member_json (name := "payload") (c := payload)
        (by show (["record", "payload"] : List String).Nodup; decide) (by simp)]
      rfl
    rw [inner]
  have related' := related_index related
  have recordAtItem : ∀ (i : Nat) (h : i < attemptItems.length),
      ∃ r stored, objectRefOf attemptItems[i] = some (.record r) ∧
        (Convert.world root.data.world).records r = some stored ∧
        stored = attemptValue (toRow rowN).caller (toRow rowN).id (toRow rowN).attempts[i] := by
    intro i h
    obtain ⟨stored, storedAt, storedEq⟩ := related'.2 i h (by rw [← related'.1]; exact h)
    unfold World.recordAt at storedAt
    cases shape : objectRefOf attemptItems[i] with
    | none => simp [shape] at storedAt
    | some ref =>
      cases ref with
      | blob _ => simp [shape] at storedAt
      | record r =>
        simp only [shape] at storedAt
        exact ⟨r, stored, rfl, storedAt, storedEq⟩
  refine ⟨payload, attemptItems, presentSpec, history0, history, related'.1, fun i h => ?_,
    ⟨_, snapshotAt, attemptsField⟩, headLocal, historyN⟩
  obtain ⟨r, stored, shape, storedAt, storedEq⟩ := recordAtItem i h
  have reachedJ := FvapiProof.Store.SnapshotLocal.within_ref
    (itemsWithin _ (List.getElem_mem h)) shape
  have storedRef : Stored hash (Convert.world root.data.world)
      (.record (Convert.record (Convert.recordBack r))) := by
    rw [FvapiProof.Store.Formats.record_roundtrip_spec]
    obtain ⟨_, _, members, stored, _⟩ := closure
    exact stored _ ((members _).mpr reachedJ)
  obtain ⟨payloadJ, payloadJAt, snapJ⟩ := FvapiProof.Store.Snapshot.recordSnapshotStored hash
    root.data _ storedRef
  rw [FvapiProof.Store.Formats.record_roundtrip_spec] at payloadJAt snapJ
  obtain rfl : payloadJ = stored := Option.some.inj (payloadJAt.symm.trans storedAt)
  obtain ⟨segRef, seg, segAt, segKind, itemIn⟩ := itemsSegments _ (List.getElem_mem h)
  have segNative : root.data.world.records (Convert.recordBack segRef) = some seg := segAt
  have segAdmissible : PayloadAdmissible .segment seg := by
    have native := (FvapiProof.Store.Formats.payload_admissible _ seg).mp
      (locals _ seg segNative)
    simpa only [Convert.recordBack, FvapiProof.Store.Formats.kind_roundtrip_spec, segKind]
      using native
  have canonical := segment_item_canonical segAdmissible (ascend _ seg segNative) itemIn shape
  refine ⟨r, payloadJ, _, List.getElem?_eq_getElem (by rw [← related'.1]; exact h), shape, storedAt,
    storedEq, ?_⟩
  rw [canonical]
  exact snapJ

theorem read_attempts {hash : Hash} {limits : Limits} {root : Fvapi.Store.SealedRoot}
    {rootRef : RecordRef .generation}
    (rep : Representation hash limits (toState root.state) (toAddress root.data.address)
      (Convert.world root.data.world) rootRef)
    (locals : ∀ ref payload, root.data.world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (ascend : ∀ ref payload, root.data.world.records ref = some payload →
      FvapiSpec.Json.keysAscend payload = true)
    (select : Fvapi.Store.CollectionSelector) (policy : CollectionPolicy) (caller : String)
    (filters : Fvapi.Json.Value) (valid : (⟨.attempts, caller, filters⟩ : Query).Valid)
    (missingNone : missingTarget (toState root.state) ⟨.attempts, caller, filters⟩ = none) :
    ∃ items, Fvapi.Store.readCollectionWithSelector root caller "attempts" filters select
      (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState root.state) (toAddress root.data.address)
        (Convert.world root.data.world) ⟨.attempts, caller, filters⟩ items := by
  have stateValid := rep.2.1.1
  have anyRow : ∃ rowN ∈ root.state.revisions, (rowN.caller == caller &&
      rowN.id == Fvapi.Store.textAt filters "row" &&
      rowN.revision == Fvapi.Store.numberAt filters "revision") = true := by
    simp only [missingTarget] at missingNone
    split at missingNone
    · rename_i holds
      simp only [toState, chron_eq, List.any_map, List.any_eq_true, Function.comp_def,
        FvapiProof.Store.Hist.mem_toList] at holds
      obtain ⟨rowN, rowIn, key⟩ := holds
      exact ⟨rowN, rowIn, by simpa [toRow] using key⟩
    · cases missingNone
  obtain ⟨rowN, foundRow⟩ : ∃ rowN, root.state.revisions.find? (fun row => row.caller == caller &&
      row.id == Fvapi.Store.textAt filters "row" &&
      row.revision == Fvapi.Store.numberAt filters "revision") = some rowN := by
    rw [FvapiProof.Store.Hist.find?_eq]
    exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr
      (by simpa only [FvapiProof.Store.Hist.mem_toList] using anyRow))
  have foundList := foundRow
  rw [FvapiProof.Store.Hist.find?_eq] at foundList
  have rowIn := List.mem_of_find?_eq_some foundList
  have rowKey := List.find?_some foundList
  simp only [Bool.and_eq_true, beq_iff_eq] at rowKey
  obtain ⟨⟨callerAt, idAt⟩, revisionAt⟩ := rowKey
  have rowSIn : toRow rowN ∈ (toState root.state).revisions := List.mem_map_of_mem rowIn
  obtain ⟨payload, attemptItems, facts⟩ := attempt_facts rep locals ascend rowIn
  obtain ⟨value, snapshotRow, attemptsField⟩ := facts.snapshot
  have historyN := facts.native
  rw [callerAt] at historyN
  have guard : ¬ (¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
      ¬ Fvapi.Store.collectionFilterValid "attempts" filters = true ∨
      ¬ Fvapi.Store.JsonValid filters) := guard_pass valid
  have missing : Fvapi.Store.collectionMissingTarget root.state caller "attempts" filters =
      none := by
    have mapped := missing_exact root.state ⟨.attempts, caller, filters⟩ valid
    rw [missingNone] at mapped
    exact Option.map_eq_none_iff.mp mapped
  have kind : Fvapi.Store.internalKind "attempts" = none := rfl
  have projection := projection_exact (toRow rowN) facts.numbered
  have attemptsBack : (toRow rowN).attempts.map fromAttempt = rowN.attempts.toList := by
    simp [toRow, List.map_map, Function.comp_def]
  rw [attemptsBack, FvapiProof.Store.Hist.ofList_toList] at projection
  unfold Fvapi.Store.readCollectionWithSelector
  simp only [guard, ↓reduceIte, missing, kind, foundRow, snapshotRow, attemptsField, historyN,
    bind, bind_ok_left]
  refine exists_mapM_bind (R := fun a item => ∃ reference payload,
    attemptItems[(toAttempt a).event - 1]? = some reference ∧
    (Convert.world root.data.world).recordAt reference = some payload ∧
    payload = attemptValue (toRow rowN).caller (toRow rowN).id (toAttempt a) ∧
    item = jsonObject [("record", reference), ("payload", payload)]) _ ?_ ?_
  · intro a aIn
    have aRow : a ∈ rowN.attempts.toList := (List.mem_filter.mp
      (by simpa only [FvapiProof.Store.Hist.filter_eq] using List.mem_mergeSort.mp aIn)).1
    have aSpec : toAttempt a ∈ (toRow rowN).attempts := List.mem_map_of_mem aRow
    obtain ⟨hj, atJ⟩ := attempt_at_event facts.numbered aSpec
    have eventAt := attempt_events facts.numbered _ hj
    simp only [List.length_nil, atJ] at eventAt
    have hjItems : (toAttempt a).event - 1 < attemptItems.length := by
      rw [facts.length]
      exact hj
    obtain ⟨rj, storedJ, attemptJ, atAttempt, shapeJ, presentJ, storedJEq, snapJ⟩ :=
      facts.reads _ hjItems
    rw [List.getElem?_eq_getElem hj, atJ, Option.some.injEq] at atAttempt
    subst atAttempt
    refine ⟨jsonObject [("record", attemptItems[(toAttempt a).event - 1]), ("payload", storedJ)],
      ?_, attemptItems[(toAttempt a).event - 1], storedJ, by simp [hjItems], ?_, storedJEq, rfl⟩
    · rw [find_index (j := (toAttempt a).event - 1) hjItems]
      · simp only [native_ref_of shapeJ]
        exact snapJ
      · intro i h
        obtain ⟨r, stored, attempt, atI, shape, storedAt, storedEq, _⟩ := facts.reads i h
        have nativeStored : root.data.world.records (Convert.recordBack r) = some stored :=
          storedAt
        have hi : i < (toRow rowN).attempts.length := by
          rw [← facts.length]
          exact h
        have eventI := attempt_events facts.numbered i hi
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at atI
        simp only [List.length_nil, atI] at eventI
        simp only [native_ref_of shape, nativeStored, storedEq, attempt_value_event]
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq]
        have aEvent : (toAttempt a).event = a.event := rfl
        omega
    · unfold World.recordAt
      rw [shapeJ]
      exact presentJ
  · intro bs relatedBs
    exact ⟨valid, toRow rowN, _, attemptItems, rowSIn, callerAt, idAt, revisionAt, projection,
      payload, facts.present, facts.history,
      (FvapiProof.Store.Snapshot.relatedMapLeft _ toAttempt _ bs).mpr relatedBs⟩

end Attempts

/-- Every valid, present-target query over a sealed root reads exactly the reviewed items. -/
theorem read_exact {hash : Hash} {limits : Limits} {root : Fvapi.Store.SealedRoot}
    {rootRef : RecordRef .generation}
    (rep : Representation hash limits (toState root.state) (toAddress root.data.address)
      (Convert.world root.data.world) rootRef)
    (locals : ∀ ref payload, root.data.world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (ascend : ∀ ref payload, root.data.world.records ref = some payload →
      FvapiSpec.Json.keysAscend payload = true)
    (selectS : CollectionSelector) (policy : CollectionPolicy) (laws : policy.Laws)
    (bridge : FvapiSpec.Store.CollectionBridge selectS policy) (query : Query)
    (valid : query.Valid) (missingNone : missingTarget (toState root.state) query = none) :
    ∃ items, Fvapi.Store.readCollectionWithSelector root query.caller
      (fromCollection query.collection).name query.filters (fromCollectionSelector selectS)
      (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState root.state) (toAddress root.data.address)
        (Convert.world root.data.world) query items := by
  obtain ⟨collection, caller, filters⟩ := query
  cases collection
  case entries =>
    exact read_index rep _ policy .entries .entries rfl rfl caller filters valid missingNone
  case entryHeads =>
    exact read_index rep _ policy .entryHeads .entryHeads rfl rfl caller filters valid missingNone
  case spec =>
    exact read_index rep _ policy .spec .spec rfl rfl caller filters valid missingNone
  case digest =>
    exact read_index rep _ policy .digest .digest rfl rfl caller filters valid missingNone
  case subject =>
    exact read_index rep _ policy .subject .subject rfl rfl caller filters valid missingNone
  case rowsIndex =>
    exact read_index rep _ policy .rowsIndex .rows rfl rfl caller filters valid missingNone
  case openMiss =>
    exact read_index rep _ policy .openMiss .openMiss rfl rfl caller filters valid missingNone
  case idempotency =>
    exact read_index rep _ policy .idempotency .idempotency rfl rfl caller filters valid
      missingNone
  case requests => exact read_requests _ policy caller filters rep valid
  case answers => exact read_answers _ policy caller filters rep valid
  case changes => exact read_changes _ policy caller filters rep valid
  case catalog => exact read_catalog selectS policy caller filters rep laws bridge valid
  case rows => exact read_rows selectS policy caller filters rep laws bridge valid
  case attempts =>
    exact read_attempts rep locals ascend _ policy caller filters valid missingNone
  case otherMatches =>
    exact read_matches selectS policy caller filters rep laws bridge .otherMatches (.inl rfl)
      valid missingNone
  case keyMatches =>
    exact read_matches selectS policy caller filters rep laws bridge .keyMatches (.inr rfl)
      valid missingNone

section Local

variable {hash : Hash} {limits : Limits} {S : State} {A₁ A₂ : AddressMap} {W₁ W₂ : World}
  {root : RecordRef .generation}

theorem origin_logical {o : Origin} (inside : o ∈ S.origins) :
    LogicalRef.origin o.caller o.id ∈ logicalRefs S := by
  simp only [logicalRefs, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨o, inside, rfl⟩))))))

/-- Every logical name an index item carries is an authority root. -/
theorem index_item_logical (valid : S.Valid) {kind : IndexKind} {item : IndexItem}
    (denotes : IndexDenotes S kind item) :
    ∀ logical, (match item with
      | .entry e | .entryHead e => logical = .entry e
      | .row caller id rev | .openMiss caller _ id rev => logical = .row caller id rev
      | .idempotency caller _ row => logical = .origin caller row
      | _ => False) → logical ∈ S.authority.flatMap Event.roots := by
  intro logical named
  apply valid.2.2.1.2.2.1.subset
  cases kind <;> cases item <;> simp only [IndexDenotes] at denotes <;> simp only at named
  all_goals subst named
  · obtain ⟨e, eIn, rfl⟩ := denotes
    exact entry_logical eIn
  · obtain ⟨e, eIn, rfl, _⟩ := denotes
    exact entry_logical eIn
  · obtain ⟨r, found, rfl⟩ := denotes
    have rIn := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
    have key := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    rw [← key.1, ← key.2]
    exact row_logical rIn
  · obtain ⟨r, found, rfl, rfl⟩ := denotes
    have current := List.mem_of_find?_eq_some found
    have rIn := (List.mem_filter.mp current).1
    have key := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    rw [← key.1.1.1]
    exact row_logical rIn
  · obtain ⟨o, found, rfl⟩ := denotes
    have oIn := List.mem_of_find?_eq_some found
    have key := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    rw [← key.1.1]
    exact origin_logical oIn

theorem snapshots_local (rep : Representation hash limits S A₁ W₁ root)
    (addresses : FvapiProof.Store.StartupCongruence.Agree A₁ A₂ (S.authority.flatMap Event.roots))
    (worlds : FvapiProof.Store.SnapshotLocal.Agree W₁ W₂ (Reachable W₁ [.record root.erase]))
    {refs : List LogicalRef} (inside : ∀ logical ∈ refs, logical ∈ logicalRefs S)
    {items : List Fvapi.Json.Value} (related : snapshots A₁ W₁ refs items) :
    snapshots A₂ W₂ refs items := by
  apply FvapiProof.Store.SnapshotLocal.related_mono _ related
  intro logical logicalIn value ⟨payload, found, same⟩
  have rootIn := rep.2.1.1.2.2.1.2.2.1.subset (inside logical logicalIn)
  have reached := FvapiProof.Store.SnapshotLocal.roots_reachable rep logical rootIn
  unfold recordSnapshot
  rw [← addresses logical rootIn]
  exact ⟨payload, by rw [← worlds.records _ reached]; exact found, same⟩

/-- Collection denotation reads only reachable records under root-bound names: worlds agreeing
on the closure and address maps agreeing on the roots denote the same items. -/
theorem collection_local (rep : Representation hash limits S A₁ W₁ root)
    (addresses : FvapiProof.Store.StartupCongruence.Agree A₁ A₂ (S.authority.flatMap Event.roots))
    (worlds : FvapiProof.Store.SnapshotLocal.Agree W₁ W₂ (Reachable W₁ [.record root.erase]))
    {policy : CollectionPolicy} {query : Query} {items : List Fvapi.Json.Value}
    (denotes : CollectionDenotes policy S A₁ W₁ query items) :
    CollectionDenotes policy S A₂ W₂ query items := by
  have valid := rep.2.1.1
  have closure := rep.2.2.2.2.1
  obtain ⟨queryValid, rest⟩ := denotes
  refine ⟨queryValid, ?_⟩
  obtain ⟨collection, caller, filters⟩ := query
  have indexCase : ∀ kind all selected, IndexExact S kind all →
      selected = selectedIndexItems ⟨collection, caller, filters⟩ all →
      selected.map (indexItemValue A₁) = selected.map (indexItemValue A₂) := by
    intro kind all selected exact selectedAt
    apply List.map_congr_left
    intro item inside
    rw [selectedAt] at inside
    unfold selectedIndexItems at inside
    have denotesItem := (exact.2.2 item).mp (List.mem_filter.mp inside).1
    exact FvapiProof.Store.StartupCongruence.index_item_value_congr fun logical named =>
      addresses logical (index_item_logical valid denotesItem logical named)
  cases collection
  case requests =>
    refine snapshots_local rep addresses worlds (fun logical inside => ?_) rest
    obtain ⟨audit, auditIn, rfl⟩ := List.mem_map.mp inside
    exact audit_logical (List.mem_filter.mp auditIn).1
  case answers =>
    refine snapshots_local rep addresses worlds (fun logical inside => ?_) rest
    obtain ⟨answer, answerIn, rfl⟩ := List.mem_map.mp inside
    exact answer_logical (List.mem_filter.mp answerIn).1
  case changes =>
    refine snapshots_local rep addresses worlds (fun logical inside => ?_) rest
    obtain ⟨row, rowIn, rfl⟩ := List.mem_map.mp inside
    exact row_logical (List.mem_filter.mp rowIn).1
  case rows =>
    obtain ⟨rows, holds, nodup, members, related⟩ := rest
    refine ⟨rows, holds, nodup, members, snapshots_local rep addresses worlds
      (fun logical inside => ?_) related⟩
    obtain ⟨row, rowIn, rfl⟩ := List.mem_map.mp inside
    exact row_logical (List.mem_filter.mp ((members row).mp rowIn).1).1
  case catalog =>
    obtain ⟨members, holds, nodup, known, related⟩ := rest
    refine ⟨members, holds, nodup, known, snapshots_local rep addresses worlds
      (fun logical inside => ?_) related⟩
    obtain ⟨e, eIn, rfl⟩ := List.mem_map.mp inside
    obtain ⟨entry, found⟩ := known e eIn
    exact known_logical found
  case otherMatches => exact rest
  case keyMatches => exact rest
  case attempts =>
    obtain ⟨row, attempts, refs, rowIn, callerAt, idAt, revisionAt, projection, rowPayload,
      present, history, related⟩ := rest
    have logicalIn := row_logical rowIn
    have rootIn := valid.2.2.1.2.2.1.subset logicalIn
    have reached := FvapiProof.Store.SnapshotLocal.roots_reachable rep _ rootIn
    obtain ⟨p, _, meaningPresent, kindAt, _⟩ := rep.2.2.2.2.2.1 _ rootIn
    obtain rfl : p = rowPayload := Option.some.inj (meaningPresent.symm.trans present)
    have admissible := FvapiProof.Store.SnapshotLocal.admissible_of_reached closure reached present
    have plain := FvapiProof.Store.SnapshotLocal.payload_plain admissible
    rw [kindAt] at admissible
    have headWithin := FvapiProof.Store.SnapshotLocal.within_payload_field reached present plain
      (name := "attempts") (by decide)
    have headPlain : objectRefOf (field p "attempts") = none :=
      FvapiProof.Store.SnapshotLocal.field_plain admissible.1 (List.mem_of_getElem? (i := 7) rfl)
        (by decide)
    have itemsWithin := FvapiProof.Store.SnapshotLocal.history_items_within closure headWithin
      headPlain history
    refine ⟨row, attempts, refs, rowIn, callerAt, idAt, revisionAt, projection, p, ?_,
      FvapiProof.Store.SnapshotLocal.history_transfer worlds closure headWithin headPlain history,
      FvapiProof.Store.SnapshotLocal.related_mono (fun _ _ _ ⟨reference, payload, located, rec,
        same, itemAt⟩ => ⟨reference, payload, located,
          FvapiProof.Store.SnapshotLocal.record_at_transfer worlds
            (itemsWithin reference (List.mem_of_getElem? located)) rec, same, itemAt⟩) related⟩
    rw [← addresses _ rootIn, ← worlds.records _ reached]
    exact present
  all_goals
    obtain ⟨kind, all, selected, kindAt, exact, selectedAt, itemsAt⟩ := rest
    exact ⟨kind, all, selected, kindAt, exact, selectedAt,
      itemsAt.trans (indexCase kind all selected exact selectedAt)⟩

end Local

section Unique

theorem projection_unique {row : Row} {first second : List Attempt}
    (one : AttemptProjection row first) (two : AttemptProjection row second) : first = second := by
  have nodup : ∀ {xs : List Attempt}, xs.Pairwise (fun a b => b.number < a.number) → xs.Nodup :=
    fun ordered => ordered.imp fun less same => by subst same; exact Nat.lt_irrefl _ less
  have permutation : first.Perm second :=
    (List.perm_ext_iff_of_nodup (nodup one.1) (nodup two.1)).mpr fun item => by
      rw [one.2 item, two.2 item]
  apply List.Perm.eq_of_pairwise (le := fun a b : Attempt => b.number < a.number) ?_ one.1 two.1
    permutation
  intro a b _ _ forward backward
  exact absurd (Nat.lt_trans forward backward) (Nat.lt_irrefl _)

theorem collection_unique {hash : Hash} {limits : Limits} {root : Fvapi.Store.SealedRoot}
    {rootRef : RecordRef .generation}
    (rep : Representation hash limits (toState root.state) (toAddress root.data.address)
      (Convert.world root.data.world) rootRef)
    (locals : ∀ ref payload, root.data.world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    {policy : CollectionPolicy} (laws : policy.Laws) {query : Query}
    {first second : List Fvapi.Json.Value}
    (one : CollectionDenotes policy (toState root.state) (toAddress root.data.address)
      (Convert.world root.data.world) query first)
    (two : CollectionDenotes policy (toState root.state) (toAddress root.data.address)
      (Convert.world root.data.world) query second) : first = second := by
  have valid := rep.2.1.1
  obtain ⟨queryValid, oneRest⟩ := one
  obtain ⟨_, twoRest⟩ := two
  have snapUnique : ∀ {refs : List LogicalRef} {a b : List Fvapi.Json.Value},
      snapshots (toAddress root.data.address) (Convert.world root.data.world) refs a →
      snapshots (toAddress root.data.address) (Convert.world root.data.world) refs b → a = b :=
    fun left right => FvapiProof.Store.Snapshot.relatedUnique
      (recordSnapshot (toAddress root.data.address) (Convert.world root.data.world))
      (fun _ _ _ l r => FvapiProof.Store.Snapshot.recordSnapshotUnique l r) left right
  obtain ⟨collection, caller, filters⟩ := query
  cases collection
  case requests => exact snapUnique oneRest twoRest
  case answers => exact snapUnique oneRest twoRest
  case changes => exact snapUnique oneRest twoRest
  case rows =>
    obtain ⟨rows₁, holds₁, _, _, related₁⟩ := oneRest
    obtain ⟨rows₂, holds₂, _, _, related₂⟩ := twoRest
    obtain ⟨rows₀, _, _, _, unique⟩ := laws.1 _ caller filters valid queryValid.2.1
    rw [unique rows₁ holds₁] at related₁
    rw [unique rows₂ holds₂] at related₂
    exact snapUnique related₁ related₂
  case catalog =>
    obtain ⟨m₁, h₁, _, _, related₁⟩ := oneRest
    obtain ⟨m₂, h₂, _, _, related₂⟩ := twoRest
    obtain ⟨m₀, _, _, unique⟩ := laws.2.1 _ caller valid
    rw [unique m₁ h₁] at related₁
    rw [unique m₂ h₂] at related₂
    exact snapUnique related₁ related₂
  case otherMatches =>
    obtain ⟨m₁, h₁, _, _, rfl⟩ := oneRest
    obtain ⟨m₂, h₂, _, _, rfl⟩ := twoRest
    simp only [↓reduceIte] at h₁ h₂
    obtain ⟨m₀, _, _, unique⟩ := laws.2.2.1 _ caller _ _ valid
    rw [unique m₁ h₁, unique m₂ h₂]
  case keyMatches =>
    obtain ⟨m₁, h₁, _, _, rfl⟩ := oneRest
    obtain ⟨m₂, h₂, _, _, rfl⟩ := twoRest
    have different : ¬ (Collection.keyMatches = Collection.otherMatches) := by decide
    simp only [different, ↓reduceIte] at h₁ h₂
    obtain ⟨m₀, _, _, unique⟩ := laws.2.2.2 _ caller _ _ valid
    rw [unique m₁ h₁, unique m₂ h₂]
  case attempts =>
    obtain ⟨row₁, att₁, refs₁, rowIn₁, c₁, i₁, v₁, proj₁, p₁, present₁, hist₁, rel₁⟩ := oneRest
    obtain ⟨row₂, att₂, refs₂, rowIn₂, c₂, i₂, v₂, proj₂, p₂, present₂, hist₂, rel₂⟩ := twoRest
    obtain rfl : row₁ = row₂ := row_key_unique valid rowIn₁ rowIn₂ (c₁.trans c₂.symm)
      (i₁.trans i₂.symm) (v₁.trans v₂.symm)
    obtain rfl : p₁ = p₂ := Option.some.inj (present₁.symm.trans present₂)
    obtain rfl : att₁ = att₂ := projection_unique proj₁ proj₂
    have logicalIn := row_logical rowIn₁
    have rootIn := valid.2.2.1.2.2.1.subset logicalIn
    obtain ⟨p, _, meaningPresent, kindAt, _⟩ := rep.2.2.2.2.2.1 _ rootIn
    obtain rfl : p = p₁ := Option.some.inj (meaningPresent.symm.trans present₁)
    have presentN : root.data.world.records (Convert.recordBack (toAddress root.data.address
        (.row row₁.caller row₁.id row₁.revision))) = some p := present₁
    have admissibleN := locals _ p presentN
    have kindN : (Convert.recordBack (toAddress root.data.address
        (.row row₁.caller row₁.id row₁.revision))).kind = .rowRevision := by
      simp only [Convert.recordBack, kindAt]
      rfl
    rw [kindN] at admissibleN
    have headLocal : Fvapi.Store.HeadLocal (Fvapi.Store.field p "attempts") := admissibleN.2.1
    have exact := fun refs => FvapiProof.Store.Formats.history_items_exact root.state
      root.data.world locals (Fvapi.Store.field p "attempts") headLocal
      (.attempts row₁.caller row₁.id) refs
    have found₁ := (exact refs₁).mpr (by simpa [toStream] using hist₁)
    have found₂ := (exact refs₂).mpr (by simpa [toStream] using hist₂)
    obtain rfl : refs₁ = refs₂ := Option.some.inj (found₁.symm.trans found₂)
    exact FvapiProof.Store.Snapshot.relatedUnique _ (fun _ _ _ ⟨r, q, located, rec, _, itemAt⟩
      ⟨r', q', located', rec', _, itemAt'⟩ => by
        obtain rfl : r = r' := Option.some.inj (located.symm.trans located')
        obtain rfl : q = q' := Option.some.inj (rec.symm.trans rec')
        exact itemAt.trans itemAt'.symm) rel₁ rel₂
  all_goals
    obtain ⟨k₁, all₁, s₁, kAt₁, ex₁, sAt₁, iAt₁⟩ := oneRest
    obtain ⟨k₂, all₂, s₂, kAt₂, ex₂, sAt₂, iAt₂⟩ := twoRest
    obtain rfl : k₁ = k₂ := Option.some.inj (kAt₁.symm.trans kAt₂)
    obtain rfl : all₁ = all₂ := FvapiProof.Store.Model.indexExactUnique ex₁ ex₂
    rw [iAt₁, iAt₂, sAt₁, sAt₂]

end Unique

end FvapiProof.Store.SnapshotCollections
