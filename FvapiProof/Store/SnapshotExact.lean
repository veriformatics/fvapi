import FvapiProof.Store.SnapshotCollections
import FvapiProof.Store.SnapshotReadPage
import FvapiProof.Store.SnapshotPure
import FvapiProof.Store.SnapshotPage
import FvapiProof.Store.SnapshotPageEmit
import FvapiProof.Store.Model.Adapter

open private Fvapi.Store.validatedSnapshot Fvapi.Store.selectedSnapshot Fvapi.Store.readError
  from FvapiRef.Store.Collections

/-! The snapshot component of the store surface: production snapshot reads, pages and pins
accept exactly the reviewed representations and return exactly the reviewed collections. -/
namespace FvapiProof.Store.SnapshotExact

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreModel

theorem world_from (w : World) : Convert.world (fromWorld w) = w := by
  cases w
  simp only [Convert.world, fromWorld]
  congr 1
  · funext ref
    have back : ∀ held : Option Bytes, (held.map fromBytes).map toBytes = held :=
      fun held => by cases held <;> rfl
    cases ref with
    | blob b => exact back _
    | record r =>
      simp only [Convert.objectBack, toObjectRef, FvapiProof.Store.Formats.model_record,
        FvapiProof.Store.Formats.record_roundtrip_spec, back]
  · funext r
    simp only [FvapiProof.Store.Formats.model_record,
      FvapiProof.Store.Formats.record_roundtrip_spec]

theorem root_from (r : RecordRef .generation) : toRecordRef (fromRecordRef r) = r := by
  cases r
  rfl

theorem rep_from (bridge : SnapshotBridge) (hash : Hash) (limits : Limits)
    (snapshot : SnapshotData) :
    Representation hash limits (toState (fromSnapshotData bridge snapshot).state)
      (toAddress (fromSnapshotData bridge snapshot).address)
      (Convert.world (fromSnapshotData bridge snapshot).world)
      (toRecordRef (fromSnapshotData bridge snapshot).root) ↔
    Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root := by
  obtain ⟨instanceId, ⟨⟨hex⟩, bytes⟩, state, address, world, binding⟩ := snapshot
  simp only [fromSnapshotData, stateSpecRoundTrip, addressSpecRoundTrip, world_from]
  rfl

theorem validated_invalid (hash : Fvapi.Store.Hash) (limits : Fvapi.Store.Limits)
    (snapshot : Fvapi.Store.SnapshotData) (e : Fvapi.Store.PinError)
    (failed : Fvapi.Store.validatedSnapshot hash limits snapshot = .error e) :
    e = .invalid := by
  unfold Fvapi.Store.validatedSnapshot at failed
  split at failed
  · cases failed
    rfl
  simp only at failed
  split at failed
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at failed
    exact failed.symm
  simp only [pure, Except.pure, bind, Except.bind] at failed
  split at failed
  · cases failed
    rfl
  · cases failed

section Spec

variable {hash : Hash} {limits : Limits} {policy : CollectionPolicy} {snapshot : SnapshotData}
  {query : Query} {result : Except PinError (List Fvapi.Json.Value)}

theorem spec_invalid (refused : ¬ query.Valid ∨
      ¬ Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root) :
    SnapshotRead hash limits policy snapshot query result ↔ result = .error .invalid := by
  constructor
  · intro read
    cases read with
    | invalid _ => rfl
    | missing valid rep _ =>
      rcases refused with bad | bad
      · exact absurd valid bad
      · exact absurd rep bad
    | ok rep _ denotes =>
      rcases refused with bad | bad
      · exact absurd denotes.1 bad
      · exact absurd rep bad
  · rintro rfl
    exact .invalid refused

theorem spec_missing {e : PinError} (valid : query.Valid)
    (rep : Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root)
    (missing : missingTarget snapshot.state query = some e) :
    SnapshotRead hash limits policy snapshot query result ↔ result = .error e := by
  constructor
  · intro read
    cases read with
    | invalid refused =>
      rcases refused with bad | bad
      · exact absurd valid bad
      · exact absurd rep bad
    | missing _ _ found =>
      rw [missing] at found
      cases found
      rfl
    | ok _ none _ =>
      rw [missing] at none
      cases none
  · rintro rfl
    exact .missing valid rep missing

theorem spec_ok (valid : query.Valid)
    (rep : Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root)
    (missing : missingTarget snapshot.state query = none) :
    SnapshotRead hash limits policy snapshot query result ↔ ∃ items, result = .ok items ∧
      CollectionDenotes policy snapshot.state snapshot.address snapshot.world query items := by
  constructor
  · intro read
    cases read with
    | invalid refused =>
      rcases refused with bad | bad
      · exact absurd valid bad
      · exact absurd rep bad
    | missing _ _ found =>
      rw [missing] at found
      cases found
    | ok _ _ denotes => exact ⟨_, rfl, denotes⟩
  · rintro ⟨items, rfl, denotes⟩
    exact .ok rep missing denotes

end Spec

theorem acquired_read (hash : Hash) (limits : Limits) (n : Fvapi.Store.SnapshotData)
    (sealed : Fvapi.Store.SealedRoot)
    (acquired : FvapiProof.Store.SnapshotAcquire.Acquired hash limits n sealed)
    (repSnap : Representation hash limits (toState n.state) (toAddress n.address)
      (Convert.world n.world) (toRecordRef n.root))
    (select : CollectionSelector) (policy : CollectionPolicy) (laws : policy.Laws)
    (selectBridge : FvapiSpec.Store.CollectionBridge select policy) (query : Query)
    (valid : query.Valid) (missingNone : missingTarget (toState n.state) query = none) :
    ∃ items, Fvapi.Store.readCollectionWithSelector sealed query.caller
      (fromCollection query.collection).name query.filters (fromCollectionSelector select)
      (Convert.hashBack hash) = .ok items ∧
      CollectionDenotes policy (toState n.state) (toAddress n.address) (Convert.world n.world)
        query items ∧
      ∀ other, CollectionDenotes policy (toState n.state) (toAddress n.address)
        (Convert.world n.world) query other → other = items := by
  obtain ⟨stateAt, cache, _, worldAt, repSealed, agreeRoots, agreeWorld⟩ := acquired
  have repRoot : Representation hash limits (toState sealed.state) (toAddress sealed.data.address)
      (Convert.world sealed.data.world) (toRecordRef n.root) := by
    rw [stateAt, FvapiProof.Store.SnapshotCollections.to_address_model, worldAt]
    exact repSealed
  have locals : ∀ ref payload, sealed.data.world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload := by
    rw [worldAt]
    exact FvapiProof.Store.Formats.cache_world_payload_valid _
  have ascend : ∀ ref payload, sealed.data.world.records ref = some payload →
      FvapiSpec.Json.keysAscend payload = true := by
    rw [worldAt]
    exact FvapiProof.Store.SnapshotCollections.cache_world_ascend _
  have missingRoot : missingTarget (toState sealed.state) query = none := by
    rw [stateAt]
    exact missingNone
  obtain ⟨items, readAt, denotesRoot⟩ := FvapiProof.Store.SnapshotCollections.read_exact repRoot
    locals ascend select policy laws selectBridge query valid missingRoot
  have toSnap : FvapiProof.Store.StartupCongruence.Agree (toAddress sealed.data.address)
      (toAddress n.address) ((toState sealed.state).authority.flatMap Event.roots) := by
    intro logical inside
    rw [stateAt] at inside
    rw [FvapiProof.Store.SnapshotCollections.to_address_model]
    exact (agreeRoots logical inside).symm
  have worldToSnap : FvapiProof.Store.SnapshotLocal.Agree (Convert.world sealed.data.world)
      (Convert.world n.world)
      (Reachable (Convert.world sealed.data.world) [.record (toRecordRef n.root).erase]) := by
    rw [worldAt]
    exact FvapiProof.Store.SnapshotLocal.agree_symm agreeWorld
  have fromSnap : FvapiProof.Store.StartupCongruence.Agree (toAddress n.address)
      (toAddress sealed.data.address) ((toState n.state).authority.flatMap Event.roots) := by
    intro logical inside
    rw [FvapiProof.Store.SnapshotCollections.to_address_model]
    exact agreeRoots logical inside
  have worldFromSnap : FvapiProof.Store.SnapshotLocal.Agree (Convert.world n.world)
      (Convert.world sealed.data.world)
      (Reachable (Convert.world n.world) [.record (toRecordRef n.root).erase]) := by
    rw [worldAt]
    exact agreeWorld
  have denotesSnap := FvapiProof.Store.SnapshotCollections.collection_local repRoot toSnap
    worldToSnap denotesRoot
  rw [stateAt] at denotesSnap
  refine ⟨items, readAt, denotesSnap, fun other otherDenotes => ?_⟩
  have back := FvapiProof.Store.SnapshotCollections.collection_local repSnap fromSnap
    worldFromSnap otherDenotes
  rw [← stateAt] at back
  exact FvapiProof.Store.SnapshotCollections.collection_unique repRoot locals laws back
    denotesRoot

theorem read_snapshot_exact (bridge : SnapshotBridge) (hash : Hash) (limits : Limits)
    (select : CollectionSelector) (policy : CollectionPolicy) (snapshot : SnapshotData)
    (query : Query) (result : Except PinError (List Fvapi.Json.Value)) (laws : policy.Laws)
    (selectBridge : FvapiSpec.Store.CollectionBridge select policy) :
    FvapiSpec.StoreModel.readSnapshot bridge hash limits select snapshot query = result ↔
      SnapshotRead hash limits policy snapshot query result := by
  have repIff := rep_from bridge hash limits snapshot
  have stateAt : toState (fromSnapshotData bridge snapshot).state = snapshot.state :=
    stateSpecRoundTrip _
  show ((Fvapi.Store.readSnapshot (Convert.hashBack hash) (fromLimits limits)
    (fromCollectionSelector select) (fromSnapshotData bridge snapshot)
    (fromQuery query)).mapError toPinError = result) ↔ _
  unfold Fvapi.Store.readSnapshot Fvapi.Store.selectedSnapshot
  simp only [fromQuery]
  by_cases valid : query.Valid
  · have validN : (fromQuery query).Valid :=
      (FvapiProof.Store.Snapshot.queryValidExact _).mpr (by rw [querySpecRoundTrip]; exact valid)
    simp only [fromQuery] at validN
    by_cases rep : Representation hash limits snapshot.state snapshot.address snapshot.world
        snapshot.root
    · obtain ⟨sealed, validated, acquired⟩ :=
        FvapiProof.Store.SnapshotAcquire.validated_complete hash limits _ (repIff.mpr rep)
      have missingMap := FvapiProof.Store.SnapshotCollections.missing_exact sealed.state query
        valid
      have sealedState : toState sealed.state = snapshot.state := by
        rw [acquired.1]
        exact stateAt
      rw [sealedState] at missingMap
      cases missingN : Fvapi.Store.collectionMissingTarget sealed.state query.caller
          (fromCollection query.collection).name query.filters with
      | some e =>
        rw [missingN] at missingMap
        rw [spec_missing valid rep missingMap.symm]
        simp [validN, validated, missingN, throw, throwThe, MonadExceptOf.throw, bind,
          Except.bind, Except.mapError]
        exact eq_comm
      | none =>
        rw [missingN] at missingMap
        have missingSnap : missingTarget (toState (fromSnapshotData bridge snapshot).state) query =
            none := by
          rw [stateAt]
          exact missingMap.symm
        obtain ⟨items, readAt, denotes, unique⟩ := acquired_read hash limits _ sealed acquired
          (repIff.mpr rep) select policy laws selectBridge query valid missingSnap
        rw [spec_ok valid rep missingMap.symm]
        simp only [validN, not_true_eq_false, ↓reduceIte, validated, missingN, readAt, bind,
          Except.bind, pure, Except.pure, Except.mapError]
        simp only [fromSnapshotData, stateSpecRoundTrip, addressSpecRoundTrip, world_from]
          at denotes unique
        constructor
        · rintro rfl
          exact ⟨items, rfl, denotes⟩
        · rintro ⟨other, rfl, otherDenotes⟩
          rw [unique other otherDenotes]
    · cases validated : Fvapi.Store.validatedSnapshot (Convert.hashBack hash) (fromLimits limits)
          (fromSnapshotData bridge snapshot) with
      | ok sealed =>
        exact absurd (repIff.mp (FvapiProof.Store.SnapshotAcquire.validated_sound hash limits _
          sealed validated).1) rep
      | error e =>
        obtain rfl := validated_invalid _ _ _ e validated
        rw [spec_invalid (.inr rep)]
        simp only [validN, not_true_eq_false, ↓reduceIte, bind, Except.bind,
          Except.mapError, toPinError]
        exact eq_comm
  · rw [spec_invalid (.inl valid)]
    have invalidN : ¬ (fromQuery query).Valid := fun native => valid (by
      have spec := (FvapiProof.Store.Snapshot.queryValidExact _).mp native
      rwa [querySpecRoundTrip] at spec)
    simp only [fromQuery] at invalidN
    simp only [invalidN, not_false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind, Except.mapError, toPinError]
    exact eq_comm

theorem reserve_exact (limits : Limits) (used add : Usage)
    (result : Except Resource Usage) :
    FvapiSpec.StoreModel.reserve (fromLimits limits) (fromUsage used) (fromUsage add) = result ↔
      Reservation limits used add result := by
  simpa only [limitsSpecRoundTrip, usageSpecRoundTrip] using
    FvapiProof.Store.Model.reservationExact (fromLimits limits) (fromUsage used) (fromUsage add)
      result

theorem bind_spec_invalid {hash : Hash} {limits : Limits} {policy : CollectionPolicy}
    {used : Usage} {snapshot : SnapshotData} {context : CursorContext} {query : Query}
    {retained pinned : Nat} {result : Except PinError PinnedCollection}
    (refused : ¬ ContextBinds context query snapshot ∨ ¬ query.Valid ∨
      ¬ Representation hash limits snapshot.state snapshot.address snapshot.world snapshot.root) :
    BindCollection hash limits policy used snapshot context query retained pinned result ↔
      result = .error .invalid := by
  constructor
  · intro bound
    cases bound with
    | invalid _ => rfl
    | missing b v r _ => rcases refused with h | h | h <;> contradiction
    | busy b v r _ _ => rcases refused with h | h | h <;> contradiction
    | ok b r _ _ d =>
      rcases refused with h | h | h
      · contradiction
      · exact absurd d.1 h
      · contradiction
  · rintro rfl
    exact .invalid refused

theorem bind_collection_exact (bridge : SnapshotBridge) (hash : Hash) (limits : Limits)
    (select : CollectionSelector) (policy : CollectionPolicy) (used : Usage)
    (snapshot : SnapshotData) (context : CursorContext) (query : Query) (retained pinned : Nat)
    (result : Except PinError PinnedCollection) (laws : policy.Laws)
    (selectBridge : FvapiSpec.Store.CollectionBridge select policy) :
    FvapiSpec.StoreModel.bindCollection bridge hash limits select used snapshot context query
      retained pinned = result ↔
      BindCollection hash limits policy used snapshot context query retained pinned result := by
  have repIff := rep_from bridge hash limits snapshot
  have stateAt : toState (fromSnapshotData bridge snapshot).state = snapshot.state :=
    stateSpecRoundTrip _
  have bindsIff := FvapiProof.Store.Snapshot.contextBindsExact bridge context query snapshot
  show (((Fvapi.Store.bindCollection (Convert.hashBack hash) (fromLimits limits)
    (fromCollectionSelector select) (fromUsage used) (fromSnapshotData bridge snapshot)
    (fromCursorContext context) (fromQuery query) retained pinned).mapError toPinError).map
      (toPinnedCollection bridge) = result) ↔ _
  unfold Fvapi.Store.bindCollection Fvapi.Store.selectedSnapshot
  by_cases binds : ContextBinds context query snapshot
  · have bindsN := bindsIff.mpr binds
    simp only [fromQuery] at bindsN ⊢
    simp only [bindsN, not_true_eq_false, ↓reduceIte]
    by_cases valid : query.Valid
    · have validN : (fromQuery query).Valid :=
        (FvapiProof.Store.Snapshot.queryValidExact _).mpr (by rw [querySpecRoundTrip]; exact valid)
      simp only [fromQuery] at validN
      by_cases rep : Representation hash limits snapshot.state snapshot.address snapshot.world
          snapshot.root
      · obtain ⟨sealed, validated, acquired⟩ :=
          FvapiProof.Store.SnapshotAcquire.validated_complete hash limits _ (repIff.mpr rep)
        have missingMap := FvapiProof.Store.SnapshotCollections.missing_exact sealed.state query
          valid
        have sealedState : toState sealed.state = snapshot.state := by
          rw [acquired.1]
          exact stateAt
        rw [sealedState] at missingMap
        cases missingN : Fvapi.Store.collectionMissingTarget sealed.state query.caller
            (fromCollection query.collection).name query.filters with
        | some e =>
          rw [missingN] at missingMap
          simp [validN, validated, missingN, throw, throwThe, MonadExceptOf.throw, bind,
            Except.bind, Except.mapError, Except.map]
          constructor
          · rintro rfl
            exact .missing binds valid rep missingMap.symm
          · intro bound
            cases bound with
            | invalid refused => rcases refused with h | h | h <;> contradiction
            | missing _ _ _ found =>
              rw [← missingMap] at found
              cases found
              rfl
            | busy _ _ _ none _ => rw [← missingMap] at none; cases none
            | ok _ _ none _ _ => rw [← missingMap] at none; cases none
        | none =>
          rw [missingN] at missingMap
          have missingSnap : missingTarget (toState (fromSnapshotData bridge snapshot).state)
              query = none := by
            rw [stateAt]
            exact missingMap.symm
          obtain ⟨items, readAt, denotes, unique⟩ := acquired_read hash limits _ sealed acquired
            (repIff.mpr rep) select policy laws selectBridge query valid missingSnap
          simp only [fromSnapshotData, stateSpecRoundTrip, addressSpecRoundTrip, world_from]
            at denotes unique
          have reserveSpec := fun r => reserve_exact limits used ⟨0, 0, 0, 1, retained, pinned⟩ r
          cases reserved : Fvapi.Store.reserve (fromLimits limits) (fromUsage used)
              ⟨0, 0, 0, 1, retained, pinned⟩ with
          | error resource =>
            have busy := (reserveSpec (.error (toResource resource))).mp (by
              unfold FvapiSpec.StoreModel.reserve
              rw [show fromUsage (⟨0, 0, 0, 1, retained, pinned⟩ : Usage) =
                (⟨0, 0, 0, 1, retained, pinned⟩ : Fvapi.Store.Usage) from rfl, reserved])
            simp [validN, validated, missingN, throw, throwThe, MonadExceptOf.throw,
              bind, Except.bind, Except.mapError, Except.map, toPinError]
            constructor
            · rintro rfl
              exact .busy binds valid rep missingMap.symm busy
            · intro bound
              cases bound with
              | invalid refused => rcases refused with h | h | h <;> contradiction
              | missing _ _ _ found => rw [← missingMap] at found; cases found
              | busy _ _ _ _ other =>
                have same := ((reserveSpec _).mpr other).symm.trans ((reserveSpec _).mpr busy)
                cases same
                rfl
              | ok _ _ _ other _ =>
                have same := ((reserveSpec _).mpr other).symm.trans ((reserveSpec _).mpr busy)
                cases same
          | ok usage =>
            have room := (reserveSpec (.ok (toUsage usage))).mp (by
              unfold FvapiSpec.StoreModel.reserve
              rw [show fromUsage (⟨0, 0, 0, 1, retained, pinned⟩ : Usage) =
                (⟨0, 0, 0, 1, retained, pinned⟩ : Fvapi.Store.Usage) from rfl, reserved])
            simp [validN, validated, missingN, readAt, bind, Except.bind,
              Except.mapError, Except.map, pure, Except.pure, toPinnedCollection,
              cursorContextSpecRoundTrip, toQuery, collectionSpecRoundTrip,
              snapshotDataSpecRoundTrip]
            constructor
            · rintro rfl
              exact .ok binds rep missingMap.symm room denotes
            · intro bound
              cases bound with
              | invalid refused => rcases refused with h | h | h <;> contradiction
              | missing _ _ _ found => rw [← missingMap] at found; cases found
              | busy _ _ _ _ other =>
                have same := ((reserveSpec _).mpr other).symm.trans ((reserveSpec _).mpr room)
                cases same
              | ok _ _ _ _ otherDenotes => rw [unique _ otherDenotes]
      · cases validated : Fvapi.Store.validatedSnapshot (Convert.hashBack hash)
            (fromLimits limits) (fromSnapshotData bridge snapshot) with
        | ok sealed =>
          exact absurd (repIff.mp (FvapiProof.Store.SnapshotAcquire.validated_sound hash limits
            _ sealed validated).1) rep
        | error e =>
          obtain rfl := validated_invalid _ _ _ e validated
          rw [bind_spec_invalid (.inr (.inr rep))]
          simp only [validN, not_true_eq_false, ↓reduceIte, bind, Except.bind, Except.mapError,
            Except.map, toPinError]
          exact eq_comm
    · rw [bind_spec_invalid (.inr (.inl valid))]
      have invalidN : ¬ (fromQuery query).Valid := fun native => valid (by
        have spec := (FvapiProof.Store.Snapshot.queryValidExact _).mp native
        rwa [querySpecRoundTrip] at spec)
      simp only [fromQuery] at invalidN
      simp only [invalidN, not_false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind, Except.mapError, Except.map, toPinError]
      exact eq_comm
  · have bindsN : ¬ Fvapi.Store.ContextBinds (fromCursorContext context) (fromQuery query)
        (fromSnapshotData bridge snapshot) := fun native => binds (bindsIff.mp native)
    simp only [fromQuery] at bindsN ⊢
    simp only [bindsN, not_false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind, Except.mapError, Except.map, toPinError]
    constructor
    · rintro rfl
      exact .invalid (.inl binds)
    · intro bound
      cases bound with
      | invalid _ => rfl
      | missing bound' _ _ _ => exact absurd bound' binds
      | busy bound' _ _ _ _ => exact absurd bound' binds
      | ok bound' _ _ _ _ => exact absurd bound' binds

/-- The snapshot component of the store surface, for every bound pure surface. -/
theorem snapshot_exact (base : PureSurface) :
    SnapshotExactFor (bindModelFields
      (bindSnapshotFields FvapiProof.Store.Snapshot.snapshotBridge base)) := by
  refine ⟨FvapiProof.Store.Model.cursorFieldExact _, FvapiProof.Store.Model.pageFieldExact _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, FvapiProof.Store.Snapshot.emitPageFieldExact _ base,
    FvapiProof.Store.Snapshot.pagePinnedFieldExact _ base⟩
  · intro hash limits select policy snapshot query result _ laws selectBridge
    exact read_snapshot_exact _ hash limits select policy snapshot query result laws selectBridge
  · intro hash limits select policy snapshot query position limit budget size result _ laws
      selectBridge
    exact FvapiProof.Store.Snapshot.pageSnapshotExactOfRead _ hash limits select policy snapshot
      query position limit budget size result
      (fun r => read_snapshot_exact _ hash limits select policy snapshot query r laws selectBridge)
  · intro hash limits select policy used snapshot context query retained pinned result _ laws
      selectBridge
    exact bind_collection_exact _ hash limits select policy used snapshot context query retained
      pinned result laws selectBridge
  · intro pin
    exact FvapiProof.Store.Snapshot.releasedExact _ pin
  · intro pin result
    exact FvapiProof.Store.Snapshot.readPinnedExact _ pin result
  · intro table cursor result
    exact FvapiProof.Store.Snapshot.installCursorExact table cursor result
  · intro now table
    exact FvapiProof.Store.Snapshot.expireCursorsExact now table

#print axioms snapshot_exact

end FvapiProof.Store.SnapshotExact
