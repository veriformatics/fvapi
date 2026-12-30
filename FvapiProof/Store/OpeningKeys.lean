import Fvapi.Store.OpeningKeys
import FvapiProof.Store.A1Bind
import FvapiProof.Store.A3Positions
import FvapiProof.Store.N6Chain
import FvapiProof.Store.Texts
import FvapiRef.Store.TraversalDemand

/-! C1b: every keyed read of an opening (`Fvapi/Store/OpeningKeys.lean`) = the scan that it
replaces, on every input. -/
namespace FvapiProof.Store.OpeningKeys

open Fvapi.Store Fvapi.Json
open Fvapi.Store.Opening
open FvapiProof.Store.N6Index

/-! ### Visited objects -/

/-- `decodeRecord` succeeds under the record's own kind alone. -/
theorem ownRecord_decode (kind : Kind) (bytes : Bytes) :
    (match decodeRecord kind bytes with | .ok payload => some payload | .error _ => none) =
      (ownRecord bytes).bind fun own => if own.1 = kind then some own.2 else none := by
  unfold decodeRecord ownRecord
  cases Fvapi.Json.decode bytes with
  | error error => rfl
  | ok value =>
    dsimp only
    by_cases generic : GenericValue bytes value
    · simp only [generic, ↓reduceIte]
      cases named : kindOfName (textAt value "kind") with
      | none =>
        cases decoded : decodePayload kind value with
        | error error => rfl
        | ok payload =>
          rw [decodePayload_kind decoded] at named
          cases named
      | some own =>
        dsimp only
        by_cases same : own = kind
        · subst same
          cases decodePayload own value <;> simp
        · cases decoded : decodePayload kind value with
          | error error => cases decodePayload own value <;> simp [same]
          | ok payload =>
            rw [decodePayload_kind decoded] at named
            exact absurd (Option.some.inj named).symm same
    · simp only [generic, ↓reduceIte]
      rfl

theorem visited_eq (texts : Texts) (known : Option Known) (item : CacheEntry) :
    visited texts known item = ⟨item, match item.key.space with
      | .blob => none
      | .record => ownRecord item.bytes⟩ := by
  unfold visited
  cases item.key.space with
  | blob => rfl
  | record =>
    dsimp only
    rw [Known.recordOf_eq]
    cases ownRecord item.bytes with
    | none => rfl
    | some own => simp only [Option.map_some, FvapiProof.Store.Texts.mapTexts_eq]

/-- What the walk kept decides nothing. -/
theorem visited_known (texts : Texts) (known : Option Known) (item : CacheEntry) :
    visited texts known item = visited texts none item := by
  rw [visited_eq, visited_eq]

theorem visits_get (texts : Texts) (cache : ReadCache) (key : ObjectKey) :
    (VisitIndex.of (cache.map (visited texts none))).get? (cacheKeyOf key) =
      (cached cache key).map (visited texts none) := by
  have general : ∀ (items : ReadCache) (index : VisitIndex),
      ((items.map (visited texts none)).foldl (fun index seen =>
          index.insertIfNew (cacheKeyOf seen.item.key) seen) index).get? (cacheKeyOf key) =
        (index.get? (cacheKeyOf key)).or
          ((items.find? fun item => item.key == key).map (visited texts none)) := by
    intro items
    induction items with
    | nil => intro index; simp
    | cons item rest ih =>
      intro index
      rw [List.map_cons, List.foldl_cons, ih]
      simp only [visited, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insertIfNew,
        Std.LawfulEqCmp.compare_eq_iff_eq, Std.TreeMap.mem_iff_contains,
        Std.TreeMap.contains_eq_isSome_getElem?, List.find?_cons]
      by_cases same : item.key = key
      · subst same
        cases index[cacheKeyOf item.key]? <;> simp [visited]
      · have different : cacheKeyOf item.key ≠ cacheKeyOf key :=
          fun h => same (cacheKeyOf_inj h)
        have unequal : (item.key == key) = false := by simp [same]
        simp [different, unequal]
  unfold VisitIndex.of cached
  rw [general]
  simp

theorem world_eq (texts : Texts) (cache : ReadCache) :
    (VisitIndex.of (cache.map (visited texts none))).world = cacheWorld cache := by
  unfold VisitIndex.world cacheWorld
  simp only [visits_get]
  congr 1
  · funext ref
    cases cached cache (objectKey ref) <;> rfl
  · funext ref
    cases found : cached cache (objectKey (.record ref)) with
    | none => rfl
    | some item =>
      have space : item.key.space = .record := by
        have same := List.find?_some found
        rw [eq_of_beq same]
        rfl
      have own := ownRecord_decode ref.kind item.bytes
      simp only [Option.map_some, bind, Option.bind_some, visited_eq, space]
      refine Eq.trans ?_ own.symm
      cases ownRecord item.bytes <;> rfl

/-- A visited object's place in the live set = `liveNewOf`'s, whatever it was decoded with. -/
theorem liveNew_eq (texts : Texts) (data : CandidateData) (item : CacheEntry) :
    (visited texts none item).liveNew data = match data.observe item.key with
      | .bytes bytes => liveNewOf item.key bytes
      | _ => none := by
  rw [visited_eq]
  unfold Visited.liveNew
  dsimp only
  cases data.observe item.key with
  | bytes bytes =>
    obtain ⟨⟨space, digest⟩, stored, shade⟩ := item
    simp only [FvapiProof.Store.Texts.shareRef_eq, FvapiProof.Store.Texts.map_shareRef]
    cases space with
    | blob => rfl
    | record =>
      dsimp only
      cases own : ownRecord stored with
      | none => rfl
      | some record =>
        obtain ⟨kind, payload⟩ := record
        dsimp only
        split
        · rename_i same
          subst same
          unfold ownRecord at own
          unfold liveNewOf
          dsimp only
          cases decoded : Fvapi.Json.decode bytes with
          | error error => rw [decoded] at own; cases own
          | ok envelope =>
            rw [decoded] at own
            dsimp only at own ⊢
            split at own
            case isFalse => cases own
            cases named : kindOfName (textAt envelope "kind") with
            | none => rw [named] at own; cases own
            | some found =>
              rw [named] at own
              dsimp only at own
              cases read : decodePayload found envelope with
              | error error => rw [read] at own; cases own
              | ok value =>
                rw [read] at own
                cases own
                rw [decodePayload_field read]
                rfl
        · rfl
  | _ => rfl

theorem live_eq (texts : Texts) (cache : ReadCache) (data : CandidateData) (root : AnyRecordRef) :
    LiveSet.advance {} ((cache.map (visited texts none)).filterMap (Visited.liveNew data))
        (some (objectKey (.record root))) none = LiveSet.ofCache cache data root := by
  unfold LiveSet.ofCache
  rw [List.filterMap_map]
  congr 2
  funext item
  exact liveNew_eq texts data item

/-! ### Lists by key -/

theorem groupsOf_at {α : Type} (key : α → GenKey) (items : Hist α) (at_ : GenKey) :
    (groupsOf key items).at at_ = items.toList.filter fun item => key item == at_ := by
  have general : ∀ (xs : List α) (groups : Groups α),
      (xs.foldl (fun groups item =>
          let key := key item
          groups.insert key (item :: Groups.at groups key)) groups).at at_ =
        (xs.filter fun item => key item == at_).reverse ++ groups.at at_ := by
    intro xs
    induction xs with
    | nil => intro groups; rfl
    | cons x rest ih =>
      intro groups
      rw [List.foldl_cons, ih]
      by_cases same : key x = at_
      · subst same
        simp [Groups.at]
      · have other : genCompare (key x) at_ ≠ .eq := fun h => same (genCompare_eq.mp h)
        have unequal : (key x == at_) = false := by simp [same]
        simp only [Groups.at, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, other,
          ↓reduceIte, List.filter_cons, unequal]
        rfl
  unfold groupsOf
  rw [general]
  simp [Groups.at, Hist.toList, List.filter_reverse]

theorem any_at {α : Type} (key : α → GenKey) (items : Hist α) (at_ : GenKey) (p : α → Bool)
    (only : ∀ x, p x = true → key x = at_) :
    ((groupsOf key items).at at_).any p = items.any p := by
  rw [groupsOf_at, FvapiProof.Store.Hist.any_eq, List.any_filter]
  congr 1
  funext x
  cases holds : p x with
  | false => simp
  | true => simp [only x holds]

theorem all_at {α : Type} (key : α → GenKey) (items : Hist α) (at_ : GenKey) (p : α → Bool) :
    ((groupsOf key items).at at_).all p = true ↔
      ∀ x ∈ items.toList, key x = at_ → p x = true := by
  rw [groupsOf_at, List.all_eq_true]
  simp only [List.mem_filter, beq_iff_eq]
  exact ⟨fun h x member same => h x ⟨member, same⟩, fun h x both => h x both.1 both.2⟩

/-! ### Stream positions -/

theorem array_at {α : Type} (items : Hist α) (index : Nat) :
    (items.drop 0).toArray[index]? = items[index]? := by
  simp

theorem introduced_eq (state : State) (ref : LogicalRef) :
    (StateKeys.of state).introduced ref = introducedGeneration state ref :=
  genExact_ofState state ref

theorem generation_eq (state : State) :
    (StateKeys.of state).generation = expectedStreamGeneration state := by
  funext stream position
  have idx := expectedStreamGenerationIdx_eq (genExact_ofState state) (rowExact_ofState state)
    (extends_refl state) stream position
  have by_ := congrFun (congrFun (FvapiProof.Store.A3Positions.expectedStreamGenerationBy_eq
    (gens := GenIndex.ofState state) (rowExact_ofState state) (List.prefix_refl _)
    (FvapiProof.Store.A3Positions.positionsExact_ofState state)) stream) position
  have intro_ : ∀ ref, introducedGenerationIdx (GenIndex.ofState state) state state ref =
      introducedGeneration state ref :=
    introducedGenerationIdx_eq (genExact_ofState state) (List.prefix_refl _)
  unfold StateKeys.generation
  by_cases zero : position = 0
  · simp [zero, expectedStreamGeneration]
  simp only [zero, ↓reduceIte, introduced_eq]
  cases stream with
  | attempts caller id =>
    rw [← idx, ← by_]
    simp only [expectedStreamGenerationBy, zero, ↓reduceIte, intro_]
    rfl
  | _ => simp only [expectedStreamGeneration, zero, ↓reduceIte, StateKeys.of, array_at]

/-! ### The checks over the whole state -/

theorem items_eq (state : State) (world : World) (head : Value) (stream : Stream) :
    historyItemsBy (StateKeys.of state).generation world head stream =
      historyItems? state world head stream := by
  rw [generation_eq]
  exact FvapiProof.Store.N6Chain.historyItemsBy_frozen state world head stream

theorem meaning_eq (state : State) (address : AddressMap) (world : World) (logical : LogicalRef) :
    (StateKeys.of state).meaning state.founder address world logical =
      logicalMeaning state address world logical := by
  unfold StateKeys.meaning logicalMeaning
  dsimp only
  cases found : world.records (address logical) with
  | none => rfl
  | some payload =>
    unfold meaning
    simp only [found, and_self, not_true_eq_false, ↓reduceIte]
    cases logical with
    | entry identity =>
      refine congrArg (_ && ·) (any_at _ state.entries _ _ ?_)
      intro entry holds
      simp only [decide_eq_true_eq] at holds
      rw [holds.1]
    | origin caller id =>
      refine congrArg (_ && ·) (any_at _ state.origins _ _ ?_)
      intro origin holds
      simp only [decide_eq_true_eq] at holds
      rw [holds.1, holds.2.1]
    | row caller id revision =>
      simp only [items_eq]
      refine congrArg (_ && ·) (any_at _ state.revisions _ _ ?_)
      intro row holds
      simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
      rw [holds.1.1, holds.1.2.1, holds.1.2.2.1]
    | audit ordinal =>
      refine congrArg (_ && ·) (any_at _ state.audits _ _ ?_)
      intro audit holds
      simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
      rw [holds.1]
    | answer caller id =>
      refine congrArg (_ && ·) (any_at _ state.answers _ _ ?_)
      intro answer holds
      simp only [decide_eq_true_eq] at holds
      rw [holds.1, holds.2.1]
    | admission identity =>
      refine congrArg (_ && ·) (any_at _ state.admissions _ _ ?_)
      intro item holds
      simp only [decide_eq_true_eq] at holds
      rw [holds.1]
    | delivery operation =>
      refine congrArg (_ && ·) (any_at _ state.deliveries _ _ ?_)
      intro item holds
      simp only [decide_eq_true_eq] at holds
      rw [holds.1]
    | descriptor original =>
      refine congrArg (· && _) (decide_eq_decide.mpr (and_congr_right fun same => ?_))
      show _ ∈ (groupsOf _ state.descriptors).at _ ↔ _
      rw [groupsOf_at, List.mem_filter, FvapiProof.Store.Hist.mem_iff, same]
      simp

theorem entry_at (state : State) (identity : EntryId) :
    ((StateKeys.of state).entries.at (genKey (.entry identity))).head? =
      entryAt state identity := by
  show ((groupsOf _ state.entries).at _).head? = _
  rw [groupsOf_at, List.head?_filter, entryAt, FvapiProof.Store.Hist.find?_eq]
  congr 1
  funext entry
  by_cases same : entry.identity = identity
  · simp [same]
  · have other : genKey (.entry entry.identity) ≠ genKey (.entry identity) := fun h =>
      same (LogicalRef.entry.inj (genKey_inj h))
    rw [beq_eq_false_iff_ne.mpr other, beq_eq_false_iff_ne.mpr same]

theorem deliveriesExact_eq (state : State) (address : AddressMap) :
    (StateKeys.of state).deliveriesExact state address = deliveryEventsExact state address := by
  have entries : (fun identity =>
      ((StateKeys.of state).entries.at (genKey (.entry identity))).head?) = entryAt state :=
    funext (entry_at state)
  rw [Bool.eq_iff_iff]
  unfold StateKeys.deliveriesExact deliveryEventsExact
  rw [entries]
  rw [FvapiProof.Store.Hist.all_eq, FvapiProof.Store.Hist.all_eq, List.all_eq_true,
    List.all_eq_true]
  refine forall_congr' fun event => imp_congr_right fun _ => ?_
  rw [List.all_eq_true, FvapiProof.Store.Hist.all_eq, List.all_eq_true]
  constructor
  · intro keyed delivery member
    by_cases inside : LogicalRef.delivery delivery.1 ∈ event.roots
    · have each := (all_at _ state.deliveries _ _).mp (keyed _ inside) delivery member rfl
      rw [Bool.and_eq_true, List.all_eq_true] at each
      obtain ⟨named, each⟩ := each
      simp only [inside, ↓reduceIte, Bool.and_eq_true, FvapiProof.Store.Hist.all_eq,
        List.all_eq_true]
      refine ⟨⟨named, fun audit audited => ?_⟩, fun answer answered => ?_⟩
      · by_cases rooted : LogicalRef.audit audit.ordinal ∈ event.roots
        · simp only [rooted, ↓reduceIte]
          exact (all_at _ state.audits _ _).mp (each _ rooted) audit audited rfl
        · simp only [rooted, ↓reduceIte]
      · by_cases rooted : LogicalRef.answer answer.caller answer.id ∈ event.roots
        · simp only [rooted, ↓reduceIte]
          exact (all_at _ state.answers _ _).mp (each _ rooted) answer answered rfl
        · simp only [rooted, ↓reduceIte]
    · simp only [inside, ↓reduceIte]
  · intro scanned root rooted
    cases root with
    | delivery operation =>
      refine (all_at _ state.deliveries _ _).mpr fun delivery member same => ?_
      have named : delivery.1 = operation := LogicalRef.delivery.inj (genKey_inj same)
      have found := scanned delivery member
      rw [named] at found
      simp only [rooted, ↓reduceIte, Bool.and_eq_true, FvapiProof.Store.Hist.all_eq,
        List.all_eq_true] at found
      rw [Bool.and_eq_true, List.all_eq_true]
      refine ⟨found.1.1, ?_⟩
      intro other inside
      cases other with
      | audit ordinal =>
        refine (all_at _ state.audits _ _).mpr fun audit audited at_ => ?_
        have ordinals : audit.ordinal = ordinal := LogicalRef.audit.inj (genKey_inj at_)
        have checked := found.1.2 audit audited
        rw [ordinals] at checked
        simp only [inside, ↓reduceIte] at checked
        rw [ordinals]
        exact checked
      | answer caller id =>
        refine (all_at _ state.answers _ _).mpr fun answer answered at_ => ?_
        obtain ⟨callers, ids⟩ := LogicalRef.answer.inj (genKey_inj at_)
        have checked := found.2 answer answered
        rw [callers, ids] at checked
        simp only [inside, ↓reduceIte] at checked
        exact checked
      | _ => rfl
    | _ => rfl

theorem binding_eq (state : State) (world : World) (payload : Value) :
    (StateKeys.of state).deliveryBinding world payload = deliveryBinding state world payload := by
  unfold StateKeys.deliveryBinding deliveryBinding
  dsimp only
  cases key : entryKeyOf? (field payload "entry") with
  | none =>
    refine (Eq.symm ?_ : false = _)
    rw [FvapiProof.Store.Hist.any_eq, List.any_eq_false]
    intro entry _ holds
    simp only [receiptBinds, Bool.and_eq_true, decide_eq_true_eq] at holds
    rw [← holds.1.1, FvapiProof.Store.A1Bind.entryKeyOf?_entryValue] at key
    cases key
  | some at_ =>
    obtain ⟨id, revision⟩ := at_
    refine any_at _ state.entries _ _ fun entry holds => ?_
    simp only [receiptBinds, Bool.and_eq_true, decide_eq_true_eq] at holds
    rw [← holds.1.1, FvapiProof.Store.A1Bind.entryKeyOf?_entryValue] at key
    simp only [Option.some.injEq, Prod.mk.injEq] at key
    rw [← key.1, ← key.2]

theorem cross_eq (hash : Hash) (state : State) (world : World) (kind : Kind) (payload : Value) :
    (StateKeys.of state).cross hash state world kind payload =
      crossRecord hash state world kind payload := by
  cases kind with
  | deliveryReceipt =>
    simp only [StateKeys.cross, crossRecord, binding_eq]
  | _ =>
    simp only [StateKeys.cross, generation_eq]
    exact FvapiProof.Store.N6Chain.crossRecordBy_frozen hash state world _ payload

theorem ownRecord_eq (bytes : Bytes) : ownRecord bytes =
    match Fvapi.Json.decode bytes with
    | .error _ => none
    | .ok envelope => (kindOfName (textAt envelope "kind")).bind fun kind =>
        match decodeRecord kind bytes with
        | .error _ => none
        | .ok payload => some (kind, payload) := by
  unfold ownRecord decodeRecord
  cases Fvapi.Json.decode bytes with
  | error error => rfl
  | ok envelope =>
    dsimp only
    cases kindOfName (textAt envelope "kind") with
    | none => split <;> rfl
    | some kind =>
      by_cases generic : GenericValue bytes envelope
      · simp only [generic, ↓reduceIte, Option.bind_some]
        cases decodePayload kind envelope <;> rfl
      · simp only [generic, ↓reduceIte, Option.bind_some]

theorem recordValid_eq (texts : Texts) (hash : Hash) (state : State) (world : World)
    (item : CacheEntry) :
    (StateKeys.of state).recordValid hash state world (visited texts none item) =
      (recordCrossValid hash state world item &&
        structuralCallerMatches world state.founder item) := by
  rw [visited_eq]
  unfold StateKeys.recordValid recordCrossValid structuralCallerMatches
  dsimp only
  cases item.key.space with
  | blob => rfl
  | record =>
    dsimp only
    rw [ownRecord_eq]
    cases Fvapi.Json.decode item.bytes with
    | error error => rfl
    | ok envelope =>
      dsimp only
      cases kindOfName (textAt envelope "kind") with
      | none => rfl
      | some kind =>
        dsimp only [Option.bind_some]
        cases decodeRecord kind item.bytes with
        | error error => rfl
        | ok payload =>
          dsimp only
          rw [cross_eq]
          cases structuralKind kind <;> rfl

theorem records_valid (texts : Texts) (hash : Hash) (state : State) (world : World)
    (cache : ReadCache) :
    (cache.map (visited texts none)).all ((StateKeys.of state).recordValid hash state world) =
      (cache.all (recordCrossValid hash state world) &&
        cache.all (structuralCallerMatches world state.founder)) := by
  rw [List.all_map, Bool.eq_iff_iff]
  simp only [Function.comp, recordValid_eq, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun h => ⟨fun x m => (h x m).1, fun x m => (h x m).2⟩, fun h x m => ⟨h.1 x m, h.2 x m⟩⟩

/-! ### A checkpoint's covered prefix -/

theorem set_contains (roots : List LogicalRef) (ref : LogicalRef) :
    (roots.foldl (fun (set : KeySet) root => set.insert (genKey root)) {}).contains (genKey ref) =
      roots.contains ref := by
  have general : ∀ (roots : List LogicalRef) (set : KeySet),
      (roots.foldl (fun (set : KeySet) root => set.insert (genKey root)) set).contains
          (genKey ref) = (set.contains (genKey ref) || roots.contains ref) := by
    intro roots
    induction roots with
    | nil => intro set; simp
    | cons root rest ih =>
      intro set
      rw [List.foldl_cons, ih, Std.TreeSet.contains_insert]
      by_cases same : root = ref
      · subst same
        simp
      · have other : genCompare (genKey root) (genKey ref) ≠ .eq := fun h =>
          same (genKey_inj (genCompare_eq.mp h))
        have unequal : (ref == root) = false := beq_eq_false_iff_ne.mpr fun h => same h.symm
        rw [List.contains_cons, unequal, beq_eq_false_iff_ne.mpr other, Bool.false_or,
          Bool.false_or]
  rw [general]
  simp

theorem restrictKeyed_eq (state : State) (covered : Nat) :
    restrictKeyed state covered = restrict state covered := by
  simp only [restrictKeyed, restrict, set_contains]

theorem coveredChunks_eq (kind : IndexKind) (state : State) (covered : Nat)
    (blocks : List Block) :
    coveredChunks kind state covered blocks = IndexChunks.ofStartup kind state covered blocks := by
  unfold coveredChunks IndexChunks.ofStartup
  simp only [restrictKeyed_eq]

end FvapiProof.Store.OpeningKeys
