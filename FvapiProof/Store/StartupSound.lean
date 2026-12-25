import FvapiProof.Store.StartupVisit
import FvapiProof.Store.StartupReplay
import FvapiProof.Store.StartupIdentity

open private Fvapi.Store.Startup.reconstruct Fvapi.Store.Startup.historyValues
  Fvapi.Store.Startup.retainCache Fvapi.Store.Startup.replayGroups Fvapi.Store.Startup.history
  Fvapi.Store.Startup.view Fvapi.Store.Startup.graph Fvapi.Store.Startup.required
  from Fvapi.Store.Startup

/-! S1 (soundness side of ReconstructionExact): every check `reconstruct` passed, read off its
success, then each converted to its reviewed `Representation` conjunct. -/
namespace FvapiProof.Store.StartupSound

open Fvapi.Store Fvapi.Json

abbrev genesisOf (generation : Value) : State := {
  store := textAt generation "store_id"
  founder := textAt generation "caller_id"
  generation := 0
  counters := {} }

/-- Every check `reconstruct` passed. -/
structure ReconstructOk (hash : Hash) (limits : Limits) (generation : Value) (cache : ReadCache)
    (sealed : SealedRoot) : Prop where
  limitsValid : limits.Valid
  replay : ∃ values initial,
    Fvapi.Store.Startup.historyValues (cacheWorld cache) (field generation "authority")
      .authority = .ok values ∧
    Fvapi.Store.Startup.retainCache hash cache = .ok initial ∧
    Fvapi.Store.Startup.replayGroups (cacheWorld cache) values.length (genesisOf generation)
      initial values = .ok (sealed.state, sealed.data)
  counters : sealed.state.generation = numberAt generation "number" ∧
    sealed.state.counters.operation = numberAt generation "last_operation" ∧
    sealed.state.counters.request = numberAt generation "last_request" ∧
    sealed.state.counters.answer = numberAt generation "last_answer" ∧
    sealed.state.counters.change = numberAt generation "last_change_seq" ∧
    sealed.state.counters.catalog = numberAt generation "catalog_revision"
  committed : generationGroups (sealed.state.authority.map Event.generation) =
    List.range' 1 sealed.state.generation
  delivery : deliveryEventsExact sealed.state sealed.data.address = true
  meaning : (sealed.state.authority.flatMap Event.roots).all
    (logicalMeaning sealed.state sealed.data.address (cacheWorld cache)) = true
  cross : cache.all (recordCrossValid hash sealed.state (cacheWorld cache)) = true
  callers : cache.all (structuralCallerMatches (cacheWorld cache) sealed.state.founder) = true
  authority : ∃ head, Fvapi.Store.Startup.history sealed.state (cacheWorld cache)
    (field generation "authority") .authority
    (sealed.state.authority.map (eventValue sealed.data.address)) = .ok head
  requests : ∃ head, Fvapi.Store.Startup.history sealed.state (cacheWorld cache)
    (field generation "requests") .requests
    (sealed.state.audits.map fun audit =>
      refValue (sealed.data.address (.audit audit.ordinal))) = .ok head
  answers : ∃ head, Fvapi.Store.Startup.history sealed.state (cacheWorld cache)
    (field generation "answers") .answers
    (sealed.state.answers.map fun answer =>
      refValue (sealed.data.address (.answer answer.caller answer.id))) = .ok head
  changes : ∃ head, Fvapi.Store.Startup.history sealed.state (cacheWorld cache)
    (field generation "changes") .changes
    (sealed.state.revisions.map fun row =>
      refValue (sealed.data.address (.row row.caller row.id row.revision))) = .ok head
  views : ∀ kind ∈ indexKinds, ∃ view, Fvapi.Store.Startup.view limits sealed.state sealed.data
    (cacheWorld cache) kind (field (field generation "views") (indexName kind)) = .ok view

theorem bind_ok {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {b : β} :
    (e >>= f) = .ok b ↔ ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e <;> simp [bind, Except.bind]

theorem forIn_each {α β ε : Type} (P : α → Prop) (f : α → β → Except ε (ForInStep β))
    (step : ∀ x acc out, f x acc = .ok out → P x ∧ ∃ next, out = .yield next) :
    ∀ (xs : List α) (init out : β), forIn xs init f = .ok out → ∀ x ∈ xs, P x
  | [], _, _, _ => by simp
  | x :: rest, init, out, ran => by
    rw [List.forIn_cons] at ran
    cases hx : f x init with
    | error e => simp [hx, bind, Except.bind] at ran
    | ok stepped =>
      obtain ⟨px, next, rfl⟩ := step x init stepped hx
      simp only [hx, bind, Except.bind] at ran
      intro y member
      rcases List.mem_cons.mp member with same | inner
      · subst same
        exact px
      · exact forIn_each P f step rest next out ran y inner

/-- A do-notation guard `if c then graph` before the rest `k` (a join point). -/
theorem guard_ok {β : Type} {c : Prop} [Decidable c] {k : PUnit → Except ReadError β} {b : β}
    (h : (have jp := k; if c then Fvapi.Store.Startup.graph >>= jp else jp ()) = .ok b) :
    ¬c ∧ k () = .ok b := by
  by_cases yes : c
  · simp only [yes, reduceIte] at h
    obtain ⟨_, bad, _⟩ := bind_ok.mp h
    simp [Fvapi.Store.Startup.graph] at bad
  · simp only [yes, reduceIte] at h
    exact ⟨yes, h⟩

theorem reconstruct_ok {hash : Hash} {limits : Limits} {current generation : Value}
    {root : AnyRecordRef} {cache : ReadCache} {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache selected =
      .ok sealed) :
    ReconstructOk hash limits generation cache sealed := by
  unfold Fvapi.Store.Startup.reconstruct at accepted
  obtain ⟨limitsValid, accepted⟩ := guard_ok accepted
  obtain ⟨values, valuesAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨initial, initialAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨⟨working, data⟩, replayed, accepted⟩ := bind_ok.mp accepted
  obtain ⟨countersOk, accepted⟩ := guard_ok accepted
  obtain ⟨committed, accepted⟩ := guard_ok accepted
  obtain ⟨delivery, accepted⟩ := guard_ok accepted
  obtain ⟨meaning, accepted⟩ := guard_ok accepted
  obtain ⟨cross, accepted⟩ := guard_ok accepted
  obtain ⟨callers, accepted⟩ := guard_ok accepted
  obtain ⟨authority, authorityAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨requests, requestsAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨answers, answersAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨changes, changesAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨views, viewsAt, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  refine ⟨Classical.not_not.mp limitsValid, ⟨values, initial, valuesAt, initialAt, replayed⟩,
    Classical.not_not.mp countersOk, Classical.not_not.mp committed,
    Classical.not_not.mp delivery, Classical.not_not.mp meaning, Classical.not_not.mp cross,
    Classical.not_not.mp callers, ⟨_, authorityAt⟩, ⟨_, requestsAt⟩, ⟨_, answersAt⟩,
    ⟨_, changesAt⟩, ?_⟩
  refine forIn_each _ _ ?_ _ _ _ viewsAt
  intro kind acc out stepped
  obtain ⟨view, viewAt, stepped⟩ := bind_ok.mp stepped
  simp only [pure, Except.pure, Except.ok.injEq] at stepped
  exact ⟨⟨view, viewAt⟩, _, stepped.symm⟩


theorem from_to_logical (logical : Fvapi.Store.LogicalRef) :
    FvapiSpec.StoreModel.fromLogicalRef (FvapiSpec.StoreModel.toLogicalRef logical) = logical := by
  cases logical with
  | descriptor ref =>
    obtain ⟨kind, digest, bytes⟩ := ref
    cases kind <;> rfl
  | _ => rfl

/-- The reviewed address map of a production binding map. -/
def modelAddress (production : Fvapi.Store.AddressMap) : FvapiSpec.Store.AddressMap :=
  fun logical => FvapiSpec.Store.Formats.Convert.record
    (production (FvapiSpec.StoreModel.fromLogicalRef logical))

theorem model_mapping (production : Fvapi.Store.AddressMap) (logical : Fvapi.Store.LogicalRef) :
    modelAddress production (FvapiSpec.StoreModel.toLogicalRef logical) =
      FvapiSpec.Store.Formats.Convert.record (production logical) := by
  simp only [modelAddress, from_to_logical]

open FvapiSpec.Store.Formats in
/-- Replay from the generation's genesis reaches the sealed state through the reviewed relation. -/
theorem replay_reviewed {hash : Hash} {limits : Limits} {generation : Value} {cache : ReadCache}
    {sealed : SealedRoot} (ok : ReconstructOk hash limits generation cache sealed)
    (identity : FvapiSpec.Store.Hex 32 (FvapiSpec.Store.textAt generation "store_id") ∧
      FvapiSpec.Store.ScalarDenotes .token
        (.str (FvapiSpec.Store.textAt generation "caller_id"))) :
    FvapiSpec.Store.ReplayFrom (FvapiSpec.StoreModel.toState (genesisOf generation))
      (FvapiSpec.StoreModel.toState sealed.state).authority
      (FvapiSpec.StoreModel.toState sealed.state) ∧
    (FvapiSpec.StoreModel.toState sealed.state).Valid := by
  obtain ⟨values, initial, _, _, replayed⟩ := ok.replay
  have genesisValid : (FvapiSpec.StoreModel.toState (genesisOf generation)).Valid :=
    FvapiProof.Store.Model.Authority.genesisValid _ _
      (by simpa only [FvapiProof.Store.Formats.text_equal] using identity.1)
      (by simpa only [FvapiProof.Store.Formats.text_equal] using identity.2)
  obtain ⟨events, authority, replay, valid⟩ := FvapiProof.Store.StartupReplay.replayGroups_sound
    (cacheWorld cache) values.length values _ _ initial sealed.data genesisValid replayed
  have empty : (FvapiSpec.StoreModel.toState (genesisOf generation)).authority = [] := rfl
  rw [empty, List.nil_append] at authority
  rw [authority]
  exact ⟨replay, valid⟩


theorem history_items_of_ok {state : State} {world : World} {head : Value} {stream : Stream}
    {items : List Value} {selected : Head}
    (ran : Fvapi.Store.Startup.history state world head stream items = .ok selected) :
    historyItems? state world head stream = some items := by
  unfold Fvapi.Store.Startup.history at ran
  cases found : historyHead? state world head stream with
  | none =>
    simp [found, Fvapi.Store.Startup.required, Fvapi.Store.Startup.graph, bind, Except.bind] at ran
  | some chosen =>
    simp only [found, Fvapi.Store.Startup.required, bind, Except.bind] at ran
    split at ran
    · rename_i same
      simp [historyItems?, found, same]
    · simp [Fvapi.Store.Startup.graph] at ran

open FvapiSpec.Store.Formats in
/-- S1 core: `reconstruct`'s passed checks are the reviewed `Representation` of its state over the
startup cache world (the view conjunct is supplied separately). -/
theorem reconstruct_representation (hash : FvapiSpec.Store.Hash)
    (limits : FvapiSpec.Store.Limits) (observed : FvapiSpec.Store.ObjectObservations)
    (generation : Value) (root : FvapiSpec.Store.RecordRef .generation)
    (cache : FvapiSpec.Store.ReadCache) (reads : List FvapiSpec.Store.ObjectKey)
    (sealed : SealedRoot)
    (visited : FvapiSpec.Store.Visit hash observed [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads)
    (ok : ReconstructOk (Convert.hashBack hash) (FvapiSpec.StoreModel.fromLimits limits) generation
      (Convert.cacheBack cache) sealed)
    (views : ∀ kind ∈ FvapiSpec.Store.indexKinds, FvapiSpec.Store.ViewRepresentation limits
      (FvapiSpec.StoreModel.toState sealed.state) (modelAddress sealed.data.address)
      (Convert.world (cacheWorld (Convert.cacheBack cache))) kind
      (FvapiSpec.Store.field (FvapiSpec.Store.field generation "views")
        (FvapiSpec.Store.indexName kind))) :
    FvapiSpec.Store.Representation hash limits (FvapiSpec.StoreModel.toState sealed.state)
      (modelAddress sealed.data.address) (Convert.world (cacheWorld (Convert.cacheBack cache)))
      root := by
  have payloadAt := FvapiProof.Store.Startup.visited_record_payload hash observed root.erase cache
    generation reads visited
  have locals := FvapiProof.Store.Formats.cache_world_payload_valid (Convert.cacheBack cache)
  have generationAdmissible : FvapiSpec.Store.PayloadAdmissible .generation generation := by
    have production := locals _ generation payloadAt
    have spec := (FvapiProof.Store.Formats.payload_admissible _ generation).mp production
    have kindAt : Convert.kind (Convert.recordBack root.erase).kind = .generation := by
      simp only [Convert.recordBack, FvapiProof.Store.Formats.kind_roundtrip_spec]
      rfl
    rwa [kindAt] at spec
  have identity := FvapiProof.Store.StartupIdentity.generation_identity generation
    generationAdmissible
  obtain ⟨replay, valid⟩ := replay_reviewed ok identity
  obtain ⟨storeSame, founderSame⟩ := FvapiProof.Store.StartupIdentity.replay_identity replay
  have replayVisit := FvapiProof.Store.StartupVisit.startup_cache_replay hash observed
    (.record root.erase) cache _ reads visited
  have accepted : (Fvapi.Store.visitList (Convert.hashBack hash)
      (cacheSource (Convert.cacheBack cache)) [] [Convert.objectBack (.record root.erase)]).1 =
      .ok (Convert.cacheBack cache) := by
    rw [replayVisit]
  have mapping := model_mapping sealed.data.address
  have storeHex : FvapiSpec.Store.Hex 32 (textAt generation "store_id") := by
    simpa only [FvapiProof.Store.Formats.text_equal] using identity.1
  have founderToken : FvapiSpec.Store.ScalarDenotes .token
      (.str (textAt generation "caller_id")) := by
    simpa only [FvapiProof.Store.Formats.text_equal] using identity.2
  have historyAt : ∀ {head : Value} {stream : Stream} {items : List Value},
      (∃ selected, Fvapi.Store.Startup.history sealed.state (cacheWorld (Convert.cacheBack cache))
        head stream items = .ok selected) →
      FvapiSpec.Store.HistoryAt (FvapiSpec.StoreModel.toState sealed.state)
        (Convert.world (cacheWorld (Convert.cacheBack cache))) head
        (FvapiSpec.StoreModel.toStream stream) items := by
    intro head stream items ⟨_, ran⟩
    exact FvapiProof.Store.Formats.history_items_sound _ _ _ _ _ (history_items_of_ok ran)
  unfold FvapiSpec.Store.Representation
  refine ⟨ok.limitsValid, ⟨valid, ?_⟩, ⟨_, ⟨?_, ?_, ?_⟩, replay⟩,
    (FvapiProof.Store.Formats.delivery_events_exact sealed.state sealed.data.address _
      mapping).mp ok.delivery, ?_, ?_, ?_, generation, payloadAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, views⟩
  · have groups := ok.committed
    simpa only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq,
        FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def,
      FvapiSpec.StoreModel.toEvent, FvapiSpec.Store.generationGroups, Fvapi.Store.generationGroups]
      using groups
  · rw [storeSame]
    exact storeHex
  · rw [storeSame]
    rfl
  · exact founderToken
  · simpa only [FvapiProof.Store.Formats.hash_roundtrip_spec, List.map_cons, List.map_nil,
      FvapiProof.Store.Formats.object_roundtrip_spec] using
      FvapiProof.Store.Formats.cached_success_closure (Convert.hashBack hash)
        (Convert.cacheBack cache) _ _ accepted
  · intro logical member
    simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq, List.mem_flatMap,
      List.mem_map] at member
    obtain ⟨_, ⟨event, eventIn, rfl⟩, rootIn⟩ := member
    simp only [FvapiSpec.StoreModel.toEvent, List.mem_map] at rootIn
    obtain ⟨production, productionIn, rfl⟩ := rootIn
    have checked := List.all_eq_true.mp ok.meaning production
      (by
        rw [FvapiProof.Store.Hist.flatMap_eq]
        exact List.mem_flatMap.mpr ⟨event, eventIn, productionIn⟩)
    unfold logicalMeaning at checked
    cases found : (cacheWorld (Convert.cacheBack cache)).records
        (sealed.data.address production) with
    | none => simp [found] at checked
    | some payload =>
      simp only [found] at checked
      refine ⟨payload, ?_⟩
      rw [mapping]
      exact (FvapiProof.Store.Formats.meaning_exact sealed.state _ locals sealed.data.address _
        mapping production _ payload (locals _ _ found)).mp checked
  · have crossAll := (FvapiProof.Store.Formats.selected_cross_records (Convert.hashBack hash)
      sealed.state (Convert.cacheBack cache) _ _ accepted).mp ok.cross
    simpa only [FvapiProof.Store.Formats.hash_roundtrip_spec, List.map_cons, List.map_nil,
      FvapiProof.Store.Formats.object_roundtrip_spec] using crossAll
  · have callersAll := (FvapiProof.Store.Formats.selected_structural_callers
      (Convert.hashBack hash) (Convert.cacheBack cache) sealed.state.founder _ _ accepted).mp
      ok.callers
    simp only [FvapiSpec.Store.StructuralCallerExact, List.map_cons, List.map_nil,
      FvapiProof.Store.Formats.object_roundtrip_spec] at callersAll
    intro reference reach structural payload found
    rw [callersAll reference reach structural payload found, FvapiProof.Store.Formats.text_equal]
    exact founderSame
  · rw [FvapiProof.Store.Formats.text_equal]
    exact founderSame.symm
  · rw [FvapiProof.Store.Formats.text_equal]
    exact storeSame.symm
  · rw [FvapiProof.Store.Formats.number_equal]
    exact ok.counters.1.symm
  · rw [FvapiProof.Store.Formats.number_equal]
    exact ok.counters.2.1.symm
  · rw [FvapiProof.Store.Formats.number_equal]
    exact ok.counters.2.2.1.symm
  · rw [FvapiProof.Store.Formats.number_equal]
    exact ok.counters.2.2.2.1.symm
  · rw [FvapiProof.Store.Formats.number_equal]
    exact ok.counters.2.2.2.2.1.symm
  · rw [FvapiProof.Store.Formats.number_equal]
    exact ok.counters.2.2.2.2.2.symm
  · have items : (FvapiSpec.StoreModel.toState sealed.state).authority.map
        (FvapiSpec.Store.eventValue (modelAddress sealed.data.address)) =
        sealed.state.authority.map (eventValue sealed.data.address) := by
      simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq,
        FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def,
        FvapiProof.Store.Formats.event_value_exact _ _ mapping]
    rw [items, FvapiProof.Store.Formats.field_equal]
    exact historyAt ok.authority
  · have items : (FvapiSpec.StoreModel.toState sealed.state).audits.map
        (fun audit => FvapiSpec.Store.refValue
          (modelAddress sealed.data.address (.audit audit.ordinal))) =
        sealed.state.audits.map (fun audit =>
          refValue (sealed.data.address (.audit audit.ordinal))) := by
      have at_audit : ∀ ordinal, modelAddress sealed.data.address (.audit ordinal) =
          Convert.record (sealed.data.address (.audit ordinal)) :=
        fun ordinal => mapping (.audit ordinal)
      simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq,
        FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def, at_audit,
        FvapiProof.Store.Formats.ref_value_exact]
      rfl
    rw [items, FvapiProof.Store.Formats.field_equal]
    exact historyAt ok.requests
  · have items : (FvapiSpec.StoreModel.toState sealed.state).answers.map
        (fun answer => FvapiSpec.Store.refValue
          (modelAddress sealed.data.address (.answer answer.caller answer.id))) =
        sealed.state.answers.map (fun answer =>
          refValue (sealed.data.address (.answer answer.caller answer.id))) := by
      have at_answer : ∀ caller id, modelAddress sealed.data.address (.answer caller id) =
          Convert.record (sealed.data.address (.answer caller id)) :=
        fun caller id => mapping (.answer caller id)
      simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq,
        FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def, at_answer,
        FvapiProof.Store.Formats.ref_value_exact]
      rfl
    rw [items, FvapiProof.Store.Formats.field_equal]
    exact historyAt ok.answers
  · have items : (FvapiSpec.StoreModel.toState sealed.state).revisions.map
        (fun row => FvapiSpec.Store.refValue
          (modelAddress sealed.data.address (.row row.caller row.id row.revision))) =
        sealed.state.revisions.map (fun row =>
          refValue (sealed.data.address (.row row.caller row.id row.revision))) := by
      have at_row : ∀ caller id revision,
          modelAddress sealed.data.address (.row caller id revision) =
            Convert.record (sealed.data.address (.row caller id revision)) :=
        fun caller id revision => mapping (.row caller id revision)
      simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq,
        FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def, at_row,
        FvapiProof.Store.Formats.ref_value_exact]
      rfl
    rw [items, FvapiProof.Store.Formats.field_equal]
    exact historyAt ok.changes

#print axioms reconstruct_representation

end FvapiProof.Store.StartupSound
