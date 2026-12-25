import FvapiProof.Store.StartupGroups
import FvapiProof.Store.StartupCongruence
import FvapiProof.Store.StartupViewsComplete
import FvapiProof.Store.StartupPostRead

open private Fvapi.Store.Startup.reconstruct Fvapi.Store.Startup.historyValues
  Fvapi.Store.Startup.retainCache Fvapi.Store.Startup.replayGroups Fvapi.Store.Startup.history
  Fvapi.Store.Startup.view Fvapi.Store.Startup.graph Fvapi.Store.Startup.required
  from Fvapi.Store.Startup

/-! S3 completeness, assembly: a PostReadValid state is the state startup reconstructs. -/
namespace FvapiProof.Store.StartupExact

open FvapiSpec.StoreModel
open FvapiSpec.Store.Formats
open FvapiProof.Store.StartupStep
open FvapiProof.Store.StartupBind (Bound SamePhysical)

/-- The production binding map that a reviewed address map denotes. -/
def productionAddress (address : FvapiSpec.Store.AddressMap) : Fvapi.Store.AddressMap :=
  fun logical => Convert.recordBack (address (toLogicalRef logical))

theorem production_mapping (address : FvapiSpec.Store.AddressMap)
    (logical : Fvapi.Store.LogicalRef) :
    address (toLogicalRef logical) = Convert.record (productionAddress address logical) := by
  simp only [productionAddress, FvapiProof.Store.Formats.record_roundtrip_spec]

theorem model_production (address : FvapiSpec.Store.AddressMap) :
    FvapiProof.Store.StartupSound.modelAddress (productionAddress address) = address := by
  funext logical
  simp only [FvapiProof.Store.StartupSound.modelAddress, productionAddress,
    logicalRefSpecRoundTrip, FvapiProof.Store.Formats.record_roundtrip_spec]

/-- Every root's production meaning, read off a reviewed representation whose address map is the
model image of a production binding map. -/
theorem meanings_of_representation {hash : FvapiSpec.Store.Hash}
    {limits : FvapiSpec.Store.Limits} {s : FvapiSpec.Store.State}
    {production : Fvapi.Store.AddressMap} {cache : Fvapi.Store.ReadCache}
    {root : FvapiSpec.Store.RecordRef .generation}
    (represented : FvapiSpec.Store.Representation hash limits s
      (FvapiProof.Store.StartupSound.modelAddress production)
      (Convert.world (Fvapi.Store.cacheWorld cache)) root) :
    ∀ logical ∈ (fromState s).authority.flatMap Fvapi.Store.Event.roots,
      Fvapi.Store.logicalMeaning (fromState s) production (Fvapi.Store.cacheWorld cache)
        logical = true := by
  obtain ⟨_, _, _, _, _, meanings, _⟩ := represented
  have locals := FvapiProof.Store.Formats.cache_world_payload_valid cache
  have mapping := FvapiProof.Store.StartupSound.model_mapping production
  intro logical member
  have roots : (fromState s).authority.flatMap Fvapi.Store.Event.roots =
      (s.authority.flatMap FvapiSpec.Store.Event.roots).map fromLogicalRef :=
    FvapiProof.Store.StartupStep.roots_from_state s
  rw [roots] at member
  obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨payload, meant⟩ := meanings original inside
  have found : (Fvapi.Store.cacheWorld cache).records (production (fromLogicalRef original)) =
      some payload := by
    have stored := meant.2.1
    simpa only [Convert.world, FvapiProof.Store.StartupSound.modelAddress,
      FvapiProof.Store.Formats.record_roundtrip_prod] using stored
  unfold Fvapi.Store.logicalMeaning
  dsimp only
  rw [found]
  refine (FvapiProof.Store.Formats.meaning_exact (fromState s) _ locals production _ mapping
    (fromLogicalRef original) _ payload (locals _ _ found)).mpr ?_
  rw [stateSpecRoundTrip, logicalRefSpecRoundTrip]
  exact meant

/-- The final-state facts every replay step reads, from the reviewed representation. -/
theorem final_of_representation {hash : FvapiSpec.Store.Hash} {limits : FvapiSpec.Store.Limits}
    {s : FvapiSpec.Store.State} {address : FvapiSpec.Store.AddressMap}
    {cache : Fvapi.Store.ReadCache} {root : FvapiSpec.Store.RecordRef .generation}
    (represented : FvapiSpec.Store.Representation hash limits s address
      (Convert.world (Fvapi.Store.cacheWorld cache)) root) :
    Final s (Fvapi.Store.cacheWorld cache) (productionAddress address) := by
  have moved : FvapiSpec.Store.Representation hash limits s
      (FvapiProof.Store.StartupSound.modelAddress (productionAddress address))
      (Convert.world (Fvapi.Store.cacheWorld cache)) root := by
    rw [model_production]
    exact represented
  obtain ⟨_, committed, _⟩ := represented
  exact ⟨valid_parts committed.1, meanings_of_representation moved,
    FvapiProof.Store.Formats.cache_world_payload_valid cache⟩

/-- Startup's genesis (the generation's store + founder, nothing else) is the reviewed replay's
genesis state, which is valid. -/
theorem genesis_of {s g : FvapiSpec.Store.State} {generation : Fvapi.Json.Value}
    (genesis : FvapiSpec.Store.GenesisState s.store g)
    (replay : FvapiSpec.Store.ReplayFrom g s.authority s)
    (store : FvapiSpec.Store.textAt generation "store_id" = s.store)
    (founder : FvapiSpec.Store.textAt generation "caller_id" = s.founder) :
    fromState g = FvapiProof.Store.StartupSound.genesisOf generation ∧ g.Valid := by
  obtain ⟨hex, shape, token⟩ := genesis
  obtain ⟨_, founderSame⟩ := FvapiProof.Store.StartupIdentity.replay_identity replay
  have storeP : Fvapi.Store.textAt generation "store_id" = s.store := by
    rw [← FvapiProof.Store.Formats.text_equal]
    exact store
  have founderP : Fvapi.Store.textAt generation "caller_id" = g.founder := by
    rw [← FvapiProof.Store.Formats.text_equal, founder]
    exact founderSame
  refine ⟨?_, ?_⟩
  · rw [shape]
    show _ = ({ store := Fvapi.Store.textAt generation "store_id"
                founder := Fvapi.Store.textAt generation "caller_id"
                generation := 0
                counters := {} } : Fvapi.Store.State)
    rw [storeP, founderP]
    rfl
  · rw [shape]
    exact FvapiProof.Store.Model.Authority.genesisValid _ _ hex token

/-- The authority values startup reads are the stored encodings of the reviewed events. -/
theorem values_complete {s : FvapiSpec.Store.State} {address : FvapiSpec.Store.AddressMap}
    {cache : Fvapi.Store.ReadCache} {generation : Fvapi.Json.Value}
    (headLocal : Fvapi.Store.HeadLocal (Fvapi.Store.field generation "authority"))
    (history : FvapiSpec.Store.HistoryAt s (Convert.world (Fvapi.Store.cacheWorld cache))
      (FvapiSpec.Store.field generation "authority") .authority
      (s.authority.map (FvapiSpec.Store.eventValue address))) :
    Fvapi.Store.Startup.historyValues (Fvapi.Store.cacheWorld cache)
      (Fvapi.Store.field generation "authority") .authority =
        .ok (s.authority.map fun e =>
          Fvapi.Store.eventValue (productionAddress address) (fromEvent e)) := by
  have items : s.authority.map (FvapiSpec.Store.eventValue address) =
      s.authority.map fun e =>
        Fvapi.Store.eventValue (productionAddress address) (fromEvent e) := by
    apply List.map_congr_left
    intro e _
    rw [← FvapiProof.Store.Formats.event_value_exact _ _ (production_mapping address),
      eventSpecRoundTrip]
  rw [← items]
  apply FvapiProof.Store.StartupComplete.history_values_complete (fromState s) _
    (FvapiProof.Store.Formats.cache_world_payload_valid cache) _ headLocal .authority
  rw [stateSpecRoundTrip, ← FvapiProof.Store.Formats.field_equal]
  exact history

/-- Replay's bindings agree with the reviewed address map on every authority root. -/
theorem agree_bound {s : FvapiSpec.Store.State} {address : FvapiSpec.Store.AddressMap}
    {data : Fvapi.Store.CandidateData}
    (bound : Bound data (productionAddress address)
      ((fromState s).authority.flatMap Fvapi.Store.Event.roots)) :
    FvapiProof.Store.StartupCongruence.Agree address
      (FvapiProof.Store.StartupSound.modelAddress data.address)
      (s.authority.flatMap FvapiSpec.Store.Event.roots) := by
  intro logical member
  have roots : (fromState s).authority.flatMap Fvapi.Store.Event.roots =
      (s.authority.flatMap FvapiSpec.Store.Event.roots).map fromLogicalRef :=
    FvapiProof.Store.StartupStep.roots_from_state s
  have inside : fromLogicalRef logical ∈
      (fromState s).authority.flatMap Fvapi.Store.Event.roots := by
    rw [roots]
    exact List.mem_map_of_mem member
  have same := FvapiProof.Store.StartupBind.bound_address bound inside
  simp only [FvapiProof.Store.StartupSound.modelAddress, same, productionAddress,
    logicalRefSpecRoundTrip, FvapiProof.Store.Formats.record_roundtrip_spec]

/-- C3 at startup: from a reviewed representation over the startup cache, the stored authority
replays from the generation's genesis to exactly the represented state. -/
theorem replay_complete (hash : FvapiSpec.Store.Hash) (limits : FvapiSpec.Store.Limits)
    (observed : FvapiSpec.Store.ObjectObservations) (generation : Fvapi.Json.Value)
    (root : FvapiSpec.Store.RecordRef .generation) (cache : FvapiSpec.Store.ReadCache)
    (reads : List FvapiSpec.Store.ObjectKey) (s : FvapiSpec.Store.State)
    (address : FvapiSpec.Store.AddressMap)
    (visited : FvapiSpec.Store.Visit hash observed [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads)
    (represented : FvapiSpec.Store.Representation hash limits s address
      (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache))) root) :
    ∃ values initial data,
      Fvapi.Store.Startup.historyValues (Fvapi.Store.cacheWorld (Convert.cacheBack cache))
        (Fvapi.Store.field generation "authority") .authority = .ok values ∧
      Fvapi.Store.Startup.retainCache (Convert.hashBack hash) (Convert.cacheBack cache) =
        .ok initial ∧
      Fvapi.Store.Startup.replayGroups (Fvapi.Store.cacheWorld (Convert.cacheBack cache))
        values.length (FvapiProof.Store.StartupSound.genesisOf generation) initial values =
          .ok (fromState s, data) ∧
      Bound data (productionAddress address)
        ((fromState s).authority.flatMap Fvapi.Store.Event.roots) ∧ SamePhysical initial data := by
  have payloadAt := FvapiProof.Store.Startup.visited_record_payload hash observed root.erase cache
    generation reads visited
  have final := final_of_representation represented
  obtain ⟨_, _, ⟨g, genesis, replay⟩, _, _, _, _, generation', found, _, founder, store, _, _,
    _, _, _, _, authority, _⟩ := represented
  have same : generation = generation' := Option.some.inj (payloadAt.symm.trans found)
  subst same
  have locals := FvapiProof.Store.Formats.cache_world_payload_valid (Convert.cacheBack cache)
  obtain ⟨_, generationLocal⟩ := locals _ generation payloadAt
  obtain ⟨_, heads, _⟩ := (generationLocal : Fvapi.Store.PayloadLocal .generation generation)
  have authorityLocal : Fvapi.Store.HeadLocal (Fvapi.Store.field generation "authority") :=
    (heads ("authority", "last_operation") (List.mem_cons_self ..)).1
  have valuesAt := values_complete authorityLocal authority
  obtain ⟨genesisEq, genesisValid⟩ := genesis_of genesis replay store founder
  obtain ⟨initial, initialAt, empty⟩ := FvapiProof.Store.StartupRetain.retain_visit_cache hash
    observed (.record root.erase) cache _ reads visited
  have bound : Bound initial (productionAddress address)
      ((fromState g).authority.flatMap Fvapi.Store.Event.roots) := by
    rw [genesisEq]
    exact FvapiProof.Store.StartupBind.bound_empty empty
  obtain ⟨data, replayed, bound', physical⟩ := FvapiProof.Store.StartupGroups.groups_complete
    final replay genesisValid (Grows.refl s) s.authority.length (Nat.le_refl _) bound
  refine ⟨_, initial, data, valuesAt, initialAt, ?_, bound', physical⟩
  rw [List.length_map, ← genesisEq]
  exact replayed

open FvapiProof.Store.StartupViewsComplete (bind_into guard_into forIn_into) in
/-- Forward through `reconstruct`: every check it runs passes ⇒ it returns the replayed state. -/
theorem reconstruct_pass {hash : Fvapi.Store.Hash} {limits : Fvapi.Store.Limits}
    {current generation : Fvapi.Json.Value} {root : Fvapi.Store.AnyRecordRef}
    {cache : Fvapi.Store.ReadCache} {selected : List Fvapi.Store.ObjectKey}
    {values : List Fvapi.Json.Value} {initial : Fvapi.Store.CandidateData}
    {state : Fvapi.Store.State} {data : Fvapi.Store.CandidateData}
    (limitsValid : limits.Valid)
    (valuesAt : Fvapi.Store.Startup.historyValues (Fvapi.Store.cacheWorld cache)
      (Fvapi.Store.field generation "authority") .authority = .ok values)
    (initialAt : Fvapi.Store.Startup.retainCache hash cache = .ok initial)
    (replayed : Fvapi.Store.Startup.replayGroups (Fvapi.Store.cacheWorld cache) values.length
      (FvapiProof.Store.StartupSound.genesisOf generation) initial values = .ok (state, data))
    (counters : state.generation = Fvapi.Store.numberAt generation "number" ∧
      state.counters.operation = Fvapi.Store.numberAt generation "last_operation" ∧
      state.counters.request = Fvapi.Store.numberAt generation "last_request" ∧
      state.counters.answer = Fvapi.Store.numberAt generation "last_answer" ∧
      state.counters.change = Fvapi.Store.numberAt generation "last_change_seq" ∧
      state.counters.catalog = Fvapi.Store.numberAt generation "catalog_revision")
    (committed : Fvapi.Store.generationGroups
      (state.authority.map Fvapi.Store.Event.generation) = List.range' 1 state.generation)
    (delivery : Fvapi.Store.deliveryEventsExact state data.address = true)
    (meaning : (state.authority.flatMap Fvapi.Store.Event.roots).all
      (Fvapi.Store.logicalMeaning state data.address (Fvapi.Store.cacheWorld cache)) = true)
    (cross : cache.all
      (Fvapi.Store.recordCrossValid hash state (Fvapi.Store.cacheWorld cache)) = true)
    (callers : cache.all
      (Fvapi.Store.structuralCallerMatches (Fvapi.Store.cacheWorld cache) state.founder) = true)
    (authority : ∃ head, Fvapi.Store.Startup.history state (Fvapi.Store.cacheWorld cache)
      (Fvapi.Store.field generation "authority") .authority
      (state.authority.map (Fvapi.Store.eventValue data.address)) = .ok head)
    (requests : ∃ head, Fvapi.Store.Startup.history state (Fvapi.Store.cacheWorld cache)
      (Fvapi.Store.field generation "requests") .requests
      (state.audits.map fun audit =>
        Fvapi.Store.refValue (data.address (.audit audit.ordinal))) = .ok head)
    (answers : ∃ head, Fvapi.Store.Startup.history state (Fvapi.Store.cacheWorld cache)
      (Fvapi.Store.field generation "answers") .answers
      (state.answers.map fun answer =>
        Fvapi.Store.refValue (data.address (.answer answer.caller answer.id))) = .ok head)
    (changes : ∃ head, Fvapi.Store.Startup.history state (Fvapi.Store.cacheWorld cache)
      (Fvapi.Store.field generation "changes") .changes
      (state.revisions.map fun row =>
        Fvapi.Store.refValue (data.address (.row row.caller row.id row.revision))) = .ok head)
    (views : ∀ kind, ∃ view, Fvapi.Store.Startup.view limits state data
      (Fvapi.Store.cacheWorld cache) kind (Fvapi.Store.field (Fvapi.Store.field generation "views")
        (Fvapi.Store.indexName kind)) = .ok view) :
    ∃ sealed, Fvapi.Store.Startup.reconstruct hash limits current generation root cache
      selected = .ok sealed ∧ sealed.state = state ∧ sealed.data = data := by
  obtain ⟨_, authorityAt⟩ := authority
  obtain ⟨_, requestsAt⟩ := requests
  obtain ⟨_, answersAt⟩ := answers
  obtain ⟨_, changesAt⟩ := changes
  unfold Fvapi.Store.Startup.reconstruct
  refine guard_into (not_not_intro limitsValid) ?_
  refine bind_into valuesAt ?_
  refine bind_into initialAt ?_
  refine bind_into replayed ?_
  refine guard_into (not_not_intro counters) ?_
  refine guard_into (show ¬ (Fvapi.Store.generationGroups
    (state.authority.map Fvapi.Store.Event.generation) ≠ List.range' 1 state.generation) from
      not_not_intro committed) ?_
  refine guard_into (not_not_intro delivery) ?_
  refine guard_into (not_not_intro meaning) ?_
  refine guard_into (not_not_intro cross) ?_
  refine guard_into (not_not_intro callers) ?_
  refine bind_into authorityAt ?_
  refine bind_into requestsAt ?_
  refine bind_into answersAt ?_
  refine bind_into changesAt ?_
  refine forIn_into ?_ _ _ ?_
  · intro out
    exact ⟨_, rfl, rfl, rfl⟩
  · intro kind _ acc
    obtain ⟨view, viewAt⟩ := views kind
    exact ⟨_, by rw [viewAt]; rfl⟩

open FvapiProof.Store.StartupViewsComplete in
/-- Completeness: a post-read-valid state is the state `reconstruct` returns over the startup
cache. -/
theorem reconstruct_complete (hash : FvapiSpec.Store.Hash) (limits : FvapiSpec.Store.Limits)
    (observed : FvapiSpec.Store.ObjectObservations) (current generation : Fvapi.Json.Value)
    (root : FvapiSpec.Store.RecordRef .generation) (cache : FvapiSpec.Store.ReadCache)
    (reads : List FvapiSpec.Store.ObjectKey) (s : FvapiSpec.Store.State)
    (visited : FvapiSpec.Store.Visit hash observed [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads)
    (postread : FvapiSpec.Store.PostReadValid hash limits current root cache s) :
    ∃ sealed, Fvapi.Store.Startup.reconstruct (Convert.hashBack hash) (fromLimits limits)
      current generation (Convert.recordBack root.erase) (Convert.cacheBack cache)
      (reads.map Convert.keyBack) = .ok sealed ∧ sealed.state = fromState s ∧
      (∀ address, FvapiSpec.Store.Representation hash limits s address
        (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache))) root →
        FvapiProof.Store.StartupCongruence.Agree address
          (FvapiProof.Store.StartupSound.modelAddress sealed.data.address)
          (s.authority.flatMap FvapiSpec.Store.Event.roots)) ∧
      ∃ initial, Fvapi.Store.Startup.retainCache (Convert.hashBack hash)
        (Convert.cacheBack cache) = .ok initial ∧ SamePhysical initial sealed.data := by
  obtain ⟨_, address, w, cached, represented⟩ := postread
  have worldAt : w = Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache)) :=
    FvapiProof.Store.Formats.cache_world_unique cached (by
      simpa only [FvapiProof.Store.Formats.cache_roundtrip_spec] using
        FvapiProof.Store.Formats.cache_world_exact (Convert.cacheBack cache))
  subst worldAt
  obtain ⟨values, initial, data, valuesAt, initialAt, replayed, bound, physical⟩ :=
    replay_complete hash limits observed generation root cache reads s address visited represented
  have moved := FvapiProof.Store.StartupCongruence.representation_congr represented
    (agree_bound bound)
  have meanings := meanings_of_representation moved
  have moved' : FvapiSpec.Store.Representation hash limits (toState (fromState s))
      (FvapiProof.Store.StartupSound.modelAddress data.address)
      (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache))) root := by
    rw [stateSpecRoundTrip]
    exact moved
  have mapping := FvapiProof.Store.StartupSound.model_mapping data.address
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
  obtain ⟨generationShape, _⟩ := generationAdmissible
  obtain ⟨_, generationLocal⟩ := locals _ generation payloadAt
  obtain ⟨_, heads, _⟩ := (generationLocal : Fvapi.Store.PayloadLocal .generation generation)
  have replayVisit := FvapiProof.Store.StartupVisit.startup_cache_replay hash observed
    (.record root.erase) cache _ reads visited
  have accepted : (Fvapi.Store.visitList (Convert.hashBack hash)
      (Fvapi.Store.cacheSource (Convert.cacheBack cache)) []
      [Convert.objectBack (.record root.erase)]).1 = .ok (Convert.cacheBack cache) := by
    rw [replayVisit]
  obtain ⟨limitsValid, committed, _, delivery, _, _, cross, generation', found, callers, founder,
    _, number, operation, request, answer, change, catalog, authority, requests, answers,
    changes, views⟩ := moved'
  have same : generation = generation' := Option.some.inj (payloadAt.symm.trans found)
  subst same
  have counters : (fromState s).generation = Fvapi.Store.numberAt generation "number" ∧
      (fromState s).counters.operation = Fvapi.Store.numberAt generation "last_operation" ∧
      (fromState s).counters.request = Fvapi.Store.numberAt generation "last_request" ∧
      (fromState s).counters.answer = Fvapi.Store.numberAt generation "last_answer" ∧
      (fromState s).counters.change = Fvapi.Store.numberAt generation "last_change_seq" ∧
      (fromState s).counters.catalog = Fvapi.Store.numberAt generation "catalog_revision" := by
    simp only [← FvapiProof.Store.Formats.number_equal]
    exact ⟨number.symm, operation.symm, request.symm, answer.symm, change.symm, catalog.symm⟩
  have groups : Fvapi.Store.generationGroups
      ((fromState s).authority.map Fvapi.Store.Event.generation) =
      List.range' 1 (fromState s).generation := by
    have specGroups := committed.2
    simpa only [toState, chron_eq, FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def,
      toEvent, FvapiSpec.Store.generationGroups, Fvapi.Store.generationGroups] using specGroups
  have deliveryP := (FvapiProof.Store.Formats.delivery_events_exact (fromState s) data.address _
    mapping).mpr delivery
  have crossP := (FvapiProof.Store.Formats.selected_cross_records (Convert.hashBack hash)
    (fromState s) (Convert.cacheBack cache) _ _ accepted).mpr (by
      simpa only [FvapiProof.Store.Formats.hash_roundtrip_spec, List.map_cons, List.map_nil,
        FvapiProof.Store.Formats.object_roundtrip_spec] using cross)
  have callersP := (FvapiProof.Store.Formats.selected_structural_callers (Convert.hashBack hash)
    (Convert.cacheBack cache) (fromState s).founder _ _ accepted).mpr (by
      simp only [FvapiSpec.Store.StructuralCallerExact, List.map_cons, List.map_nil,
        FvapiProof.Store.Formats.object_roundtrip_spec]
      intro reference reach structural payload stored
      rw [callers reference reach structural payload stored]
      exact founder)
  have authorityItems : (toState (fromState s)).authority.map
      (FvapiSpec.Store.eventValue (FvapiProof.Store.StartupSound.modelAddress data.address)) =
      (fromState s).authority.map (Fvapi.Store.eventValue data.address) := by
    simp only [toState, chron_eq, FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def,
      FvapiProof.Store.Formats.event_value_exact _ _ mapping]
  rw [authorityItems, FvapiProof.Store.Formats.field_equal] at authority
  have requestItems : (toState (fromState s)).audits.map
      (fun audit => FvapiSpec.Store.refValue
        (FvapiProof.Store.StartupSound.modelAddress data.address (.audit audit.ordinal))) =
      (fromState s).audits.map (fun audit =>
        Fvapi.Store.refValue (data.address (.audit audit.ordinal))) := by
    have at_audit : ∀ ordinal,
        FvapiProof.Store.StartupSound.modelAddress data.address (.audit ordinal) =
          Convert.record (data.address (.audit ordinal)) :=
      fun ordinal => mapping (.audit ordinal)
    simp only [toState, chron_eq, FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def,
      at_audit,
      FvapiProof.Store.Formats.ref_value_exact]
    rfl
  rw [requestItems, FvapiProof.Store.Formats.field_equal] at requests
  have answerItems : (toState (fromState s)).answers.map
      (fun answer => FvapiSpec.Store.refValue
        (FvapiProof.Store.StartupSound.modelAddress data.address
          (.answer answer.caller answer.id))) =
      (fromState s).answers.map (fun answer =>
        Fvapi.Store.refValue (data.address (.answer answer.caller answer.id))) := by
    have at_answer : ∀ caller id,
        FvapiProof.Store.StartupSound.modelAddress data.address (.answer caller id) =
          Convert.record (data.address (.answer caller id)) :=
      fun caller id => mapping (.answer caller id)
    simp only [toState, chron_eq, FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def,
      at_answer,
      FvapiProof.Store.Formats.ref_value_exact]
    rfl
  rw [answerItems, FvapiProof.Store.Formats.field_equal] at answers
  have changeItems : (toState (fromState s)).revisions.map
      (fun row => FvapiSpec.Store.refValue
        (FvapiProof.Store.StartupSound.modelAddress data.address
          (.row row.caller row.id row.revision))) =
      (fromState s).revisions.map (fun row =>
        Fvapi.Store.refValue (data.address (.row row.caller row.id row.revision))) := by
    have at_row : ∀ caller id revision,
        FvapiProof.Store.StartupSound.modelAddress data.address (.row caller id revision) =
          Convert.record (data.address (.row caller id revision)) :=
      fun caller id revision => mapping (.row caller id revision)
    simp only [toState, chron_eq, FvapiProof.Store.Hist.map_eq, List.map_map, Function.comp_def,
      at_row,
      FvapiProof.Store.Formats.ref_value_exact]
    rfl
  rw [changeItems, FvapiProof.Store.Formats.field_equal] at changes
  have viewsP : ∀ kind, ∃ view, Fvapi.Store.Startup.view (fromLimits limits) (fromState s) data
      (Fvapi.Store.cacheWorld (Convert.cacheBack cache)) kind
      (Fvapi.Store.field (Fvapi.Store.field generation "views") (Fvapi.Store.indexName kind)) =
        .ok view := by
    intro kind
    have member : toIndexKind kind ∈ FvapiSpec.Store.indexKinds := by
      cases kind <;> simp [toIndexKind, FvapiSpec.Store.indexKinds]
    have nameAt : FvapiSpec.Store.indexName (toIndexKind kind) = Fvapi.Store.indexName kind := by
      cases kind <;> rfl
    have named : Fvapi.Store.indexName kind ∈ FvapiSpec.Store.indexNames := by
      cases kind <;> simp [Fvapi.Store.indexName, FvapiSpec.Store.indexNames]
    have represented := views _ member
    rw [nameAt, FvapiProof.Store.Formats.field_equal, FvapiProof.Store.Formats.field_equal]
      at represented
    refine view_complete committed.1 locals (fun reference present => ?_) represented
    refine checkpoint_kind generationShape named ?_
    simpa only [FvapiProof.Store.Formats.member_equal, FvapiProof.Store.Formats.field_equal]
      using present
  obtain ⟨sealed, okAt, stateAt, dataAt⟩ := reconstruct_pass (hash := Convert.hashBack hash)
    (limits := fromLimits limits) (current := current) (generation := generation)
    (root := Convert.recordBack root.erase) (cache := Convert.cacheBack cache)
    (selected := reads.map Convert.keyBack)
    limitsValid valuesAt initialAt replayed counters groups deliveryP
    (List.all_eq_true.mpr meanings) crossP callersP
    (history_complete locals (heads ("authority", "last_operation") (List.mem_cons_self ..)).1
      (stream := .authority) authority)
    (history_complete locals (heads ("requests", "last_request")
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1 (stream := .requests) requests)
    (history_complete locals (heads ("answers", "last_answer")
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).1
      (stream := .answers) answers)
    (history_complete locals (heads ("changes", "last_change_seq")
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))).1 (stream := .changes) changes)
    viewsP
  refine ⟨sealed, okAt, stateAt, fun other otherRep => ?_, initial, initialAt,
    dataAt ▸ physical⟩
  obtain ⟨values', initial', data', valuesAt', initialAt', replayed', bound', _⟩ :=
    replay_complete hash limits observed generation root cache reads s other visited otherRep
  have sameValues : values' = values := Except.ok.inj (valuesAt'.symm.trans valuesAt)
  have sameInitial : initial' = initial := Except.ok.inj (initialAt'.symm.trans initialAt)
  subst sameValues sameInitial
  have sameData : data' = data :=
    (Prod.mk.inj (Except.ok.inj (replayed'.symm.trans replayed))).2
  subst sameData
  rw [dataAt]
  exact agree_bound bound'

open FvapiProof.Store.Startup in
/-- S3: startup's reconstruction returns exactly the reviewed post-read-valid state, and fails
with `corrupt(graph)` exactly when no state is post-read valid. -/
theorem reconstruction_exact : ReconstructionExact := by
  intro hash limits observed current generation root cache reads result _ _ _ visited agreement
  have soundAt : ∀ sealed, Fvapi.Store.Startup.reconstruct (C.hashBack hash) (fromLimits limits)
      current generation (Convert.recordBack root.erase) (Convert.cacheBack cache)
      (reads.map Convert.keyBack) = .ok sealed →
      FvapiSpec.Store.PostReadValid hash limits current root cache (toState sealed.state) :=
    fun sealed accepted => FvapiProof.Store.StartupViews.reconstruct_sound hash limits
      observed.objects current generation root cache reads sealed visited agreement accepted
  obtain ⟨_, retained, _⟩ := FvapiProof.Store.StartupRetain.retain_visit_cache hash
    observed.objects (.record root.erase) cache _ reads visited
  have graphOnly := FvapiProof.Store.StartupErrors.graphOnly_reconstruct (C.hashBack hash)
    (fromLimits limits) current generation (Convert.recordBack root.erase)
    (Convert.cacheBack cache) (reads.map Convert.keyBack) retained
  unfold reconstructionResult
  constructor
  · intro computed
    subst computed
    cases ran : Fvapi.Store.Startup.reconstruct (C.hashBack hash) (fromLimits limits) current
        generation (Convert.recordBack root.erase) (Convert.cacheBack cache)
        (reads.map Convert.keyBack) with
    | ok sealed =>
      have mapped : C.result (.ok sealed) = .ok (toState sealed.state) :=
        (result_ok _ _).mpr ⟨sealed, rfl, rfl⟩
      rw [mapped]
      exact .valid (soundAt sealed ran)
    | error e =>
      have isGraph := graphOnly e ran
      subst isGraph
      have mapped : C.result (.error (.corrupt .graph)) = .error (.corrupt .graph) :=
        (result_error _ _).mpr rfl
      rw [mapped]
      refine .invalid fun state postread => ?_
      obtain ⟨_, okAt, _⟩ := reconstruct_complete hash limits observed.objects current
        generation root cache reads state visited postread
      rw [ran] at okAt
      cases okAt
  · intro reconstructed
    cases reconstructed with
    | @valid state postread =>
      obtain ⟨sealed, okAt, stateAt, _⟩ := reconstruct_complete hash limits observed.objects
        current generation root cache reads state visited postread
      refine (result_ok _ _).mpr ⟨sealed, okAt, ?_⟩
      rw [stateAt, stateSpecRoundTrip]
    | invalid nothing =>
      refine (result_error _ _).mpr ?_
      cases ran : Fvapi.Store.Startup.reconstruct (C.hashBack hash) (fromLimits limits) current
          generation (Convert.recordBack root.erase) (Convert.cacheBack cache)
          (reads.map Convert.keyBack) with
      | ok sealed => exact absurd (soundAt sealed ran) (nothing _)
      | error e =>
        rw [graphOnly e ran]
        rfl

/-- S3 closed: the startup component of the store surface (every bound pure surface). -/
theorem startup_exact (base : FvapiSpec.Store.PureSurface) :
    FvapiSpec.Store.StartupExactFor (FvapiProof.Store.Startup.bind base) :=
  FvapiProof.Store.Startup.startup_exact_of_reconstruction reconstruction_exact base

end FvapiProof.Store.StartupExact
