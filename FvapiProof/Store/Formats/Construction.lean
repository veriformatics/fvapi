import FvapiProof.Store.Formats.FullChecks
import FvapiProof.Store.TraversalCache
import FvapiProof.Store.Formats.TraversalClosure
import FvapiSpec.Store.Formats
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

theorem checked_address_exact (input : Fvapi.Store.CheckedInput)
    (logical : Fvapi.Store.LogicalRef) :
    (Convert.checkedInput input).address (toLogicalRef logical) =
      Convert.record (input.address logical) := by
  simp only [Convert.checkedInput, logicalRefRoundTrip, model_record]

theorem command_values_exact (command : Fvapi.Store.Command) :
    (Fvapi.Store.commandValues command).map (fun value => (Convert.kind value.1, value.2)) =
      commandValues (toCommand command) := by
  cases command <;>
    simp [Fvapi.Store.commandValues, commandValues, toCommand, toContext, toLookup, toCheck,
      toUpdate, toAdmission, toSemanticFailure, toEntry, toActor, attempt_value_exact,
      Option.toList_map, List.map_map, List.map_flatMap, Function.comp_def,
      Convert.kind]

theorem command_context_exact (command : Fvapi.Store.Command) :
    commandContext (toCommand command) = (Fvapi.Store.commandContext command).map toContext := by
  cases command <;> rfl

theorem explicit_references_exact (command : Fvapi.Store.Command) :
    (Fvapi.Store.explicitReferences command).map Convert.object =
      explicitReferences (toCommand command) := by
  cases command with
  | check request =>
    cases verificationAt : request.verification <;>
      simp [Fvapi.Store.explicitReferences, explicitReferences, toCommand, toCheck,
        verificationAt, toCheckVerification, Convert.object, model_blob]
  | request _ _ _ => rfl
  | lookup _ => rfl
  | update _ => rfl
  | admit _ => rfl
  | issue _ _ => rfl
  | semanticFailure _ => rfl
  | provision caller reference =>
    simp [Fvapi.Store.explicitReferences, explicitReferences, toCommand, Convert.object,
      model_record]
  | noop _ => rfl

theorem new_logicals_exact (before proposal : Fvapi.Store.State) :
    (((toState proposal).authority.drop (toState before).authority.length).flatMap Event.roots) =
      ((proposal.authority.drop before.authority.length).flatMap Fvapi.Store.Event.roots).map
        toLogicalRef := by
  simp only [chron_eq, toState, FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq,
    List.length_map, ← List.map_drop, List.flatMap_map, List.map_flatMap, toEvent]

theorem command_value_roots_exact (command : Fvapi.Store.Command) :
    ((commandValues (toCommand command)).flatMap fun value => references value.2) =
      ((Fvapi.Store.commandValues command).flatMap fun value =>
        Fvapi.Store.references value.2).map Convert.object := by
  rw [← command_values_exact]
  simp only [List.flatMap_map, List.map_flatMap, references_exact]

theorem context_roots_exact (command : Fvapi.Store.Command) :
    ((commandContext (toCommand command)).toList.flatMap fun context =>
      [ObjectRef.blob context.actor.scope, .blob context.actor.policy]) =
      ((Fvapi.Store.commandContext command).toList.flatMap fun context =>
        [Fvapi.Store.ObjectRef.blob context.actor.scope, .blob context.actor.policy]).map
          Convert.object := by
  rw [command_context_exact]
  cases Fvapi.Store.commandContext command <;>
    simp [toContext, toActor, Convert.object, model_blob]

theorem candidate_roots_exact (input : Fvapi.Store.CheckedInput) (proposal : Fvapi.Store.State) :
    candidateRoots (Convert.checkedInput input) (toState proposal) =
      (Fvapi.Store.candidateRoots input proposal).map Convert.object := by
  simp only [candidateRoots, Convert.checkedInput, Fvapi.Store.candidateRoots, List.map_append,
    context_roots_exact, command_value_roots_exact, ← explicit_references_exact,
    new_logicals_exact, List.map_map, Function.comp_def, logicalRefRoundTrip, model_record,
    Convert.object]

theorem admissible_cross_record_exact (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State)
    (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (kind : Fvapi.Store.Kind) (payload : Value) :
    (decide (Fvapi.Store.PayloadAdmissible kind payload) &&
      Fvapi.Store.crossRecord hash state world kind payload) = true ↔
      PayloadAdmissible (Convert.kind kind) payload ∧
        CrossRecord (Convert.hash hash) (toState state) (Convert.world world)
          (Convert.kind kind) payload := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨valid, cross⟩
    exact ⟨(payload_admissible kind payload).mp valid,
      (cross_record_exact hash state world locals kind payload valid).mp cross⟩
  · rintro ⟨valid, cross⟩
    have valid' := (payload_admissible kind payload).mpr valid
    exact ⟨valid', (cross_record_exact hash state world locals kind payload valid').mpr cross⟩

theorem command_checks_exact (hash : Fvapi.Store.Hash) (input : Fvapi.Store.CheckedInput)
    (proposal : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload) :
    (Fvapi.Store.commandValues input.command).all (fun value =>
      decide (Fvapi.Store.PayloadAdmissible value.1 value.2) &&
        Fvapi.Store.crossRecord hash proposal world value.1 value.2) = true ↔
      ∀ value ∈ commandValues (Convert.checkedInput input).command,
        PayloadAdmissible value.1 value.2 ∧
          CrossRecord (Convert.hash hash) (toState proposal) (Convert.world world)
            value.1 value.2 := by
  simp only [Convert.checkedInput, ← command_values_exact, forall_mem_map_exact,
    List.all_eq_true, admissible_cross_record_exact hash proposal world locals]

theorem logical_meaning_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (logical : Fvapi.Store.LogicalRef) :
    Fvapi.Store.logicalMeaning state production world logical = true ↔
      ∃ payload, Meaning (toState state) model (Convert.world world) (toLogicalRef logical)
        (Convert.record (production logical)) payload := by
  unfold Fvapi.Store.logicalMeaning
  cases found : world.records (production logical) with
  | none =>
    constructor
    · simp [found]
    · rintro ⟨payload, meaning⟩
      have stored := meaning.2.1
      simp only [world_records_exact, found, reduceCtorEq] at stored
  | some payload =>
    simp only [found]
    rw [meaning_exact state world locals production model mapping logical _ payload
      (locals _ _ found)]
    constructor
    · intro meaning
      exact ⟨payload, meaning⟩
    · rintro ⟨other, meaning⟩
      have stored := meaning.2.1
      simp only [world_records_exact, found, Option.some.injEq] at stored
      cases stored
      exact meaning

theorem new_meanings_exact (input : Fvapi.Store.CheckedInput) (proposal : Fvapi.Store.State)
    (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload) :
    ((proposal.authority.drop input.before.authority.length).flatMap Fvapi.Store.Event.roots).all
      (Fvapi.Store.logicalMeaning proposal input.address world) = true ↔
      ∀ logical ∈ ((toState proposal).authority.drop
          (Convert.checkedInput input).before.authority.length).flatMap Event.roots,
        ∃ payload, Meaning (toState proposal) (Convert.checkedInput input).address
          (Convert.world world) logical ((Convert.checkedInput input).address logical) payload := by
  simp only [Convert.checkedInput, new_logicals_exact, forall_mem_map_exact, List.all_eq_true,
    logical_meaning_exact proposal world locals input.address _ (checked_address_exact input),
    logicalRefRoundTrip, model_record]

theorem provision_payload_exact (state : Fvapi.Store.State) (command : Fvapi.Store.Command)
    (world : Fvapi.Store.World) :
    Fvapi.Store.ProvisionPayloadExact state command world ↔
      ProvisionPayloadExact (toState state) (toCommand command) (Convert.world world) := by
  cases command <;>
    simp only [Fvapi.Store.ProvisionPayloadExact, ProvisionPayloadExact, toCommand, model_record,
      world_records_exact, text_equal, toState]

theorem construction_refinement (hash : Fvapi.Store.Hash) (input : Fvapi.Store.CheckedInput)
    (proposal : Fvapi.Store.State) (cache : Fvapi.Store.ReadCache) :
    Fvapi.Store.constructionValid hash input proposal cache = true ↔
      ConstructionValid (Convert.hash hash) (Convert.checkedInput input) (toState proposal)
        (Convert.cache cache) := by
  rw [Fvapi.Store.constructionValid_iff]
  let world := Fvapi.Store.cacheWorld cache
  have locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload := cache_world_payload_valid cache
  constructor
  · intro accepted
    cases traversed : (Fvapi.Store.visitList hash (Fvapi.Store.cacheSource cache) []
        (Fvapi.Store.candidateRoots input proposal)).1 with
    | error error => simp only [Fvapi.Store.ConstructionValid, traversed] at accepted
    | ok reachable =>
      have checks :
          (Fvapi.Store.commandValues input.command).all (fun value =>
            decide (Fvapi.Store.PayloadAdmissible value.1 value.2) &&
              Fvapi.Store.crossRecord hash proposal world value.1 value.2) = true ∧
          ((proposal.authority.drop input.before.authority.length).flatMap
            Fvapi.Store.Event.roots).all
              (Fvapi.Store.logicalMeaning proposal input.address world) = true ∧
          Fvapi.Store.deliveryEventsExact proposal input.address = true ∧
          reachable.all (Fvapi.Store.recordCrossValid hash proposal world) = true ∧
          Fvapi.Store.ProvisionPayloadExact input.before input.command world ∧
          reachable.all (Fvapi.Store.structuralCallerMatches world input.before.founder) =
            true := by
        simpa only [Fvapi.Store.ConstructionValid, traversed] using accepted
      obtain ⟨commands, meanings, deliveries, cross, provision, callers⟩ := checks
      refine ⟨Convert.world world, cache_world_exact cache, ?_,
        (command_checks_exact hash input proposal world locals).mp commands,
        (new_meanings_exact input proposal world locals).mp meanings,
        (delivery_events_exact proposal input.address _ (checked_address_exact input)).mp
          deliveries, ?_, (provision_payload_exact input.before input.command world).mp provision,
        ?_⟩
      · rw [candidate_roots_exact]
        exact cached_success_closure hash cache _ reachable traversed
      · rw [candidate_roots_exact]
        exact (selected_cross_records hash proposal cache _ reachable traversed).mp cross
      · rw [candidate_roots_exact]
        exact (selected_structural_callers hash cache input.before.founder _ reachable traversed).mp
          callers
  · rintro ⟨selected, selectedWorld, closure, commands, meanings, deliveries, cross, provision,
      callers⟩
    have same := cache_world_unique selectedWorld (cache_world_exact cache)
    subst selected
    cases traversed : (Fvapi.Store.visitList hash (Fvapi.Store.cacheSource cache) []
        (Fvapi.Store.candidateRoots input proposal)).1 with
    | error error =>
      simp only [Fvapi.Store.ConstructionValid, traversed]
      exact cached_closure_no_error hash cache _ (by
        simpa only [candidate_roots_exact] using closure) error traversed
    | ok reachable =>
      simp only [Fvapi.Store.ConstructionValid, traversed]
      refine ⟨(command_checks_exact hash input proposal world locals).mpr commands,
        (new_meanings_exact input proposal world locals).mpr meanings,
        (delivery_events_exact proposal input.address _ (checked_address_exact input)).mpr
          deliveries, ?_, (provision_payload_exact input.before input.command world).mpr provision,
        ?_⟩
      · exact (selected_cross_records hash proposal cache _ reachable traversed).mpr (by
          simpa only [candidate_roots_exact] using cross)
      · change StructuralCallerExact input.before.founder (Convert.world world)
          (candidateRoots (Convert.checkedInput input) (toState proposal)) at callers
        exact (selected_structural_callers hash cache input.before.founder
          _ reachable traversed).mpr (by simpa only [candidate_roots_exact] using callers)

theorem construction_exact (hash : Fvapi.Store.Hash) (input : Fvapi.Store.CheckedInput)
    (proposal : Fvapi.Store.State) (cache : Fvapi.Store.ReadCache) :
    Fvapi.Store.constructionValid hash input proposal cache = true ↔
      ConstructionValid (Convert.hash hash) (Convert.checkedInput input) (toState proposal)
        (Convert.cache cache) :=
  construction_refinement hash input proposal cache

#print axioms construction_exact
#print axioms construction_refinement
#print axioms provision_payload_exact
#print axioms command_checks_exact
#print axioms new_meanings_exact
#print axioms checked_address_exact
#print axioms command_values_exact
#print axioms candidate_roots_exact

end FvapiProof.Store.Formats
