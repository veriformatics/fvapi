import FvapiProof.Store.StartupCurrent
import FvapiProof.Store.SurfacePrivate

open private Fvapi.Store.Startup.reconstruct from FvapiRef.Store.Startup

namespace FvapiProof.Store.Startup

open FvapiSpec.Store Fvapi.Json

theorem result_error (actual : Except Fvapi.Store.ReadError Fvapi.Store.SealedRoot)
    (error : ReadError) : C.result actual = .error error ↔
      actual = .error (C.errorBack error) := by
  cases actual with
  | ok root => simp [C.result, Except.mapError, Except.map]
  | error native =>
    simp only [C.result, Except.mapError, Except.map, Except.error.injEq]
    constructor
    · intro same
      have converted := congrArg C.errorBack same
      simpa only [C.errorBack, C.error, FvapiProof.Store.Formats.error_roundtrip_prod]
        using converted
    · intro same
      subst native
      exact FvapiProof.Store.Formats.error_roundtrip_spec error

theorem result_ok (actual : Except Fvapi.Store.ReadError Fvapi.Store.SealedRoot)
    (state : State) : C.result actual = .ok state ↔ ∃ root,
      actual = .ok root ∧ FvapiSpec.StoreModel.toState root.state = state := by
  cases actual with
  | error error => simp [C.result, Except.mapError, Except.map]
  | ok root => simp [C.result, Except.mapError, Except.map]

theorem visit_list_error_single (hash : Hash) (observed : ObjectObservations)
    (reference : ObjectRef) (error : ReadError) (reads : List ObjectKey)
    (trace : VisitList hash observed [] [reference] (.error error) reads) :
    Visit hash observed [] reference (.error error) reads := by
  cases trace with
  | firstError failed => exact failed
  | restError _ impossible => cases impossible

theorem visit_list_success_single (hash : Hash) (observed : ObjectObservations)
    (reference : ObjectRef) (cache : ReadCache) (reads : List ObjectKey)
    (trace : VisitList hash observed [] [reference] (.ok cache) reads) :
    ∃ value, Visit hash observed [] reference (.ok (cache, value)) reads := by
  cases trace with
  | cons accepted suffix =>
    cases suffix
    exact ⟨_, by simpa only [List.append_nil] using accepted⟩

theorem record_read_value (hash : Hash) (reference : AnyRecordRef) (source : SourceRead)
    (value : ObjectValue) (accepted : ObjectRead hash (.record reference) source (.ok value)) :
    ∃ payload, value = .record reference.kind payload := by
  generalize equal : (Except.ok value : Except ReadError ObjectValue) = output at accepted
  cases accepted with
  | invalid _ => cases equal
  | missing _ => cases equal
  | wrongNode _ => cases equal
  | io _ => cases equal
  | length _ _ => cases equal
  | digest _ _ _ => cases equal
  | blob same _ _ _ => cases same
  | @record actual bytes result same valid length digest outcome =>
    cases same
    cases result with
    | error error => simp only [Except.map] at equal; cases equal
    | ok payload => exact ⟨payload, by simpa only [Except.map, Except.ok.injEq] using equal⟩

theorem visit_record_value (hash : Hash) (observed : ObjectObservations)
    (reference : AnyRecordRef) (cache : ReadCache) (value : ObjectValue) (reads : List ObjectKey)
    (accepted : Visit hash observed [] (.record reference) (.ok (cache, value)) reads) :
    ∃ payload, value = .record reference.kind payload := by
  obtain ⟨bytes, _, read⟩ :=
    FvapiProof.Store.Traversal.visit_cached_read hash observed [] cache _ _ reads accepted
  exact record_read_value hash reference (.bytes bytes) value read

theorem observed_visit_list (hash : Hash) (observed : StartupObservations)
    (root : RecordRef .generation) (result : Except Fvapi.Store.ReadError Fvapi.Store.ReadCache)
    (reads : List Fvapi.Store.ObjectKey)
    (executed : Fvapi.Store.visitList (C.hashBack hash) (C.observations observed).objects []
      [.record (FvapiSpec.Store.Formats.Convert.recordBack root.erase)] = (result, reads)) :
    VisitList hash observed.objects [] [.record root.erase]
      ((result.mapError C.error).map FvapiSpec.Store.Formats.Convert.cache)
      (reads.map C.key) := by
  have trace := (FvapiProof.Store.Traversal.visit_list_exact (C.hashBack hash)
    (C.observations observed).objects []
    [.record (FvapiSpec.Store.Formats.Convert.recordBack root.erase)] result reads).mp executed
  have sources : (fun key => FvapiSpec.Store.Formats.Convert.source
      ((C.observations observed).objects (FvapiSpec.Store.Formats.Convert.keyBack key))) =
      observed.objects := by
    funext key
    simp only [C.observations, C.key, C.sourceBack,
      FvapiProof.Store.Formats.key_roundtrip_spec, FvapiProof.Store.Formats.source_roundtrip_spec]
  simpa only [C.hashBack, FvapiProof.Store.Formats.hash_roundtrip_spec,
    FvapiSpec.Store.Formats.Convert.cache, List.map_nil, List.map_cons,
    FvapiSpec.Store.Formats.Convert.object, FvapiProof.Store.Formats.record_roundtrip_spec,
    sources, C.error, C.key] using trace

theorem after_current_reconstruct (hash : Hash) (limits : Limits)
    (observed : StartupObservations) (current generation : Value) (root : RecordRef .generation)
    (cache : ReadCache) (reads : List ObjectKey)
    (reference : field current "generation" = refValue root.erase)
    (visited : Visit hash observed.objects [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads)
    (agreement : numberAt current "number" = numberAt generation "number") :
    Fvapi.Store.Startup.afterCurrent (C.hashBack hash) (FvapiSpec.StoreModel.fromLimits limits)
      current (C.observations observed).objects =
      (Fvapi.Store.Startup.reconstruct (C.hashBack hash) (FvapiSpec.StoreModel.fromLimits limits)
        current generation (FvapiSpec.Store.Formats.Convert.recordBack root.erase)
        (FvapiSpec.Store.Formats.Convert.cacheBack cache)
        (reads.map FvapiSpec.Store.Formats.Convert.keyBack),
        reads.map FvapiSpec.Store.Formats.Convert.keyBack, true) := by
  have selected : Fvapi.Store.objectRefOf (Fvapi.Store.field current "generation") =
      some (.record (FvapiSpec.Store.Formats.Convert.recordBack root.erase)) := by
    rw [← FvapiProof.Store.Formats.field_equal, reference]
    exact generation_reference root
  have loaded := (FvapiProof.Store.Traversal.visit_list_back_exact hash observed.objects []
    [.record root.erase] (.ok cache) reads).mpr
      (FvapiProof.Store.Traversal.visit_as_list hash observed.objects [] _ _ reads visited)
  have loadedP : Fvapi.Store.visitList (C.hashBack hash) (C.observations observed).objects []
      [.record (FvapiSpec.Store.Formats.Convert.recordBack root.erase)] =
      (.ok (FvapiSpec.Store.Formats.Convert.cacheBack cache),
        reads.map FvapiSpec.Store.Formats.Convert.keyBack) := loaded
  have payload := visited_record_payload hash observed.objects root.erase cache generation reads
    visited
  have agreementP : Fvapi.Store.numberAt current "number" =
      Fvapi.Store.numberAt generation "number" := by
    simpa only [FvapiProof.Store.Formats.number_equal] using agreement
  simp only [Fvapi.Store.Startup.afterCurrent, selected, loadedP, payload, agreementP,
    ne_eq, not_true_eq_false, reduceIte]

theorem postread_number (hash : Hash) (limits : Limits) (current generation : Value)
    (root : RecordRef .generation) (cache : ReadCache) (state : State)
    (payload : (Fvapi.Store.cacheWorld
      (FvapiSpec.Store.Formats.Convert.cacheBack cache)).records
        (FvapiSpec.Store.Formats.Convert.recordBack root.erase) = some generation)
    (valid : PostReadValid hash limits current root cache state) :
    numberAt current "number" = numberAt generation "number" := by
  obtain ⟨number, address, world, bound, representation⟩ := valid
  have nativeBound := FvapiProof.Store.Formats.cache_world_exact
    (FvapiSpec.Store.Formats.Convert.cacheBack cache)
  rw [FvapiProof.Store.Formats.cache_roundtrip_spec] at nativeBound
  have sameWorld := FvapiProof.Store.Formats.cache_world_unique bound nativeBound
  subst world
  obtain ⟨_, _, _, _, _, _, _, actual, found, _, _, _, generationNumber, _⟩ := representation
  have same : actual = generation := Option.some.inj (found.symm.trans payload)
  subst actual
  exact number.trans generationNumber.symm

#print axioms postread_number
#print axioms result_error
#print axioms result_ok
#print axioms visit_list_error_single
#print axioms visit_list_success_single
#print axioms record_read_value
#print axioms visit_record_value
#print axioms observed_visit_list
#print axioms after_current_reconstruct

end FvapiProof.Store.Startup
