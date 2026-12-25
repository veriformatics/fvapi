import FvapiProof.Store.Startup
import FvapiProof.Store.Formats.Cache

namespace FvapiProof.Store.Startup

open FvapiSpec.Store Fvapi.Json

theorem record_envelope_of_read (hash : Hash) (reference : AnyRecordRef) (bytes : Bytes)
    (payload : Value)
    (accepted : ObjectRead hash (.record reference) (.bytes bytes)
      (.ok (.record reference.kind payload))) :
    EnvelopeOutcome reference.kind bytes (.ok payload) := by
  generalize equal : (Except.ok (ObjectValue.record reference.kind payload) :
    Except ReadError ObjectValue) = output at accepted
  cases accepted with
  | invalid _ => cases equal
  | length _ _ => cases equal
  | digest _ _ _ => cases equal
  | blob same _ _ _ => cases same
  | @record actual actualBytes result same valid length digest outcome =>
    cases same
    cases result with
    | error error => simp only [Except.map] at equal; cases equal
    | ok value =>
      simp only [Except.map, Except.ok.injEq, ObjectValue.record.injEq] at equal
      cases equal.2
      exact outcome

theorem visited_record_payload (hash : Hash) (observed : ObjectObservations)
    (reference : AnyRecordRef) (cache : ReadCache) (payload : Value) (reads : List ObjectKey)
    (accepted : Visit hash observed [] (.record reference)
      (.ok (cache, .record reference.kind payload)) reads) :
    (Fvapi.Store.cacheWorld (FvapiSpec.Store.Formats.Convert.cacheBack cache)).records
      (FvapiSpec.Store.Formats.Convert.recordBack reference) = some payload := by
  obtain ⟨bytes, found, read⟩ :=
    FvapiProof.Store.Traversal.visit_cached_read hash observed [] cache _ _ reads accepted
  have bound := FvapiProof.Store.Formats.cache_world_exact
    (FvapiSpec.Store.Formats.Convert.cacheBack cache)
  rw [FvapiProof.Store.Formats.cache_roundtrip_spec] at bound
  apply (bound.2 reference payload).mpr
  refine ⟨bytes, ?_, record_envelope_of_read hash reference bytes payload read⟩
  rw [bound.1]
  exact found

theorem run_after_error (hash : Hash) (limits : Limits) (observed : StartupObservations)
    (current : Value) (error : ReadError) (reads : List ObjectKey) (checked : Bool)
    (before : observed.beforeRead = .ok ())
    (control : CurrentRead observed.current (.ok current))
    (after : Fvapi.Store.Startup.afterCurrent (C.hashBack hash)
      (FvapiSpec.StoreModel.fromLimits limits) current (C.observations observed).objects =
      (.error (C.errorBack error), reads.map FvapiSpec.Store.Formats.Convert.keyBack, checked)) :
    run hash limits observed = (.error error,
      [.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++
        (if checked then [.globalValidation] else [])) := by
  have beforeP : (C.observations observed).beforeRead = .ok () := by
    simp only [C.observations, before, Except.mapError]
  have decodedP : Fvapi.Store.startupCurrent (C.observations observed).current = .ok current :=
    current_success observed.current current control
  unfold run
  cases checked <;>
    simp only [Fvapi.Store.startupObserved, beforeP, decodedP, after, C.result,
      Except.mapError, Except.map, Bool.false_eq_true, reduceIte, List.append_nil,
      List.map_append, C.error, C.errorBack, FvapiProof.Store.Formats.error_roundtrip_spec,
      List.map_cons, List.map_nil, C.event, List.map_map, Function.comp_def, C.key,
      FvapiProof.Store.Formats.key_roundtrip_spec]

theorem number_error (hash : Hash) (limits : Limits) (observed : StartupObservations)
    (current generation : Value) (root : RecordRef .generation) (cache : ReadCache)
    (reads : List ObjectKey) (before : observed.beforeRead = .ok ())
    (control : CurrentRead observed.current (.ok current))
    (reference : field current "generation" = refValue root.erase)
    (visited : Visit hash observed.objects [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads)
    (mismatch : numberAt current "number" ≠ numberAt generation "number") :
    run hash limits observed = (.error (.corrupt .current),
      [.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++ [.globalValidation]) := by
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
  have mismatchP : Fvapi.Store.numberAt current "number" ≠
      Fvapi.Store.numberAt generation "number" := by
    simpa only [FvapiProof.Store.Formats.number_equal] using mismatch
  apply run_after_error hash limits observed current (.corrupt .current) reads true before control
  simp only [Fvapi.Store.Startup.afterCurrent, selected, loadedP, payload, mismatchP,
    ne_eq, not_false_eq_true, reduceIte]
  rfl

#print axioms record_envelope_of_read
#print axioms visited_record_payload
#print axioms run_after_error
#print axioms number_error

end FvapiProof.Store.Startup
