import FvapiRef.Store.Startup
import FvapiProof.Store.Formats.Codec
import FvapiProof.Store.TraversalCache

namespace FvapiProof.Store.Startup

open FvapiSpec.Store

namespace C

abbrev error := FvapiSpec.Store.Formats.Convert.error
abbrev errorBack := FvapiSpec.Store.Formats.Convert.errorBack
abbrev hashBack := FvapiSpec.Store.Formats.Convert.hashBack
abbrev sourceBack := FvapiSpec.Store.Formats.Convert.sourceBack
abbrev key := FvapiSpec.Store.Formats.Convert.key

def event : Fvapi.Store.StartupEvent → StartupEvent
  | .beforeRead => .beforeRead | .currentRead => .currentRead
  | .objectRead value => .objectRead (key value)
  | .globalValidation => .globalValidation | .adoption => .adoption

def observations (observed : StartupObservations) : Fvapi.Store.StartupObservations := {
  beforeRead := observed.beforeRead.mapError errorBack
  current := sourceBack observed.current
  objects := fun objectKey => sourceBack (observed.objects (key objectKey))
  adoption := observed.adoption.mapError errorBack
}

def result (value : Except Fvapi.Store.ReadError Fvapi.Store.SealedRoot) :
    Except ReadError State :=
  (value.mapError error).map (fun root => FvapiSpec.StoreModel.toState root.state)

end C

/-- The real observed production startup, projected to the reviewed surface vocabulary. -/
def run (hash : Hash) (limits : Limits) (observed : StartupObservations) :
    Except ReadError State × List StartupEvent :=
  let actual := Fvapi.Store.startupObserved (C.hashBack hash)
    (FvapiSpec.StoreModel.fromLimits limits) (C.observations observed)
  (C.result actual.1, actual.2.map C.event)

def bind (base : PureSurface) : PureSurface := { base with startup := run }

theorem bind_field (base : PureSurface) : (bind base).startup = run := rfl

theorem before_error (hash : Hash) (limits : Limits) (observed : StartupObservations)
    (error : ReadError) (failed : observed.beforeRead = .error error) :
    run hash limits observed = (.error error, [.beforeRead]) := by
  simp only [run, C.observations, Fvapi.Store.startupObserved, failed, Except.mapError,
    C.result, Except.map, C.error, C.errorBack, List.map_cons, List.map_nil, C.event]
  rw [FvapiProof.Store.Formats.error_roundtrip_spec]

theorem before_error_outcome (hash : Hash) (limits : Limits) (observed : StartupObservations)
    (error : ReadError) (failed : observed.beforeRead = .error error) :
    StartupOutcome hash limits observed (.error error) [.beforeRead] :=
  StartupOutcome.beforeError failed

theorem current_read_exact (source : SourceRead) (result : Except ReadError Fvapi.Json.Value) :
    (Fvapi.Store.startupCurrent (C.sourceBack source)).mapError C.error = result ↔
      CurrentRead source result := by
  cases source with
  | missing =>
    constructor
    · intro same
      cases same
      exact CurrentRead.missing
    · intro h
      cases h
      rfl
  | wrongNode =>
    constructor
    · intro same
      cases same
      exact CurrentRead.wrongNode
    · intro h
      cases h
      rfl
  | io operation errno secondary =>
    constructor
    · intro same
      cases same
      exact CurrentRead.io
    · intro h
      cases h
      rfl
  | bytes bytes =>
    change (Fvapi.Store.decodeCurrent (FvapiSpec.StoreModel.fromBytes bytes)).mapError C.error =
      result ↔ CurrentRead _ result
    constructor
    · intro h
      exact CurrentRead.bytes ((FvapiProof.Store.Formats.decode_current_exact bytes result).mp h)
    · intro h
      cases h with
      | bytes outcome =>
        exact (FvapiProof.Store.Formats.decode_current_exact bytes result).mpr outcome

theorem current_error (hash : Hash) (limits : Limits) (observed : StartupObservations)
    (error : ReadError) (before : observed.beforeRead = .ok ())
    (failed : CurrentRead observed.current (.error error)) :
    run hash limits observed = (.error error, [.beforeRead, .currentRead]) := by
  have mapped := (current_read_exact observed.current (.error error)).mpr failed
  have decoded : Fvapi.Store.startupCurrent (C.sourceBack observed.current) =
      .error (C.errorBack error) := by
    cases actual : Fvapi.Store.startupCurrent (C.sourceBack observed.current) with
    | ok value => simp only [actual, Except.mapError] at mapped; cases mapped
    | error actualError =>
      have equal : C.error actualError = error := by
        simpa only [actual, Except.mapError, Except.error.injEq] using mapped
      rw [← equal]
      simp only [C.errorBack, C.error, FvapiProof.Store.Formats.error_roundtrip_prod]
  simp only [run, C.observations, Fvapi.Store.startupObserved, before, Except.mapError,
    decoded, C.result, Except.map, C.error, C.errorBack, List.map_cons, List.map_nil, C.event]
  rw [FvapiProof.Store.Formats.error_roundtrip_spec]

theorem current_success (source : SourceRead) (current : Fvapi.Json.Value)
    (accepted : CurrentRead source (.ok current)) :
    Fvapi.Store.startupCurrent (C.sourceBack source) = .ok current := by
  have mapped := (current_read_exact source (.ok current)).mpr accepted
  cases actual : Fvapi.Store.startupCurrent (C.sourceBack source) with
  | error _ => simp only [actual, Except.mapError] at mapped; cases mapped
  | ok value =>
    have same : value = current := by
      simpa only [actual, Except.mapError, Except.ok.injEq] using mapped
    cases same
    rfl

theorem generation_reference (root : RecordRef .generation) :
    Fvapi.Store.objectRefOf (refValue root.erase) =
      some (.record (FvapiSpec.Store.Formats.Convert.recordBack root.erase)) := by
  cases root
  simp [refValue, jsonObject, Fvapi.Store.objectRefOf, Fvapi.Store.member,
    RecordRef.erase, kindName, Fvapi.Store.kindOfName,
    FvapiSpec.Store.Formats.Convert.recordBack, FvapiSpec.Store.Formats.Convert.kindBack,
    FvapiSpec.Store.Formats.Convert.digestBack, List.mergeSort]
  decide

theorem closure_error (hash : Hash) (limits : Limits) (observed : StartupObservations)
    (current : Fvapi.Json.Value) (root : RecordRef .generation) (error : ReadError)
    (reads : List ObjectKey) (before : observed.beforeRead = .ok ())
    (control : CurrentRead observed.current (.ok current))
    (reference : field current "generation" = refValue root.erase)
    (failed : Visit hash observed.objects [] (.record root.erase) (.error error) reads) :
    run hash limits observed = (.error error,
      [.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead) := by
  have decoded := current_success observed.current current control
  have selected : Fvapi.Store.objectRefOf (Fvapi.Store.field current "generation") =
      some (.record (FvapiSpec.Store.Formats.Convert.recordBack root.erase)) := by
    rw [← FvapiProof.Store.Formats.field_equal, reference]
    exact generation_reference root
  have visited := (FvapiProof.Store.Traversal.visit_list_back_exact hash observed.objects []
    [.record root.erase] (.error error) reads).mpr (VisitList.firstError failed)
  have actual : Fvapi.Store.visitList (C.hashBack hash) (C.observations observed).objects []
      [.record (FvapiSpec.Store.Formats.Convert.recordBack root.erase)] =
      (.error (C.errorBack error), reads.map FvapiSpec.Store.Formats.Convert.keyBack) := by
    exact visited
  have after : Fvapi.Store.Startup.afterCurrent (C.hashBack hash)
      (FvapiSpec.StoreModel.fromLimits limits) current (C.observations observed).objects =
      (.error (C.errorBack error), reads.map FvapiSpec.Store.Formats.Convert.keyBack, false) := by
    simp only [Fvapi.Store.Startup.afterCurrent, selected, actual]
  have beforeP : (C.observations observed).beforeRead = .ok () := by
    simp only [C.observations, before, Except.mapError]
  have decodedP : Fvapi.Store.startupCurrent (C.observations observed).current = .ok current :=
    decoded
  unfold run
  simp only [Fvapi.Store.startupObserved, beforeP, decodedP, after]
  simp only [C.result, Except.mapError, Except.map, Bool.false_eq_true, reduceIte,
    List.append_nil, List.map_append, C.error, C.errorBack,
    FvapiProof.Store.Formats.error_roundtrip_spec, List.map_cons, List.map_nil, C.event,
    List.map_map, Function.comp_def, C.key, FvapiProof.Store.Formats.key_roundtrip_spec]

#print axioms before_error
#print axioms before_error_outcome
#print axioms current_read_exact
#print axioms current_error
#print axioms current_success
#print axioms generation_reference
#print axioms closure_error

end FvapiProof.Store.Startup
