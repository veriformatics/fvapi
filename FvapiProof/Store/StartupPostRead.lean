import FvapiProof.Store.StartupWrapper

open private Fvapi.Store.Startup.reconstruct from FvapiRef.Store.Startup

namespace FvapiProof.Store.Startup

open FvapiSpec.Store Fvapi.Json

/-- Proof decomposition only. The whole StartupExactFor claim must discharge this component. -/
inductive Reconstructed (hash : Hash) (limits : Limits) (current : Value)
    (root : RecordRef .generation) (cache : ReadCache) : Except ReadError State → Prop
  | valid {state : State} : PostReadValid hash limits current root cache state →
      Reconstructed hash limits current root cache (.ok state)
  | invalid : (∀ state, ¬ PostReadValid hash limits current root cache state) →
      Reconstructed hash limits current root cache (.error (.corrupt .graph))

def reconstructionResult (hash : Hash) (limits : Limits) (current generation : Value)
    (root : RecordRef .generation) (cache : ReadCache) (reads : List ObjectKey) :
    Except ReadError State :=
  C.result (Fvapi.Store.Startup.reconstruct (C.hashBack hash)
    (FvapiSpec.StoreModel.fromLimits limits) current generation
    (FvapiSpec.Store.Formats.Convert.recordBack root.erase)
    (FvapiSpec.Store.Formats.Convert.cacheBack cache)
    (reads.map FvapiSpec.Store.Formats.Convert.keyBack))

def ReconstructionExact : Prop :=
  ∀ (hash : Hash) (limits : Limits) (observed : StartupObservations)
    (current generation : Value) (root : RecordRef .generation) (cache : ReadCache)
    (reads : List ObjectKey) (result : Except ReadError State), limits.Valid →
    CurrentRead observed.current (.ok current) →
    field current "generation" = refValue root.erase →
    Visit hash observed.objects [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads →
    numberAt current "number" = numberAt generation "number" →
    (reconstructionResult hash limits current generation root cache reads = result ↔
      Reconstructed hash limits current root cache result)

theorem run_valid_postread (correct : ReconstructionExact) (hash : Hash) (limits : Limits)
    (observed : StartupObservations) (current generation : Value) (root : RecordRef .generation)
    (cache : ReadCache) (reads : List ObjectKey) (state : State) (limitsValid : limits.Valid)
    (before : observed.beforeRead = .ok ())
    (control : CurrentRead observed.current (.ok current))
    (reference : field current "generation" = refValue root.erase)
    (visited : Visit hash observed.objects [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads)
    (postread : PostReadValid hash limits current root cache state) :
    run hash limits observed = (observed.adoption.map (fun _ => state),
      [.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++
        [.globalValidation, .adoption]) := by
  have payload := visited_record_payload hash observed.objects root.erase cache generation reads
    visited
  have agreement := postread_number hash limits current generation root cache state payload postread
  have mapped := (correct hash limits observed current generation root cache reads (.ok state)
    limitsValid control reference visited agreement).mpr (Reconstructed.valid postread)
  obtain ⟨native, accepted, same⟩ := (result_ok _ state).mp mapped
  have after := after_current_reconstruct hash limits observed current generation root cache reads
    reference visited agreement
  rw [accepted] at after
  have executed := run_after_success hash limits observed current native reads before control after
  simpa only [same] using executed

theorem run_invalid_postread (correct : ReconstructionExact) (hash : Hash) (limits : Limits)
    (observed : StartupObservations) (current generation : Value) (root : RecordRef .generation)
    (cache : ReadCache) (reads : List ObjectKey) (limitsValid : limits.Valid)
    (before : observed.beforeRead = .ok ())
    (control : CurrentRead observed.current (.ok current))
    (reference : field current "generation" = refValue root.erase)
    (visited : Visit hash observed.objects [] (.record root.erase)
      (.ok (cache, .record .generation generation)) reads)
    (agreement : numberAt current "number" = numberAt generation "number")
    (postread : ∀ state, ¬ PostReadValid hash limits current root cache state) :
    run hash limits observed = (.error (.corrupt .graph),
      [.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++ [.globalValidation]) := by
  have mapped := (correct hash limits observed current generation root cache reads
    (.error (.corrupt .graph)) limitsValid control reference visited agreement).mpr
      (Reconstructed.invalid postread)
  have rejected := (result_error _ (.corrupt .graph)).mp mapped
  have after := after_current_reconstruct hash limits observed current generation root cache reads
    reference visited agreement
  rw [rejected] at after
  exact run_after_error hash limits observed current (.corrupt .graph) reads true before control
    after

/-- Wrapper assembly only; ReconstructionExact remains an explicit proof obligation. -/
theorem run_exact (correct : ReconstructionExact) (hash : Hash) (limits : Limits)
    (observed : StartupObservations) (result : Except ReadError State)
    (trace : List StartupEvent) (limitsValid : limits.Valid) :
    run hash limits observed = (result, trace) ↔
      StartupOutcome hash limits observed result trace := by
  constructor
  · intro execution
    cases before : observed.beforeRead with
    | error error =>
      rw [before_error hash limits observed error before] at execution
      cases execution
      exact StartupOutcome.beforeError before
    | ok value =>
      cases value
      have control := (current_read_exact observed.current
        ((Fvapi.Store.startupCurrent (C.sourceBack observed.current)).mapError C.error)).mp rfl
      cases decoded : Fvapi.Store.startupCurrent (C.sourceBack observed.current) with
      | error error =>
        simp only [decoded, Except.mapError] at control
        rw [current_error hash limits observed (C.error error) before control] at execution
        cases execution
        exact StartupOutcome.currentError before control
      | ok current =>
        simp only [decoded, Except.mapError] at control
        obtain ⟨root, reference, _⟩ := current_generation observed.current current control
        cases loadedAt : Fvapi.Store.visitList (C.hashBack hash)
            (C.observations observed).objects []
            [.record (FvapiSpec.Store.Formats.Convert.recordBack root.erase)] with
        | mk loaded reads =>
          have listTrace := observed_visit_list hash observed root loaded reads loadedAt
          cases loaded with
          | error error =>
            simp only [Except.mapError, Except.map] at listTrace
            have failed := visit_list_error_single hash observed.objects (.record root.erase)
              (C.error error) (reads.map C.key) listTrace
            rw [closure_error hash limits observed current root (C.error error) (reads.map C.key)
              before control reference failed] at execution
            cases execution
            exact StartupOutcome.closureError before control reference failed
          | ok cache =>
            simp only [Except.mapError, Except.map] at listTrace
            obtain ⟨value, visited⟩ := visit_list_success_single hash observed.objects
              (.record root.erase) (FvapiSpec.Store.Formats.Convert.cache cache) (reads.map C.key)
              listTrace
            obtain ⟨generation, same⟩ := visit_record_value hash observed.objects root.erase
              (FvapiSpec.Store.Formats.Convert.cache cache) value (reads.map C.key) visited
            cases same
            by_cases agreement : numberAt current "number" = numberAt generation "number"
            · have classified := (correct hash limits observed current generation root
                (FvapiSpec.Store.Formats.Convert.cache cache) (reads.map C.key)
                (reconstructionResult hash limits current generation root
                  (FvapiSpec.Store.Formats.Convert.cache cache) (reads.map C.key))
                limitsValid control reference visited agreement).mp rfl
              generalize mappedAt : reconstructionResult hash limits current generation root
                (FvapiSpec.Store.Formats.Convert.cache cache) (reads.map C.key) = mapped
                at classified
              cases classified with
              | @valid state postread =>
                have actual := run_valid_postread correct hash limits observed current generation
                  root
                  (FvapiSpec.Store.Formats.Convert.cache cache) (reads.map C.key) state limitsValid
                  before control reference visited postread
                cases adopted : observed.adoption with
                | error error =>
                  simp only [adopted, Except.map] at actual
                  rw [actual] at execution
                  cases execution
                  exact StartupOutcome.adoptionError before control reference visited postread
                    adopted
                | ok value =>
                  cases value
                  simp only [adopted, Except.map] at actual
                  rw [actual] at execution
                  cases execution
                  exact StartupOutcome.ok before control reference visited postread adopted
              | invalid postread =>
                have actual := run_invalid_postread correct hash limits observed current generation
                  root
                  (FvapiSpec.Store.Formats.Convert.cache cache) (reads.map C.key) limitsValid
                  before control reference visited agreement postread
                rw [actual] at execution
                cases execution
                exact StartupOutcome.graphError before control reference visited agreement postread
            · rw [number_error hash limits observed current generation root
                (FvapiSpec.Store.Formats.Convert.cache cache) (reads.map C.key)
                before control reference visited agreement] at execution
              cases execution
              exact StartupOutcome.numberError before control reference visited agreement
  · intro outcome
    cases outcome with
    | beforeError before => exact before_error hash limits observed _ before
    | currentError before failed => exact current_error hash limits observed _ before failed
    | @closureError current root error reads before control reference failed =>
      exact closure_error hash limits observed current root error reads before control reference
        failed
    | @numberError current generation root cache reads before control reference visited mismatch =>
      exact number_error hash limits observed current generation root cache reads before control
        reference visited mismatch
    | @graphError current generation root cache reads before control reference visited agreement
        bad =>
      exact run_invalid_postread correct hash limits observed current generation root cache reads
        limitsValid before control reference visited agreement bad
    | @adoptionError current generation root cache state reads error before control reference
        visited postread failure =>
      simpa only [failure, Except.map] using run_valid_postread correct hash limits observed current
        generation root cache reads state limitsValid before control reference visited postread
    | @ok current generation root cache state reads before control reference visited postread
        adopted =>
      simpa only [adopted, Except.map] using run_valid_postread correct hash limits observed current
        generation root cache reads state limitsValid before control reference visited postread

theorem startup_exact_of_reconstruction (correct : ReconstructionExact) (base : PureSurface) :
    StartupExactFor (bind base) := run_exact correct

#print axioms startup_exact_of_reconstruction
#print axioms run_valid_postread
#print axioms run_invalid_postread

end FvapiProof.Store.Startup
