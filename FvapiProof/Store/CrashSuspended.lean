import FvapiProof.Json.Emit
import FvapiProof.Json.Size
import FvapiProof.Store.K2Covered
import FvapiProof.Store.Opening
import FvapiProof.Store.Formats.Bounds
import FvapiProof.Store.StartupExact
import FvapiSpec.StoreRecovery

/-! U4B, B5: what an opening under way waits for (contract `docs/contracts/U4B-native.md` § 4, O4):
the next object that it has not read, by its reference; a file that is too long for what it is read
for ends it; read to its end, it is the reviewed opening of what the file system holds. -/
namespace FvapiProof.Store.CrashSuspended

open Fvapi.Store
open FvapiSpec.Store.Formats (Convert.hash Convert.key Convert.sourceBack)
open FvapiSpec.StoreModel (toBytes toState toLimits)

/-- What a suspended traversal stands at: an object by its reference, not read yet. -/
def Waits (acquired : ObjectKey → Option SourceRead) (key : ObjectKey) (state : TraversalState) :
    Prop :=
  ∃ reference rest, state.tasks = .enter reference :: rest ∧ reference.Valid ∧
    objectKey reference = key ∧ state.cache.find? key = none ∧ acquired key = none

theorem until_waits {hash : Hash} {acquired : ObjectKey → Option SourceRead} {key : ObjectKey}
    {state : TraversalState} (fuel : Nat) (cache : FastCache) (kept : Array (Option Known))
    (tasks : List VisitTask) (readsRev : List ObjectKey)
    (step : traverseUntil hash acquired fuel cache kept tasks readsRev = .need key state) :
    Waits acquired key state := by
  match tasks with
  | [] => unfold traverseUntil at step; cases step
  | .finish done :: rest =>
    unfold traverseUntil at step
    exact until_waits fuel (cache.blacken done) kept rest readsRev step
  | .enter reference :: rest =>
    unfold traverseUntil at step
    by_cases valid : reference.Valid
    case neg => simp only [valid, not_false_eq_true, ↓reduceIte] at step; cases step
    simp only [valid, not_true_eq_false, ↓reduceIte] at step
    cases known : cache.find? (objectKey reference) with
    | some entry =>
      simp only [known] at step
      cases again : cache.recheckKept kept hash reference entry.bytes with
      | error => simp only [again] at step; cases step
      | ok next =>
        simp only [again] at step
        by_cases gray : entry.shade = .gray
        · simp only [gray, ↓reduceIte] at step; cases step
        · simp only [gray, ↓reduceIte] at step
          exact until_waits fuel next kept rest readsRev step
    | none =>
      simp only [known] at step
      cases has : acquired (objectKey reference) with
      | none =>
        simp only [has] at step
        cases step
        exact ⟨reference, rest, rfl, valid, rfl, known, has⟩
      | some source =>
        simp only [has] at step
        cases read : readKept hash reference source with
        | error => simp only [read] at step; cases step
        | ok pair =>
          obtain ⟨value, record⟩ := pair
          simp only [read] at step
          cases source with
          | bytes bytes =>
            cases fuel with
            | zero => simp only at step; cases step
            | succ remaining =>
              exact until_waits remaining (cache.push (objectKey reference) bytes)
                (kept.push record)
                ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                (objectKey reference :: readsRev) step
          | missing => simp only at step; cases step
          | wrongNode => simp only at step; cases step
          | io => simp only at step; cases step
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

variable {hash : Hash} {limits : Limits} {acquired : ObjectKey → Option SourceRead}
  {key : ObjectKey} {current : Bytes}

theorem resume_waits {suspended later : StartupSuspended}
    (step : startupResume hash limits acquired suspended = .need key later) :
    Waits acquired key later.traversal := by
  unfold startupResume at step
  split at step
  · next found =>
    cases step
    exact until_waits _ _ _ _ _ found
  · cases step

theorem begin_waits {later : StartupSuspended}
    (step : startupBegin hash limits current acquired = .need key later) :
    Waits acquired key later.traversal := by
  unfold startupBegin at step
  split at step
  · cases step
  · split at step
    · exact resume_waits step
    · cases step

/-- An object that is not as long as its reference says ends the opening. -/
theorem wrong_length {suspended : StartupSuspended} {reference : ObjectRef}
    {rest : List VisitTask} {bytes : Bytes}
    (tasks : suspended.traversal.tasks = .enter reference :: rest) (valid : reference.Valid)
    (new : suspended.traversal.cache.find? (objectKey reference) = none)
    (has : acquired (objectKey reference) = some (.bytes bytes))
    (wrong : bytes.size ≠ reference.bytes) :
    ∃ error reads, openingResume hash limits acquired suspended = .done (.error error, reads) := by
  have refused : readKept hash reference (.bytes bytes) = .error (.corrupt .length) :=
    readKept_refused (by
      simp only [readObject, valid, not_true_eq_false, ↓reduceIte, wrong, ne_eq,
        not_false_eq_true])
  unfold openingResume traverseUntil
  rw [tasks]
  simp only [valid, not_true_eq_false, ↓reduceIte, new, has, refused]
  exact ⟨_, _, rfl⟩

/-- What an opening that ends well still asks for is there, as long as its reference says. -/
theorem wanted_there {suspended : StartupSuspended} {reference : ObjectRef}
    {rest : List VisitTask} {observed : ObjectObservations} {sealed : SealedRoot}
    {reads : List ObjectKey}
    (tasks : suspended.traversal.tasks = .enter reference :: rest) (valid : reference.Valid)
    (new : suspended.traversal.cache.find? (objectKey reference) = none)
    (ends : suspended.target hash limits observed = (.ok sealed, reads)) :
    ∃ bytes, observed (objectKey reference) = .bytes bytes ∧ bytes.size = reference.bytes := by
  unfold StartupSuspended.target at ends
  rw [tasks, traverseFast] at ends
  simp only [valid, not_true_eq_false, ↓reduceIte, new] at ends
  cases source : observed (objectKey reference) with
  | bytes bytes =>
    refine ⟨bytes, rfl, ?_⟩
    by_cases size : bytes.size = reference.bytes
    · exact size
    · simp only [source, readObject, valid, size, not_true_eq_false, ↓reduceIte, ne_eq,
        not_false_eq_true] at ends
      cases ends
  | _ =>
    simp only [source, readObject, valid, not_true_eq_false, ↓reduceIte] at ends
    cases ends

/-- No CURRENT is longer than what it is read for. -/
theorem current_fits {value : Fvapi.Json.Value} (is : decodeCurrent current = .ok value) :
    current.size ≤ currentBound := by
  unfold decodeCurrent at is
  split at is
  · cases is
  · split at is
    · next good =>
      have shape := Formats.current_schema ▸ (Formats.schema_exact currentSchema _).mp good.2
      have short := Formats.schema_length_bound _ _ (by decide) shape
      rw [← FvapiProof.Json.Emit.print_text, ← good.1] at short
      exact Nat.le_trans short (by decide +kernel)
    · cases is

theorem printed_some {value : Fvapi.Json.Value} (is : Denotes currentSchema value) :
    Fvapi.Json.print value ≠ .empty := by
  intro none
  have size : Fvapi.Json.printSize value = 0 :=
    (FvapiProof.Json.Size.printSize_eq value).trans (congrArg ByteArray.size none)
  cases value with
  | obj members => unfold Fvapi.Json.printSize at size; omega
  | _ => simp [currentSchema, Denotes] at is

/-- No CURRENT is empty. -/
theorem no_current : ∃ error, openingBegin hash limits .empty acquired = .done (.error error, [])
    := by
  unfold openingBegin
  cases decoded : decodeCurrent .empty with
  | error error => exact ⟨error, rfl⟩
  | ok value =>
    exfalso
    unfold decodeCurrent at decoded
    split at decoded
    · cases decoded
    · split at decoded
      · next good => exact printed_some good.2 good.1.symm
      · cases decoded

/-- What a store's files say, as the shipped opening asks for them. -/
def seen (image : FvapiSpec.Store.Image) (root : Nat) : ObjectObservations := fun key =>
  Convert.sourceBack (FvapiSpec.StoreNative.content image root
    (FvapiSpec.StoreNative.keyComponents (Convert.key key)))

theorem observed_ran {observed : StartupObservations} {sealed : SealedRoot}
    {reads : List ObjectKey} (before : observed.beforeRead = .ok ())
    (adoption : observed.adoption = .ok ()) (is : observed.current = .bytes current)
    (opened : startup hash limits current observed.objects = (.ok sealed, reads)) :
    ∃ events, startupObserved hash limits observed = (.ok sealed, events) := by
  unfold startup at opened
  unfold startupObserved
  simp only [before, is, startupCurrent]
  cases decoded : decodeCurrent current with
  | error => rw [decoded] at opened; cases opened
  | ok value =>
    rw [decoded] at opened
    dsimp only at opened ⊢
    rcases after : Startup.afterCurrent hash limits value observed.objects with
      ⟨result, visited, checked⟩
    rw [after] at opened
    cases opened
    exact ⟨_, by simp only [adoption]; rfl⟩

/-- The shipped opening over what a file system holds is the reviewed one. -/
theorem opens_startup {image : FvapiSpec.Store.Image} {root : Nat} {sealed : SealedRoot}
    {reads : List ObjectKey} (furnished : FvapiSpec.StoreNative.furnished image root = true)
    (is : FvapiSpec.StoreNative.content image root ["CURRENT"] = .bytes (toBytes current))
    (opened : startup hash limits current (seen image root) = (.ok sealed, reads)) :
    FvapiSpec.StoreNative.Opens (Convert.hash hash) (toLimits limits) root image
      (.ok (toState sealed.state)) := by
  obtain ⟨value, generation, cache, selected, all⟩ :=
    FvapiProof.Store.K2Covered.startup_opened opened
  have valid : (toLimits limits).Valid :=
    (FvapiProof.Store.StartupSound.reconstruct_ok all.reconstructed).limitsValid
  obtain ⟨events, ran⟩ := observed_ran (observed := FvapiProof.Store.Startup.C.observations
    (FvapiSpec.StoreNative.offered root image)) (current := current)
    (by simp [FvapiProof.Store.Startup.C.observations, FvapiSpec.StoreNative.offered, furnished,
      Except.mapError])
    rfl (by
      show Convert.sourceBack (FvapiSpec.StoreNative.content image root ["CURRENT"]) = _
      rw [is]
      exact congrArg SourceRead.bytes (FvapiSpec.StoreModel.bytesRoundTrip current)) opened
  refine ⟨events.map FvapiProof.Store.Startup.C.event,
    (FvapiProof.Store.Startup.run_exact FvapiProof.Store.StartupExact.reconstruction_exact _ _ _
      _ _ valid).mp ?_⟩
  unfold FvapiProof.Store.Startup.run
  simp only [FvapiProof.Store.Startup.C.hashBack, FvapiProof.Store.Formats.hash_roundtrip_prod,
    FvapiSpec.StoreModel.limitsRoundTrip, ran]
  rfl

end FvapiProof.Store.CrashSuspended
