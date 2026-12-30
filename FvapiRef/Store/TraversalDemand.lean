import Fvapi.Store.TraversalDemand

namespace Fvapi.Store

open Fvapi.Json

/-- `acquired` is a partial view of `observed`. -/
def Agrees (acquired : ObjectKey → Option SourceRead) (observed : ObjectObservations) : Prop :=
  ∀ key source, acquired key = some source → observed key = source

/-! ### What the walk keeps of a record -/

theorem decodePayload_field {kind : Kind} {value payload : Value}
    (decoded : decodePayload kind value = .ok payload) : payload = field value "payload" := by
  unfold decodePayload at decoded
  repeat' split at decoded
  all_goals cases decoded
  rfl

/-- An own record's payload is its envelope's, whatever else the envelope was checked for. -/
theorem Opening.ownRecord_envelope {bytes : Bytes} {kind : Kind} {payload : Value}
    (own : Opening.ownRecord bytes = some (kind, payload)) :
    ∃ envelope, Fvapi.Json.decode bytes = .ok envelope ∧ payload = field envelope "payload" := by
  unfold Opening.ownRecord at own
  cases parsed : Fvapi.Json.decode bytes with
  | error error => simp [parsed] at own
  | ok envelope =>
    simp only [parsed] at own
    split at own
    · cases named : kindOfName (textAt envelope "kind") with
      | none => simp [named] at own
      | some found =>
        simp only [named] at own
        cases read : decodePayload found envelope with
        | error error => simp [read] at own
        | ok value =>
          simp only [read, Option.some.injEq, Prod.mk.injEq] at own
          exact ⟨envelope, rfl, own.2 ▸ decodePayload_field read⟩
    · cases own

theorem Known.recordOf_eq (known : Option Known) (bytes : Bytes) :
    Known.recordOf known bytes = Opening.ownRecord bytes := by
  unfold Known.recordOf
  cases known with
  | none => rfl
  | some seen =>
    dsimp only
    split
    · rename_i same
      obtain ⟨payload, own⟩ := seen.own
      rw [same] at own
      obtain ⟨envelope, parsed, held⟩ := Opening.ownRecord_envelope own
      rw [own, parsed, held]
    · rfl

theorem readKept_value (hash : Hash) (reference : ObjectRef) (source : SourceRead) :
    (readKept hash reference source).map Prod.fst = readObject hash reference source := by
  unfold readKept
  split
  · rename_i error read
    rw [read]
    rfl
  · rename_i bytes read
    rw [read]
    rfl
  · rename_i kind payload read
    split <;> (rw [read]; rfl)

theorem decode_of_own {bytes : Bytes} {kind : Kind} {payload : Value}
    (own : Opening.ownRecord bytes = some (kind, payload)) :
    decodeRecord kind bytes = .ok payload := by
  unfold Opening.ownRecord at own
  unfold decodeRecord
  cases parsed : Fvapi.Json.decode bytes with
  | error error => simp [parsed] at own
  | ok envelope =>
    simp only [parsed] at own ⊢
    split at own
    · rename_i generic
      cases named : kindOfName (textAt envelope "kind") with
      | none => simp [named] at own
      | some found =>
        simp only [named] at own
        cases read : decodePayload found envelope with
        | error error => simp [read] at own
        | ok value =>
          simp only [read, Option.some.injEq, Prod.mk.injEq] at own
          obtain ⟨rfl, rfl⟩ := own
          simp only [generic, ↓reduceIte, read]
    · cases own

theorem accepts_read {known : Option Known} {hash : Hash} {reference : ObjectRef}
    {bytes : Bytes} (again : Known.accepts known hash reference bytes = true) :
    ∃ value, readObject hash reference (.bytes bytes) = .ok value := by
  unfold Known.accepts at again
  cases known with
  | none => cases again
  | some seen =>
    cases reference with
    | blob blob => cases again
    | record record =>
      obtain ⟨same, kind, valid, length, digest⟩ := of_decide_eq_true again
      obtain ⟨payload, own⟩ := seen.own
      have decoded := decode_of_own own
      rw [same, kind] at decoded
      refine ⟨.record record.kind payload, ?_⟩
      unfold readObject
      simp only [valid, not_true_eq_false, ↓reduceIte]
      rw [ite_eq_right (by simpa [ObjectRef.bytes] using length),
        ite_eq_right (by simpa [ObjectRef.digest] using digest), decoded]
      rfl

theorem FastCache.recheckKept_eq (cache : FastCache) (kept : Array (Option Known))
    (hash : Hash) (reference : ObjectRef) (bytes : Bytes) :
    cache.recheckKept kept hash reference bytes = cache.recheck hash reference bytes := by
  unfold FastCache.recheckKept
  dsimp only
  split
  · rename_i seen
    unfold FastCache.recheck
    simp only [seen, ↓reduceIte]
  · rename_i unseen
    split
    · rename_i again
      obtain ⟨value, read⟩ := accepts_read again
      unfold FastCache.recheck
      simp only [unseen, ↓reduceIte, read]
    · rfl

theorem readKept_error {hash : Hash} {reference : ObjectRef} {source : SourceRead}
    {error : ReadError} (kept : readKept hash reference source = .error error) :
    readObject hash reference source = .error error := by
  rw [← readKept_value, kept]
  rfl

theorem readKept_ok {hash : Hash} {reference : ObjectRef} {source : SourceRead}
    {pair : ObjectValue × Option Known} (kept : readKept hash reference source = .ok pair) :
    readObject hash reference source = .ok pair.1 := by
  rw [← readKept_value, kept]
  rfl

theorem readKept_refused {hash : Hash} {reference : ObjectRef} {source : SourceRead}
    {error : ReadError} (read : readObject hash reference source = .error error) :
    readKept hash reference source = .error error := by
  cases kept : readKept hash reference source with
  | error other =>
    rw [readKept_error kept] at read
    cases read
    rfl
  | ok pair =>
    rw [readKept_ok kept] at read
    cases read

/-! ### The walk -/

/-- A finished run is `target`; a suspension keeps it: `traverseFast` from the frozen state
under any agreeing `observed` reaches the same `target`. -/
def TraversalStep.Sound (hash : Hash) (acquired : ObjectKey → Option SourceRead)
    (observed : ObjectObservations) (target : Except ReadError FastCache × List ObjectKey) :
    TraversalStep → Prop
  | .done result _ => result = target
  | .need key state => acquired key = none ∧
      traverseFast hash observed state.fuel state.cache state.tasks state.readsRev = target

theorem traverseUntil_sound (hash : Hash) (acquired : ObjectKey → Option SourceRead)
    (observed : ObjectObservations) (agree : Agrees acquired observed) (fuel : Nat)
    (cache : FastCache) (kept : Array (Option Known)) (tasks : List VisitTask)
    (readsRev : List ObjectKey) :
    (traverseUntil hash acquired fuel cache kept tasks readsRev).Sound hash acquired observed
      (traverseFast hash observed fuel cache tasks readsRev) := by
  match tasks with
  | [] =>
    unfold traverseUntil
    rw [traverseFast]
    rfl
  | .finish key :: rest =>
    unfold traverseUntil
    rw [traverseFast]
    exact traverseUntil_sound hash acquired observed agree fuel (cache.blacken key) kept rest
      readsRev
  | .enter reference :: rest =>
    by_cases valid : reference.Valid
    · cases hc : cache.find? (objectKey reference) with
      | some entry =>
        unfold traverseUntil
        rw [traverseFast]
        simp only [valid, not_true_eq_false, ↓reduceIte, hc, FastCache.recheckKept_eq]
        cases cache.recheck hash reference entry.bytes with
        | error => rfl
        | ok next =>
          dsimp only
          by_cases gray : entry.shade = .gray
          · simp only [gray, ↓reduceIte]
            rfl
          · simp only [gray, ↓reduceIte]
            exact traverseUntil_sound hash acquired observed agree fuel next kept rest readsRev
      | none =>
        cases ha : acquired (objectKey reference) with
        | none =>
          unfold traverseUntil
          simp only [valid, not_true_eq_false, ↓reduceIte, hc, ha]
          exact ⟨ha, rfl⟩
        | some source =>
          have same := agree _ _ ha
          unfold traverseUntil
          rw [traverseFast]
          simp only [valid, not_true_eq_false, ↓reduceIte, hc, ha]
          rw [same]
          cases read : readKept hash reference source with
          | error error =>
            rw [readKept_error read]
            rfl
          | ok pair =>
            obtain ⟨value, record⟩ := pair
            rw [readKept_ok read]
            dsimp only
            cases source with
            | bytes bytes =>
              match fuel with
              | 0 => rfl
              | remaining + 1 =>
                exact traverseUntil_sound hash acquired observed agree remaining
                  (cache.push (objectKey reference) bytes) (kept.push record)
                  ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                  (objectKey reference :: readsRev)
            | missing => rfl
            | wrongNode => rfl
            | io => rfl
    · unfold traverseUntil
      rw [traverseFast]
      simp only [valid, not_false_eq_true, ↓reduceIte]
      rfl
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

end Fvapi.Store
