import FvapiProof.Store.StartupErrors
import FvapiProof.Store.StartupCongruence
import FvapiProof.Store.StartupWitness
import FvapiProof.Store.StartupProject

open private Fvapi.Store.typedProposal from Fvapi.Store.Apply
open private Fvapi.Store.Startup.historyValues from Fvapi.Store.Startup

/-! S3 completeness: a post-read-valid state is the one startup reconstructs. -/
namespace FvapiProof.Store.StartupComplete

open FvapiSpec.Store FvapiSpec.StoreModel FvapiProof.Store.Model

/-- C3c: the reviewed accepted step is the typed replay step (Apply is functional; the private
projection is exact). -/
theorem replayTyped_complete {before : Fvapi.Store.State} {command : Fvapi.Store.Command}
    {facts : Fvapi.Store.Facts} {next : State} {result : Result}
    (valid : (toState before).Valid) (factsValid : (toFacts facts).Valid)
    (applied : Apply structuralPolicy (toState before) (toCommand command) (toFacts facts) next
      (.ok result)) :
    ∃ production, Fvapi.Store.replayTyped before command facts = some production ∧
      toState production = next := by
  unfold Fvapi.Store.replayTyped
  rcases computed : Fvapi.Store.typedProposal Fvapi.Store.structuralPolicy before command facts
    with ⟨proposal, output, remaining⟩
  have calculation : privateApplyProjection Fvapi.Store.structuralPolicy (toState before)
      (toCommand command) (toFacts facts) =
      (toState proposal, (output.map toResult).mapError toError) := by
    simp only [privateApplyProjection, stateRoundTrip, commandRoundTrip, factsRoundTrip,
      computed]
  have exact := (privateApplyExact _ _ FvapiProof.Store.StartupReplay.structuralBridge _ _ _ _ _
    valid factsValid).mp calculation
  obtain ⟨sameState, sameResult⟩ := applyUnique exact applied
  cases output with
  | error error => simp [Except.map, Except.mapError] at sameResult
  | ok accepted => exact ⟨proposal, rfl, sameState⟩

/-- C2: the stored authority history's values. -/
theorem history_values_complete (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (head : Fvapi.Json.Value) (headLocal : Fvapi.Store.HeadLocal head)
    (stream : Fvapi.Store.Stream) (items : List Fvapi.Json.Value)
    (history : HistoryAt (toState state) (FvapiSpec.Store.Formats.Convert.world world) head
      (toStream stream) items) :
    Fvapi.Store.Startup.historyValues world head stream = .ok items :=
  FvapiProof.Store.StartupProject.historyValues_of_items
    (FvapiProof.Store.Formats.history_items_complete state world locals head headLocal stream
      items history)


/-- An accepted step either changes nothing (noop, existing provision) or extends by one event. -/
theorem apply_shape {policy : OwnerPolicy} {s : State} {c : Command} {f : Facts} {next : State}
    {r : Result} (applied : Apply policy s c f next (.ok r)) :
    next = s ∨ ∃ tag caller audits origins rows entries answers admissions deliveries descriptors,
      next = extend s tag caller audits origins rows entries answers admissions deliveries
        descriptors := by
  cases applied with
  | accepted _ _ success =>
    cases success <;> first
      | exact Or.inl rfl
      | exact Or.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

theorem extend_authority (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    (extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors).authority = s.authority ++ [⟨s.counters.operation + 1, s.generation + 1, tag,
        caller, audits.map (fun a => LogicalRef.audit a.ordinal) ++
          origins.map (fun o => LogicalRef.origin o.caller o.id) ++
          rows.map (fun r => LogicalRef.row r.caller r.id r.revision) ++
          entries.map (fun e => LogicalRef.entry e.identity) ++
          answers.map (fun a => LogicalRef.answer a.caller a.id) ++
          admissions.map (fun a => LogicalRef.admission a.1) ++
          deliveries.map (fun _ => LogicalRef.delivery (s.counters.operation + 1)) ++
          descriptors.map LogicalRef.descriptor⟩] := rfl

theorem extend_generation (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    (extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors).generation = s.generation := rfl

/-- Serial steps keep the generation and stamp every new event with generation + 1. -/
theorem serial_events {policy : OwnerPolicy} {s next : State} {commands : List (Command × Facts)}
    {results : List (Except Error Result)} (serial : Serial policy s commands next results)
    (oks : ∀ r ∈ results, r.isOk = true) :
    next.generation = s.generation ∧ ∃ added, next.authority = s.authority ++ added ∧
      ∀ e ∈ added, e.generation = s.generation + 1 := by
  induction serial with
  | nil => exact ⟨rfl, [], by simp, by simp⟩
  | @cons s mid final c f rest result results applied _ ih =>
    obtain ⟨generation, added, authority, stamped⟩ :=
      ih (fun r inside => oks r (List.mem_cons_of_mem _ inside))
    cases result with
    | error e => simp [Except.isOk, Except.toBool] at oks
    | ok r =>
      rcases apply_shape applied with same | ⟨tag, caller, audits, origins, rows, entries,
          answers, admissions, deliveries, descriptors, extended⟩
      · subst same
        exact ⟨generation, added, authority, stamped⟩
      · subst extended
        obtain ⟨event, extendedAuthority, eventGeneration⟩ : ∃ event : Event,
            (extend s tag caller audits origins rows entries answers admissions deliveries
              descriptors).authority = s.authority ++ [event] ∧
            event.generation = s.generation + 1 :=
          ⟨_, extend_authority _ _ _ _ _ _ _ _ _ _ _, rfl⟩
        refine ⟨generation.trans rfl, event :: added, ?_, ?_⟩
        · rw [authority, extendedAuthority, List.append_assoc, List.singleton_append]
        · intro e inside
          rcases List.mem_cons.mp inside with fresh | later
          · rw [fresh, eventGeneration]
          · exact (stamped e later).trans (by rw [extend_generation])

end FvapiProof.Store.StartupComplete
