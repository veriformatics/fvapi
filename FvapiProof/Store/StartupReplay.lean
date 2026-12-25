import FvapiProof.Store.SurfaceApplyRejections
import FvapiProof.Store.Model.PreservesComplete
import FvapiProof.Store.Model.Batch
import FvapiProof.Store.Model.GuardBridge
import Fvapi.Store.Startup

open private Fvapi.Store.typedProposal from Fvapi.Store.Apply
open private Fvapi.Store.Startup.replayEvents Fvapi.Store.Startup.graph
  Fvapi.Store.Startup.required Fvapi.Store.Startup.bindEffect Fvapi.Store.Startup.witness
  Fvapi.Store.Startup.replayGroup Fvapi.Store.Startup.replayGroups from Fvapi.Store.Startup

/-! S3 replay soundness: startup's typed replay is the reviewed `ReplayFrom` relation. -/
namespace FvapiProof.Store.StartupReplay

open FvapiSpec.Store FvapiSpec.StoreModel FvapiProof.Store.Model

theorem structuralBridge :
    OwnerBridge Fvapi.Store.structuralPolicy FvapiSpec.Store.structuralPolicy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [Fvapi.Store.structuralPolicy, FvapiSpec.Store.structuralPolicy]

/-- An accepted typed replay step had valid facts (typedProposal's first guard). -/
theorem replayTyped_factsValid {before : Fvapi.Store.State} {command : Fvapi.Store.Command}
    {facts : Fvapi.Store.Facts} {next : Fvapi.Store.State}
    (accepted : Fvapi.Store.replayTyped before command facts = some next) :
    (toFacts facts).Valid := by
  rw [← factsValidExact]
  apply Classical.byContradiction
  intro invalid
  have rejected := typedInvalid Fvapi.Store.structuralPolicy before command facts (Or.inl invalid)
  unfold Fvapi.Store.replayTyped at accepted
  rw [rejected] at accepted
  simp at accepted

/-- An accepted typed replay step = the reviewed `Apply` success from a valid prestate. -/
theorem replayTyped_apply {before : Fvapi.Store.State} {command : Fvapi.Store.Command}
    {facts : Fvapi.Store.Facts} {next : Fvapi.Store.State}
    (valid : (toState before).Valid)
    (accepted : Fvapi.Store.replayTyped before command facts = some next) :
    ∃ result, Apply FvapiSpec.Store.structuralPolicy (toState before) (toCommand command)
      (toFacts facts) (toState next) (.ok result) := by
  have factsValid := replayTyped_factsValid accepted
  unfold Fvapi.Store.replayTyped at accepted
  rcases computed : Fvapi.Store.typedProposal Fvapi.Store.structuralPolicy before command facts
    with ⟨proposal, result, remaining⟩
  rw [computed] at accepted
  cases result with
  | error error => simp at accepted
  | ok result =>
    simp only [Option.some.injEq] at accepted
    subst accepted
    refine ⟨toResult result, ?_⟩
    have calculation : privateApplyProjection Fvapi.Store.structuralPolicy (toState before)
        (toCommand command) (toFacts facts) = (toState proposal, .ok (toResult result)) := by
      simp only [privateApplyProjection, stateRoundTrip, commandRoundTrip, factsRoundTrip,
        computed]
      rfl
    exact (privateApplyExact _ _ structuralBridge _ _ _ _ _ valid factsValid).mp calculation

/-- A replayed event list = an all-ok reviewed `Serial` from a valid prestate, one operation per
stored event, validity preserved (law-free). -/
theorem replayEvents_sound (world : Fvapi.Store.World) :
    ∀ (values : List Fvapi.Json.Value) (working after : Fvapi.Store.State)
      (data data' : Fvapi.Store.CandidateData),
      (toState working).Valid →
      Fvapi.Store.Startup.replayEvents world working data values = .ok (after, data') →
      ∃ commands results, (∀ command ∈ commands, command.2.Valid) ∧
        Serial FvapiSpec.Store.structuralPolicy (toState working) commands (toState after)
          results ∧
        (∀ result ∈ results, result.isOk = true) ∧
        after.counters.operation = working.counters.operation + values.length ∧
        (toState after).Valid := by
  intro values
  induction values with
  | nil =>
    intro working after data data' valid replayed
    simp only [Fvapi.Store.Startup.replayEvents, Except.ok.injEq, Prod.mk.injEq] at replayed
    obtain ⟨rfl, rfl⟩ := replayed
    exact ⟨[], [], by simp, Serial.nil, by simp, by simp, valid⟩
  | cons value rest ih =>
    intro working after data data' valid replayed
    unfold Fvapi.Store.Startup.replayEvents at replayed
    rcases bound : Fvapi.Store.Startup.bindEffect working world data value with _ | data₁
    · simp [bound, bind, Except.bind] at replayed
    rcases witnessed : Fvapi.Store.Startup.witness working world value with _ | ⟨command, facts⟩
    · simp [bound, witnessed, bind, Except.bind] at replayed
    rcases typed : Fvapi.Store.replayTyped working command facts with _ | next
    · simp [bound, witnessed, typed, bind, Except.bind, Fvapi.Store.Startup.graph] at replayed
    by_cases step : next.counters.operation = working.counters.operation + 1
    case neg =>
      simp [bound, witnessed, typed, step, bind, Except.bind, Fvapi.Store.Startup.graph]
        at replayed
    rcases last : next.authority.toList.getLast? with _ | event
    · simp [bound, witnessed, typed, step, last, bind, Except.bind,
        Fvapi.Store.Startup.graph, Fvapi.Store.Startup.required] at replayed
    by_cases encoded : Fvapi.Store.eventValue data₁.address event = value
    case neg =>
      simp [bound, witnessed, typed, step, last, encoded, bind, Except.bind,
        Fvapi.Store.Startup.graph, Fvapi.Store.Startup.required] at replayed
    have rest' : Fvapi.Store.Startup.replayEvents world next data₁ rest = .ok (after, data') := by
      simpa [bound, witnessed, typed, step, last, encoded, bind, Except.bind,
        Fvapi.Store.Startup.required] using replayed
    obtain ⟨result, applied⟩ := replayTyped_apply valid typed
    have factsValid := replayTyped_factsValid typed
    have nextValid := applyPreservesWithoutLaws _ _ _ _ _ _ valid factsValid applied
    obtain ⟨commands, results, commandsValid, serial, ok, operations, afterValid⟩ :=
      ih next after data₁ data' nextValid rest'
    refine ⟨(toCommand command, toFacts facts) :: commands, .ok result :: results, ?_,
      Serial.cons applied serial, ?_, ?_, afterValid⟩
    · intro selected member
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact factsValid
      · exact commandsValid selected member
    · intro selected member
      rcases List.mem_cons.mp member with same | member
      · subst same
        rfl
      · exact ok selected member
    · simp only [List.length_cons]
      omega

/-- A replayed group = one reviewed `Batch.publish` appending a nonempty event group. -/
theorem replayGroup_sound (world : Fvapi.Store.World) (values : List Fvapi.Json.Value)
    (before after : Fvapi.Store.State) (data data' : Fvapi.Store.CandidateData)
    (nonempty : values ≠ []) (valid : (toState before).Valid)
    (replayed : Fvapi.Store.Startup.replayGroup world before data values = .ok (after, data')) :
    ∃ commands results group, group ≠ [] ∧ (∀ command ∈ commands, command.2.Valid) ∧
      Batch FvapiSpec.Store.structuralPolicy (toState before) commands (toState after) results ∧
      (∀ result ∈ results, result.isOk = true) ∧
      (toState after).authority = (toState before).authority ++ group ∧
      (toState after).Valid := by
  unfold Fvapi.Store.Startup.replayGroup at replayed
  rcases events : Fvapi.Store.Startup.replayEvents world before data values with
    _ | ⟨working, data₁⟩
  · simp [events, bind, Except.bind] at replayed
  by_cases room : before.generation < Fvapi.Store.maxNumber
  case neg =>
    simp [events, room, bind, Except.bind, Fvapi.Store.Startup.graph] at replayed
  have published : after = { working with generation := before.generation + 1 } := by
    simp [events, room, bind, Except.bind, pure, Except.pure] at replayed
    exact replayed.1.symm
  subst published
  obtain ⟨commands, results, commandsValid, serial, ok, operations, workingValid⟩ :=
    replayEvents_sound world values before working data data₁ valid events
  obtain ⟨added, authority, _, counted⟩ := serialAuthority serial
  have length : added.length = values.length := by
    have := counted
    simp only [toState, toCounters] at this
    omega
  have grown : (toState before).counters.operation < (toState working).counters.operation := by
    have positive : 0 < values.length := List.length_pos_iff.mpr nonempty
    show before.counters.operation < working.counters.operation
    omega
  have bound : (toState before).generation < FvapiSpec.Store.maxNumber := room
  refine ⟨commands, results, added, ?_, commandsValid, ?_, ok, ?_, ?_⟩
  · intro empty
    rw [empty] at length
    exact nonempty (List.length_eq_zero_iff.mp length.symm)
  · exact Batch.publish serial grown bound
  · exact authority
  · exact validGeneration workingValid _ (by
      show before.generation + 1 ≤ FvapiSpec.Store.maxNumber
      exact room)

/-- Replayed groups = the reviewed `ReplayFrom` over exactly the appended authority. -/
theorem replayGroups_sound (world : Fvapi.Store.World) :
    ∀ (fuel : Nat) (values : List Fvapi.Json.Value) (state final : Fvapi.Store.State)
      (data data' : Fvapi.Store.CandidateData),
      (toState state).Valid →
      Fvapi.Store.Startup.replayGroups world fuel state data values = .ok (final, data') →
      ∃ events, (toState final).authority = (toState state).authority ++ events ∧
        ReplayFrom (toState state) events (toState final) ∧ (toState final).Valid := by
  intro fuel
  induction fuel with
  | zero =>
    intro values state final data data' valid replayed
    cases values with
    | nil =>
      simp only [Fvapi.Store.Startup.replayGroups, Except.ok.injEq, Prod.mk.injEq] at replayed
      obtain ⟨rfl, rfl⟩ := replayed
      exact ⟨[], by simp, ReplayFrom.nil, valid⟩
    | cons value rest =>
      simp [Fvapi.Store.Startup.replayGroups, Fvapi.Store.Startup.graph] at replayed
  | succ fuel ih =>
    intro values state final data data' valid replayed
    cases values with
    | nil =>
      simp only [Fvapi.Store.Startup.replayGroups, Except.ok.injEq, Prod.mk.injEq] at replayed
      obtain ⟨rfl, rfl⟩ := replayed
      exact ⟨[], by simp, ReplayFrom.nil, valid⟩
    | cons value rest =>
      unfold Fvapi.Store.Startup.replayGroups at replayed
      by_cases label : Fvapi.Store.numberAt value "generation" = state.generation + 1
      case neg =>
        simp [label, bind, Except.bind, Fvapi.Store.Startup.graph] at replayed
      rcases grouped : Fvapi.Store.Startup.replayGroup world state data
          (value :: rest.takeWhile (fun v => Fvapi.Store.numberAt v "generation" ==
            state.generation + 1)) with _ | ⟨next, data₁⟩
      · simp [label, grouped, bind, Except.bind] at replayed
      by_cases published : next.generation = state.generation + 1
      case neg =>
        simp [label, grouped, published, bind, Except.bind, Fvapi.Store.Startup.graph]
          at replayed
      have remaining : Fvapi.Store.Startup.replayGroups world fuel next data₁
          (rest.dropWhile (fun v => Fvapi.Store.numberAt v "generation" ==
            state.generation + 1)) = .ok (final, data') := by
        simpa [label, grouped, published, bind, Except.bind] using replayed
      obtain ⟨commands, results, group, nonempty, commandsValid, batch, ok, authority,
        nextValid⟩ := replayGroup_sound world _ state next data data₁ (by simp) valid grouped
      obtain ⟨events, finalAuthority, replay, finalValid⟩ :=
        ih _ next final data₁ data' nextValid remaining
      refine ⟨group ++ events, ?_, ReplayFrom.batch nonempty commandsValid batch ok authority
        replay, finalValid⟩
      rw [finalAuthority, authority, List.append_assoc]

end FvapiProof.Store.StartupReplay
