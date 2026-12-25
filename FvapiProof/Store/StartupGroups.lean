import FvapiProof.Store.StartupStep

open private Fvapi.Store.Startup.replayEvents Fvapi.Store.Startup.replayGroup
  Fvapi.Store.Startup.replayGroups Fvapi.Store.Startup.graph from Fvapi.Store.Startup

/-! S3 completeness, groups: the reviewed `ReplayFrom` behind a stored authority is exactly the
production group replay over its stored event values (identity steps store nothing; each batch
publishes one generation whose events carry it). -/
namespace FvapiProof.Store.StartupGroups

open FvapiSpec.StoreModel
open FvapiProof.Store.StartupStep
open FvapiProof.Store.StartupBind (Bound SamePhysical)

theorem serial_grows {policy : FvapiSpec.Store.OwnerPolicy} {before after : FvapiSpec.Store.State}
    {commands : List (FvapiSpec.Store.Command × FvapiSpec.Store.Facts)}
    {results : List (Except FvapiSpec.Store.Error FvapiSpec.Store.Result)}
    (serial : FvapiSpec.Store.Serial policy before commands after results) :
    (∀ r ∈ results, r.isOk = true) → Grows before after := by
  induction serial with
  | nil => exact fun _ => Grows.refl _
  | @cons s mid fin c f rest result results applied _ ih =>
    intro oks
    cases result with
    | error e => simp [Except.isOk, Except.toBool] at oks
    | ok r =>
      exact (grows_apply applied).trans (ih fun r inside => oks r (List.mem_cons_of_mem _ inside))

theorem serial_valid {policy : FvapiSpec.Store.OwnerPolicy} {before after : FvapiSpec.Store.State}
    {commands : List (FvapiSpec.Store.Command × FvapiSpec.Store.Facts)}
    {results : List (Except FvapiSpec.Store.Error FvapiSpec.Store.Result)}
    (serial : FvapiSpec.Store.Serial policy before commands after results) :
    (∀ command ∈ commands, command.2.Valid) → before.Valid → after.Valid := by
  induction serial with
  | nil => exact fun _ valid => valid
  | @cons s mid fin c f rest result results applied _ ih =>
    intro commandsValid valid
    exact ih (fun command inside => commandsValid command (List.mem_cons_of_mem _ inside))
      (FvapiProof.Store.Model.applyPreservesWithoutLaws _ _ _ _ _ _ valid
        (commandsValid (c, f) (List.mem_cons_self ..)) applied)

/-- A reviewed all-ok `Serial` = `replayEvents` over its stored events,
ending at its after-state. -/
theorem serial_complete {s : FvapiSpec.Store.State} {world : Fvapi.Store.World}
    {address : Fvapi.Store.AddressMap} (final : Final s world address)
    {before after : FvapiSpec.Store.State}
    {commands : List (FvapiSpec.Store.Command × FvapiSpec.Store.Facts)}
    {results : List (Except FvapiSpec.Store.Error FvapiSpec.Store.Result)}
    (serial : FvapiSpec.Store.Serial FvapiSpec.Store.structuralPolicy before commands after
      results) :
    (∀ r ∈ results, r.isOk = true) → (∀ command ∈ commands, command.2.Valid) → before.Valid →
    Grows after s → ∀ {data : Fvapi.Store.CandidateData},
      Bound data address ((fromState before).authority.flatMap Fvapi.Store.Event.roots) →
      ∃ events data', after.authority = before.authority ++ events ∧
        (∀ rest, Fvapi.Store.Startup.replayEvents world (fromState before) data
            (events.map (fun e => Fvapi.Store.eventValue address (fromEvent e)) ++ rest) =
          Fvapi.Store.Startup.replayEvents world (fromState after) data' rest) ∧
        Bound data' address ((fromState after).authority.flatMap Fvapi.Store.Event.roots) ∧
        SamePhysical data data' := by
  induction serial with
  | nil =>
    intro _ _ _ _ data bound
    exact ⟨[], data, by simp, fun rest => by simp, bound, rfl, rfl⟩
  | @cons st mid fin c f restCommands result results applied tail ih =>
    intro oks commandsValid valid grows data bound
    cases result with
    | error e => simp [Except.isOk, Except.toBool] at oks
    | ok r =>
      have tailOks : ∀ r ∈ results, r.isOk = true :=
        fun r inside => oks r (List.mem_cons_of_mem _ inside)
      have tailValid : ∀ command ∈ restCommands, command.2.Valid :=
        fun command inside => commandsValid command (List.mem_cons_of_mem _ inside)
      have factsValid : f.Valid := commandsValid (c, f) (List.mem_cons_self ..)
      have midValid := FvapiProof.Store.Model.applyPreservesWithoutLaws _ _ _ _ _ _ valid
        factsValid applied
      have midGrows : Grows mid s := (serial_grows tail tailOks).trans grows
      rcases apply_step final valid factsValid applied midGrows with same | ⟨e, event, witnessed⟩
      · subst same
        exact ih tailOks tailValid midValid grows bound
      · obtain ⟨data₁, stepped, bound₁, physical₁⟩ :=
          replay_step final valid event midGrows witnessed bound
        obtain ⟨events, data', authority, replayed, bound', physical'⟩ :=
          ih tailOks tailValid midValid grows bound₁
        refine ⟨e :: events, data', ?_, fun rest => ?_, bound', physical₁.trans physical'⟩
        · rw [authority, event.extended, List.append_assoc, List.singleton_append]
        · rw [List.map_cons, List.cons_append, stepped, replayed]

/-- A nonempty all-ok reviewed `Batch` publishes: its events carry generation before + 1. -/
theorem batch_generations {before after : FvapiSpec.Store.State}
    {commands : List (FvapiSpec.Store.Command × FvapiSpec.Store.Facts)}
    {results : List (Except FvapiSpec.Store.Error FvapiSpec.Store.Result)}
    (batch : FvapiSpec.Store.Batch FvapiSpec.Store.structuralPolicy before commands after results)
    (oks : ∀ r ∈ results, r.isOk = true) {group : List FvapiSpec.Store.Event}
    (nonempty : group ≠ []) (authority : after.authority = before.authority ++ group) :
    (∀ e ∈ group, e.generation = before.generation + 1) ∧
      after.generation = before.generation + 1 := by
  cases batch with
  | noEffects _ _ =>
    have empty : group = [] := by simpa using authority.symm
    exact absurd empty nonempty
  | exhausted _ _ _ =>
    have empty : group = [] := by simpa using authority.symm
    exact absurd empty nonempty
  | @publish next results' serial _ _ =>
    obtain ⟨_, added, addedAuthority, stamped⟩ :=
      FvapiProof.Store.StartupComplete.serial_events serial oks
    have addedEq : added = group := List.append_cancel_left (addedAuthority.symm.trans authority)
    subst addedEq
    exact ⟨stamped, rfl⟩

/-- A nonempty all-ok reviewed `Batch` = one `replayGroup` publishing its generation. -/
theorem batch_complete {s : FvapiSpec.Store.State} {world : Fvapi.Store.World}
    {address : Fvapi.Store.AddressMap} (final : Final s world address)
    {before after : FvapiSpec.Store.State}
    {commands : List (FvapiSpec.Store.Command × FvapiSpec.Store.Facts)}
    {results : List (Except FvapiSpec.Store.Error FvapiSpec.Store.Result)}
    (batch : FvapiSpec.Store.Batch FvapiSpec.Store.structuralPolicy before commands after results)
    (oks : ∀ r ∈ results, r.isOk = true) (commandsValid : ∀ command ∈ commands, command.2.Valid)
    (valid : before.Valid) (grows : Grows after s) {group : List FvapiSpec.Store.Event}
    (nonempty : group ≠ []) (authority : after.authority = before.authority ++ group)
    {data : Fvapi.Store.CandidateData}
    (bound : Bound data address ((fromState before).authority.flatMap Fvapi.Store.Event.roots)) :
    after.Valid ∧ ∃ data', Fvapi.Store.Startup.replayGroup world (fromState before) data
        (group.map fun e => Fvapi.Store.eventValue address (fromEvent e)) =
          .ok (fromState after, data') ∧
      Bound data' address ((fromState after).authority.flatMap Fvapi.Store.Event.roots) ∧
      SamePhysical data data' := by
  cases batch with
  | noEffects _ _ =>
    have empty : group = [] := by simpa using authority.symm
    exact absurd empty nonempty
  | exhausted _ _ _ =>
    have empty : group = [] := by simpa using authority.symm
    exact absurd empty nonempty
  | @publish next results' serial _ room =>
    obtain ⟨events, data', serialAuthority, replayed, bound', physical'⟩ :=
      serial_complete final serial oks commandsValid valid grows bound
    have groupEq : events = group := List.append_cancel_left (serialAuthority.symm.trans authority)
    subst groupEq
    have nextValid := serial_valid serial commandsValid valid
    refine ⟨FvapiProof.Store.Model.validGeneration nextValid _ room, data', ?_, bound', physical'⟩
    unfold Fvapi.Store.Startup.replayGroup
    have ran := replayed []
    rw [List.append_nil] at ran
    rw [ran]
    have roomP : (fromState before).generation < Fvapi.Store.maxNumber := room
    simp only [Fvapi.Store.Startup.replayEvents, bind, Except.bind, roomP, ↓reduceIte, pure,
      Except.pure]
    rfl

theorem replay_grows {before final : FvapiSpec.Store.State} {events : List FvapiSpec.Store.Event}
    (replay : FvapiSpec.Store.ReplayFrom before events final) : Grows before final := by
  induction replay with
  | nil => exact Grows.refl _
  | batch _ _ batch oks _ _ ih =>
    refine Grows.trans ?_ ih
    cases batch with
    | noEffects _ _ => exact Grows.refl _
    | exhausted _ _ _ => exact Grows.refl _
    | publish serial _ _ => exact (serial_grows serial oks).trans (grows_publish _ _)

/-- The first stored event after a state belongs to its next generation. -/
theorem head_generation {before final : FvapiSpec.Store.State} {e : FvapiSpec.Store.Event}
    {events : List FvapiSpec.Store.Event}
    (replay : FvapiSpec.Store.ReplayFrom before (e :: events) final) :
    e.generation = before.generation + 1 := by
  generalize listAt : e :: events = all at replay
  cases replay with
  | nil => cases listAt
  | @batch _ _ _ _ _ group rest nonempty _ batch oks authority _ =>
    obtain ⟨stamped, _⟩ := batch_generations batch oks nonempty authority
    cases group with
    | nil => exact absurd rfl nonempty
    | cons first others =>
      simp only [List.cons_append, List.cons.injEq] at listAt
      rw [listAt.1]
      exact stamped first (List.mem_cons_self ..)

theorem take_while_all {α : Type} {p : α → Bool} {xs ys : List α} (all : ∀ x ∈ xs, p x = true) :
    (xs ++ ys).takeWhile p = xs ++ ys.takeWhile p ∧ (xs ++ ys).dropWhile p = ys.dropWhile p := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have holds := all x (List.mem_cons_self ..)
    obtain ⟨take, drop⟩ := ih fun y inside => all y (List.mem_cons_of_mem _ inside)
    simp [holds, take, drop]

/-- One production group step: the head's generation run replays as one `replayGroup` that
publishes that generation; replay continues at the first value of another generation. -/
theorem groups_split {world : Fvapi.Store.World} {fuel : Nat}
    {state state' : Fvapi.Store.State} {data data' : Fvapi.Store.CandidateData}
    {value : Fvapi.Json.Value} {group rest : List Fvapi.Json.Value}
    (stamped : Fvapi.Store.numberAt value "generation" = state.generation + 1)
    (same : ∀ x ∈ group, Fvapi.Store.numberAt x "generation" = state.generation + 1)
    (stops : ∀ x, rest.head? = some x →
      Fvapi.Store.numberAt x "generation" ≠ state.generation + 1)
    (grouped : Fvapi.Store.Startup.replayGroup world state data (value :: group) =
      .ok (state', data'))
    (published : state'.generation = state.generation + 1) :
    Fvapi.Store.Startup.replayGroups world (fuel + 1) state data (value :: (group ++ rest)) =
      Fvapi.Store.Startup.replayGroups world fuel state' data' rest := by
  have holds : ∀ x ∈ group,
      (Fvapi.Store.numberAt x "generation" == state.generation + 1) = true :=
    fun x inside => beq_iff_eq.mpr (same x inside)
  obtain ⟨takeAll, dropAll⟩ := take_while_all (ys := rest) holds
  have restStops : rest.takeWhile (fun x => Fvapi.Store.numberAt x "generation" ==
        state.generation + 1) = [] ∧
      rest.dropWhile (fun x => Fvapi.Store.numberAt x "generation" == state.generation + 1) =
        rest := by
    cases rest with
    | nil => simp
    | cons next more =>
      have differs := beq_false_of_ne (stops next rfl)
      simp [differs]
  simp only [Fvapi.Store.Startup.replayGroups, stamped, ne_eq, not_true_eq_false, reduceIte,
    takeAll, dropAll, restStops.1, restStops.2, List.append_nil, grouped, bind, Except.bind,
    published]

/-- The reviewed replay of a stored authority = the production group replay of its values. -/
theorem groups_complete {s : FvapiSpec.Store.State} {world : Fvapi.Store.World}
    {address : Fvapi.Store.AddressMap} (final : Final s world address)
    {before fin : FvapiSpec.Store.State} {events : List FvapiSpec.Store.Event}
    (replay : FvapiSpec.Store.ReplayFrom before events fin) :
    before.Valid → Grows fin s → ∀ (fuel : Nat), events.length ≤ fuel →
      ∀ {data : Fvapi.Store.CandidateData},
        Bound data address ((fromState before).authority.flatMap Fvapi.Store.Event.roots) →
        ∃ data', Fvapi.Store.Startup.replayGroups world fuel (fromState before) data
            (events.map fun e => Fvapi.Store.eventValue address (fromEvent e)) =
              .ok (fromState fin, data') ∧
          Bound data' address ((fromState fin).authority.flatMap Fvapi.Store.Event.roots) ∧
          SamePhysical data data' := by
  induction replay with
  | nil =>
    intro _ _ fuel _ data bound
    refine ⟨data, ?_, bound, rfl, rfl⟩
    cases fuel <;> rfl
  | @batch before after fin commands results group rest nonempty commandsValid batch oks
      authority restReplay ih =>
    intro valid grows fuel fits data bound
    have afterGrows : Grows after s := (replay_grows restReplay).trans grows
    obtain ⟨stamped, generationAt⟩ := batch_generations batch oks nonempty authority
    obtain ⟨afterValid, data₁, grouped, bound₁, physical₁⟩ :=
      batch_complete final batch oks commandsValid valid afterGrows nonempty authority bound
    cases group with
    | nil => exact absurd rfl nonempty
    | cons first others =>
      cases fuel with
      | zero => simp at fits
      | succ fuel =>
        have restFits : rest.length ≤ fuel := by
          simp only [List.cons_append, List.length_cons, List.length_append] at fits
          omega
        obtain ⟨data', replayed, bound', physical'⟩ := ih afterValid grows fuel restFits bound₁
        refine ⟨data', ?_, bound', physical₁.trans physical'⟩
        have stampedValue : ∀ e ∈ first :: others, Fvapi.Store.numberAt
            (Fvapi.Store.eventValue address (fromEvent e)) "generation" =
              (fromState before).generation + 1 := by
          intro e inside
          rw [FvapiProof.Store.StartupBind.event_generation]
          exact stamped e inside
        have stops : ∀ x, (rest.map fun e => Fvapi.Store.eventValue address (fromEvent e)).head? =
            some x → Fvapi.Store.numberAt x "generation" ≠ (fromState before).generation + 1 := by
          intro x headAt
          cases rest with
          | nil => simp at headAt
          | cons next more =>
            simp only [List.map_cons, List.head?_cons, Option.some.injEq] at headAt
            subst headAt
            have nextGeneration := head_generation restReplay
            rw [generationAt] at nextGeneration
            rw [FvapiProof.Store.StartupBind.event_generation]
            show next.generation ≠ before.generation + 1
            omega
        have listEq : (first :: others ++ rest).map
            (fun e => Fvapi.Store.eventValue address (fromEvent e)) =
            Fvapi.Store.eventValue address (fromEvent first) ::
              ((others.map fun e => Fvapi.Store.eventValue address (fromEvent e)) ++
                rest.map fun e => Fvapi.Store.eventValue address (fromEvent e)) := by
          simp
        rw [listEq, groups_split (stampedValue first (List.mem_cons_self ..))
          (fun x inside => by
            obtain ⟨other, otherAt, rfl⟩ := List.mem_map.mp inside
            exact stampedValue other (List.mem_cons_of_mem _ otherAt))
          stops grouped generationAt]
        exact replayed

end FvapiProof.Store.StartupGroups
