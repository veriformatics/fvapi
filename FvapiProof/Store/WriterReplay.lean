import FvapiProof.Store.StartupGroups
import FvapiProof.Store.Model.Batch
import FvapiSpec.Store.Checked

/-! A published batch extends the reviewed replay: its accepted commands, run again under the
startup's structural policy, are one more group of events, and the state stays committed. -/
namespace FvapiProof.Store.WriterReplay

open FvapiSpec.Store
open FvapiProof.Store.StartupStep (Grows)

theorem apply_structural {policy : OwnerPolicy} {s : State} {c : Command} {f : Facts}
    {next : State} {r : Result} (applied : Apply policy s c f next (.ok r)) :
    Apply structuralPolicy s c f next (.ok r) := by
  cases applied with
  | accepted none allocated success =>
    refine .accepted (fun e fails => ?_) allocated success
    cases fails with
    | owner refused => exact refused (by cases c <;> simp [ownerAllowed, structuralPolicy])
    | invalid h => exact none _ (.invalid h)
    | binding h => exact none _ (.binding h)
    | basis h => exact none _ (.basis h)
    | missingLookup a b d => exact none _ (.missingLookup a b d)
    | missingCheck a b => exact none _ (.missingCheck a b)
    | missingRow a b => exact none _ (.missingRow a b)
    | missingAdmissionRow a b d => exact none _ (.missingAdmissionRow a b d)
    | rowCAS a b d => exact none _ (.rowCAS a b d)
    | entryCAS a b => exact none _ (.entryCAS a b)
    | admissionRowCAS a b d e => exact none _ (.admissionRowCAS a b d e)
    | duplicateEntry a b d => exact none _ (.duplicateEntry a b d)
    | entryExhausted a b => exact none _ (.entryExhausted a b)
    | duplicateReceipt a b => exact none _ (.duplicateReceipt a b)
    | intent a b d => exact none _ (.intent a b d)
    | entropy h => exact none _ (.entropy h)
    | collision h => exact none _ (.collision h)
    | overflow a b d => exact none _ (.overflow a b d)

/-- The accepted commands of a public run, alone, are a serial run without an error. -/
theorem public_accepted {policy : OwnerPolicy} {hash : Hash} {s next : State}
    {inputs : List CheckedInput} {results : List (Except DecisionError Result)}
    (serial : PublicSerial policy hash s inputs next results) :
    ∃ kept oks, Serial structuralPolicy s kept next oks ∧ (∀ r ∈ oks, r.isOk = true) ∧
      ∀ c ∈ kept, ∃ input ∈ inputs, c = (input.command, input.facts) := by
  induction serial with
  | nil => exact ⟨[], [], .nil, by simp, by simp⟩
  | rejected _ _ ih =>
    obtain ⟨kept, oks, run, good, inside⟩ := ih
    exact ⟨kept, oks, run, good, fun c member =>
      let ⟨input, found, same⟩ := inside c member
      ⟨input, List.mem_cons_of_mem _ found, same⟩⟩
  | @accepted s final input rest effect reads results decided _ ih =>
    obtain ⟨kept, oks, run, good, inside⟩ := ih
    cases decided with
    | effect applied _ _ =>
      refine ⟨(input.command, input.facts) :: kept, .ok _ :: oks,
        .cons (apply_structural applied) run, ?_, ?_⟩
      · intro r member
        rcases List.mem_cons.mp member with rfl | member
        · rfl
        · exact good r member
      · intro c member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨input, List.mem_cons_self .., rfl⟩
        · obtain ⟨other, found, same⟩ := inside c member
          exact ⟨other, List.mem_cons_of_mem _ found, same⟩

theorem replay_snoc {a b c : State} {events group : List Event}
    {commands : List (Command × Facts)} {results : List (Except Error Result)}
    (replayed : ReplayFrom a events b) (nonempty : group ≠ [])
    (facts : ∀ command ∈ commands, command.2.Valid)
    (batch : Batch structuralPolicy b commands c results)
    (good : ∀ result ∈ results, result.isOk = true)
    (grown : c.authority = b.authority ++ group) : ReplayFrom a (events ++ group) c := by
  induction replayed with
  | nil => simpa using ReplayFrom.batch nonempty facts batch good grown .nil
  | batch full valid ran oks more _ ih =>
    rw [List.append_assoc]
    exact .batch full valid ran oks more (ih batch grown)

theorem serial_store {policy : OwnerPolicy} {s next : State} {commands : List (Command × Facts)}
    {results : List (Except Error Result)} (serial : Serial policy s commands next results) :
    next.store = s.store := by
  induction serial with
  | nil => rfl
  | @cons s mid fin c f rest result results applied _ ih =>
    rw [ih]
    cases result with
    | error e => cases applied; rfl
    | ok r =>
      rcases FvapiProof.Store.StartupComplete.apply_shape applied with same |
        ⟨_, _, _, _, _, _, _, _, _, _, extended⟩
      · rw [same]
      · rw [extended]; rfl

theorem serial_snoc {policy : OwnerPolicy} {a b c : State} {commands : List (Command × Facts)}
    {results : List (Except Error Result)} {command : Command} {facts : Facts}
    {result : Except Error Result} (serial : Serial policy a commands b results)
    (applied : Apply policy b command facts c result) :
    Serial policy a (commands ++ [(command, facts)]) c (results ++ [result]) := by
  induction serial with
  | nil => exact .cons applied .nil
  | cons first _ ih => exact .cons first (ih applied)

/-- The committed successor of a committed, replayable state is committed + replayable. -/
theorem serial_publishes {s next : State} {kept : List (Command × Facts)}
    {oks : List (Except Error Result)} (committed : CommittedState s) (replayed : ReplayAuthority s)
    (valid : ∀ command ∈ kept, command.2.Valid) (run : Serial structuralPolicy s kept next oks)
    (good : ∀ r ∈ oks, r.isOk = true)
    (grew : s.counters.operation < next.counters.operation) (room : s.generation < maxNumber) :
    CommittedState { next with generation := s.generation + 1 } ∧
      ReplayAuthority { next with generation := s.generation + 1 } := by
  have nextValid := StartupGroups.serial_valid run valid committed.1
  have grouped := Model.serialCommittedGroup committed run grew
  refine ⟨⟨Model.validGeneration nextValid _ (by omega), grouped⟩, ?_⟩
  obtain ⟨genesis, begun, events⟩ := replayed
  obtain ⟨group, authority, _, operations⟩ := Model.serialAuthority run
  have nonempty : group ≠ [] := by
    intro empty
    simp [empty] at operations
    omega
  have stored := serial_store run
  have joined := replay_snoc events nonempty valid (.publish run grew room) good authority
  rw [← authority] at joined
  exact ⟨genesis, by rw [← stored] at begun; exact begun, joined⟩

theorem publish_replays {policy : OwnerPolicy} {hash : Hash} {s next : State}
    {inputs : List CheckedInput} {results : List (Except DecisionError Result)}
    (committed : CommittedState s) (replayed : ReplayAuthority s)
    (facts : ∀ input ∈ inputs, input.facts.Valid)
    (serial : PublicSerial policy hash s inputs next results)
    (grew : s.counters.operation < next.counters.operation) (room : s.generation < maxNumber) :
    CommittedState { next with generation := s.generation + 1 } ∧
      ReplayAuthority { next with generation := s.generation + 1 } := by
  obtain ⟨kept, oks, run, good, inside⟩ := public_accepted serial
  refine serial_publishes committed replayed (fun command member => ?_) run good grew room
  obtain ⟨input, found, same⟩ := inside command member
  rw [same]
  exact facts input found

end FvapiProof.Store.WriterReplay
