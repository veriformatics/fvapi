import FvapiProof.Store.BuiltRecord
import FvapiProof.Store.F2Codec
import FvapiProof.Store.ServeTurn

/-! The commands of one run (contract `docs/contracts/U4B-native.md` § 4, O7): the engine's loop
over its prepared decisions = the reviewed run, turn by turn, whatever candidates are left over. -/

open private Fvapi.Store.preparedLoop from FvapiRef.Store.Apply
open private Fvapi.Store.insertObject from Fvapi.Store.Candidates
open private Fvapi.Store.attemptHead from FvapiRef.Store.Prepare
open private Fvapi.Store.DevRuntime.commandParser from FvapiRef.Store.DevRuntime

namespace FvapiProof.Store.ServeLoop

open Fvapi.Json (Value)

/-! ## What goes wrong where no record can be made -/

section Records

open Fvapi.Store

/-- Something is too long for a reference, no payload of its kind, or in the way of other bytes. -/
def Only {α : Type} (made : Except ReadError α) : Prop :=
  ∀ read, made = .error read →
    ∃ stage ∈ ([.reference, .genericEnvelope, .payload, .graph] : List CorruptStage),
      read = .corrupt stage

variable {α β : Type}

theorem Only.ok (value : α) : Only (.ok value) := by
  intro read is
  cases is

theorem Only.wrong {stage : CorruptStage}
    (known : stage ∈ ([.reference, .genericEnvelope, .payload, .graph] : List CorruptStage)) :
    Only (.error (.corrupt stage) : Except ReadError α) := by
  intro read is
  cases is
  exact ⟨stage, known, rfl⟩

theorem Only.bind {made : Except ReadError α} {next : α → Except ReadError β} (first : Only made)
    (rest : ∀ value, Only (next value)) : Only (made >>= next) := by
  cases made with
  | error other =>
    intro read is
    cases is
    exact first _ rfl
  | ok value => exact rest value

theorem Only.forIn {step : α → β → Except ReadError (ForInStep β)}
    (each : ∀ item held, Only (step item held)) :
    ∀ (items : List α) (start : β), Only (forIn items start step)
  | [], start => .ok start
  | item :: items, start => by
    rw [List.forIn_cons]
    refine .bind (each item start) fun stepped => ?_
    cases stepped with
    | done value => exact .ok value
    | yield value => exact Only.forIn each items value

theorem Only.foldlM {step : β → α → Except ReadError β}
    (each : ∀ held item, Only (step held item)) : ∀ (items : List α) (start : β),
      Only (items.foldlM step start)
  | [], start => .ok start
  | item :: items, start => by
    rw [List.foldlM_cons]
    exact .bind (each start item) fun value => Only.foldlM each items value

theorem decoded_only (kind : Kind) (payload : Value) :
    Only (decodeBuilt kind payload (encodeRecord kind payload)) := by
  rw [BuiltRecord.decodeBuilt_eq]
  unfold decodeRecord
  split
  · exact .wrong (by decide)
  · rename_i value _
    split
    · rename_i generic
      have same : value = makeEnvelope kind payload := (F2Codec.print_injective generic.1).symm
      subst same
      have decoded : decodePayload kind (makeEnvelope kind payload) =
          if PayloadAdmissible kind payload then .ok payload else .error (.corrupt .payload) := by
        simp [decodePayload, makeEnvelope, textAt, numberAt, arrayAt, stringList, field,
          FvapiProof.Store.StartupProject.member_object]
      rw [decoded]
      split
      · exact .ok _
      · exact .wrong (by decide)
    · exact .wrong (by decide)

theorem insert_only (data : CandidateData) (reference : ObjectRef) (bytes : Bytes) :
    Only (Fvapi.Store.insertObject data reference bytes) := by
  unfold Fvapi.Store.insertObject
  dsimp only
  split
  · split
    · exact .ok _
    · exact .wrong (by decide)
  · exact .ok _

theorem put_only (data : CandidateData) (hash : Hash) (kind : Kind) (payload : Value) :
    Only (data.putRecord hash kind payload) := by
  unfold CandidateData.putRecord
  dsimp only
  split
  · exact .wrong (by decide)
  · exact .bind (decoded_only _ _) fun _ => .bind (insert_only _ _ _) fun _ => .ok _

theorem bind_only (data : CandidateData) (logical : LogicalRef) (reference : AnyRecordRef) :
    Only (data.bind logical reference) := by
  unfold CandidateData.bind
  dsimp only
  split
  · split
    · exact .ok _
    · exact .wrong (by decide)
  · exact .ok _

theorem directory_only (founder : String) (hash : Hash) : ∀ (fuel : Nat) (data : CandidateData)
    (directory : Directory), Only (writeDirectory founder hash fuel data directory)
  | 0, _, _ => .wrong (by decide)
  | fuel + 1, data, directory => by
    unfold writeDirectory
    dsimp only
    split <;> refine .bind ?_ fun data => .bind (put_only _ _ _ _) fun stored => ?_
    · exact .ok _
    · split
      · exact .bind (.wrong (by decide)) fun _ => .ok _
      · exact .ok _
    · exact .foldlM (fun _ _ => directory_only founder hash fuel _ _) _ _
    · split
      · exact .bind (.wrong (by decide)) fun _ => .ok _
      · exact .ok _

/-- Goes through a program that makes records. -/
local macro "only_steps" : tactic => `(tactic| repeat' first
  | exact Only.ok _
  | exact Only.wrong (by decide)
  | exact put_only _ _ _ _
  | exact bind_only _ _ _
  | exact directory_only _ _ _ _ _
  | refine Only.bind ?_ fun _ => ?_
  | refine Only.forIn (fun _ _ => ?_) _ _
  | split
  | dsimp only)

theorem attempts_only (readHead : HeadReader) (founder : String) (hash : Hash) (before next : State)
    (data : CandidateData) (row : Row) :
    Only (Fvapi.Store.attemptHead readHead founder hash before next data row) := by
  unfold Fvapi.Store.attemptHead
  only_steps

theorem records_only (readHead : HeadReader) (founder : String) (hash : Hash) (before next : State)
    (data : CandidateData) (result : Result) :
    Only (prepareRecords readHead founder hash before data next result) := by
  unfold prepareRecords
  repeat' first
    | exact attempts_only _ _ _ _ _ _ _
    | exact Only.ok _
    | exact put_only _ _ _ _
    | exact bind_only _ _ _
    | refine Only.bind ?_ fun _ => ?_
    | refine Only.forIn (fun _ _ => ?_) _ _

/-- Nothing added, nothing made. -/
theorem records_same (readHead : HeadReader) (founder : String) (hash : Hash) (state : State)
    (data : CandidateData) (result : Result) :
    prepareRecords readHead founder hash state data state result = .ok data := by
  unfold prepareRecords
  simp only [Hist.drop_eq, Hist.length_eq, List.drop_length]
  rfl

theorem records_built (readHead : HeadReader) (founder : String) (hash : Hash) (state : State)
    (data : CandidateData) :
    ServeTurn.Builds hash (prepareRecords readHead founder hash state) state data where
  adds := ServeAdds.records_step
  fails := by
    intro next result read wrong
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [records_same] at wrong
      cases wrong
    · obtain ⟨stage, known, is⟩ := records_only readHead founder hash state next data result _ wrong
      subst is
      simp only [List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl | rfl
      · exact ⟨.reference, by decide, rfl⟩
      · exact ⟨.genericEnvelope, by decide, rfl⟩
      · exact ⟨.payload, by decide, rfl⟩
      · exact ⟨.graph, by decide, rfl⟩

end Records

/-! ## The run -/

section Run

open FvapiSpec.StoreServe FvapiSpec.StoreModel FvapiSpec.Store.Formats
open FvapiProof.Store.Model (decisionError decisionEffect)
open FvapiProof.Store.ServeRead (observed)
open FvapiProof.Store.StartupCongruence (Agree EntriesAdmitted)
open FvapiProof.Store.G4Step (RootsBound DataGrows)

/-- What the engine keeps of an outcome, in the reviewed words. -/
def told : Except Fvapi.Store.DecisionError Fvapi.Store.Settled →
    Except FvapiSpec.Store.DecisionError Outcome
  | .ok settled => .ok ⟨toResult settled.result, toCounters settled.counters⟩
  | .error error => .error (decisionError error)

/-- The candidates that are left are as good as those before. -/
theorem uses_valid {now : Nat} {state : FvapiSpec.Store.State} {command : FvapiSpec.Store.Command}
    {tape rest : List FvapiSpec.Store.Entropy} (uses : Uses now state command tape rest)
    (valid : FvapiSpec.Store.EntropyValid tape) : FvapiSpec.Store.EntropyValid rest := by
  cases uses with
  | none _ _ => exact valid
  | drawn _ takes =>
    cases takes with
    | none _ _ => exact valid
    | one _ taken => exact Model.allocationRestValid valid taken
    | first _ _ taken => exact Model.allocationRestValid valid taken
    | both _ _ first second =>
      exact Model.allocationRestValid (Model.allocationRestValid valid first) second

variable {implementation : Fvapi.Store.OwnerPolicy} {hash : Fvapi.Store.Hash}
  {build : Fvapi.Store.State → Fvapi.Store.CandidateData → Fvapi.Store.State →
    Fvapi.Store.Result → Except Fvapi.Store.ReadError Fvapi.Store.CandidateData}

/-- Addresses that are right for a later state are right for this one. -/
theorem agree_before {A : FvapiSpec.Store.AddressMap} {state last : Fvapi.Store.State}
    {data later : Fvapi.Store.CandidateData} (bound : RootsBound state data)
    (grows : DataGrows data later)
    (extends_ : (toState state).authority <+: (toState last).authority)
    (agree : Agree (toAddress later.address) A
      ((toState last).authority.flatMap FvapiSpec.Store.Event.roots)) :
    Agree (toAddress data.address) A
      ((toState state).authority.flatMap FvapiSpec.Store.Event.roots) := by
  intro logical member
  refine (WriterLoop.roots_agree bound grows.2 logical member).trans (agree logical ?_)
  obtain ⟨event, inside, rooted⟩ := List.mem_flatMap.mp member
  exact List.mem_flatMap.mpr ⟨event, extends_.subset inside, rooted⟩

/-- The engine's loop from any point on: the turns that are left. -/
theorem loop_serves (bridge : OwnerBridge implementation FvapiSpec.Store.structuralPolicy)
    (builds : ∀ state data, ServeTurn.Builds hash (build state) state data)
    {before : Fvapi.Store.State} {now : Nat} {base : Fvapi.Store.CandidateData} :
    ∀ (inputs : List Value) (state : Fvapi.Store.State) (data : Fvapi.Store.CandidateData)
      (tape : List Fvapi.Store.Entropy)
      (outcomes : List (Except Fvapi.Store.DecisionError Fvapi.Store.Settled))
      (reads : List (List Fvapi.Store.ObjectKey)) (batch : Fvapi.Store.PreparedBatch),
      (toState state).Valid → EntriesAdmitted (toState state) → RootsBound state data →
      (toFacts ⟨now, tape⟩).Valid →
      Fvapi.Store.preparedLoop implementation hash before now base
        (Fvapi.Store.DevRuntime.commandParser hash) build inputs state data tape outcomes reads =
          .ok batch →
      ∃ last lastData later,
        Fvapi.Store.finalizeOutcomes before last (outcomes.reverse ++ later) =
          (batch.state, batch.outcomes) ∧
        batch.data = (if batch.state.counters.operation = last.counters.operation then lastData
          else base) ∧
        (toState last).Valid ∧ EntriesAdmitted (toState last) ∧ RootsBound last lastData ∧
        DataGrows data lastData ∧ state.counters.operation ≤ last.counters.operation ∧
        (toState state).authority <+: (toState last).authority ∧
        ∀ A, Agree (toAddress lastData.address) A
            ((toState last).authority.flatMap FvapiSpec.Store.Event.roots) →
          Serves (Convert.hash hash) now A (batch.remaining.map toEntropy) (toState state)
            (observed data.observe) inputs (tape.map toEntropy) (toState last) (later.map told)
  | [], state, data, tape, outcomes, reads, batch, valid, entries, bound, facts, ran => by
    simp only [Fvapi.Store.preparedLoop, Except.ok.injEq] at ran
    subst ran
    exact ⟨state, data, [], by rw [List.append_nil], rfl, valid, entries, bound,
      G4Step.dataGrows_refl _, Nat.le_refl _, List.prefix_refl _, fun _ _ => .nil⟩
  | input :: rest, state, data, tape, outcomes, reads, batch, valid, entries, bound, facts,
      ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    split at ran
    · cases ran
    · rename_i error parsed
      obtain ⟨last, lastData, later, finals, kept, good, all, rooted, grows, up, longer, serves⟩ :=
        loop_serves bridge builds rest _ _ _ _ _ batch valid entries bound facts ran
      refine ⟨last, lastData, .error error :: later, ?_, kept, good, all, rooted, grows, up, longer,
        fun A agree => ?_⟩
      · rw [← finals, List.reverse_cons, List.append_assoc]
        rfl
      · exact .refused (ServeTurn.turn_unread valid (agree_before bound grows longer agree) parsed)
          (serves A agree)
    · rename_i command parsed
      obtain ⟨_, _, typed⟩ := ServeTurn.prepared_rest (implementation := implementation)
        (hash := hash) (state := state) (command := command) (data := data) (build := build state)
        ⟨now, tape⟩
      have left : (toFacts ⟨now, (Fvapi.Store.decidePrepared implementation hash state command
          ⟨now, tape⟩ data (build state)).1.remaining⟩).Valid :=
        ⟨facts.1, (uses_valid (ServeTurn.proposal_uses bridge valid facts typed)
          ⟨Nat.zero_le _, facts.2⟩).2⟩
      cases outcome : (Fvapi.Store.decidePrepared implementation hash state command ⟨now, tape⟩ data
          (build state)).1.outcome with
      | error error =>
        have same := G4Step.decidePrepared_refused (policy := implementation) (hash := hash)
          (before := state) (command := command) (facts := ⟨now, tape⟩) (base := data)
          (build := build state) (fun effect is => by rw [outcome] at is; cases is)
        rw [outcome, same] at ran
        obtain ⟨last, lastData, later, finals, kept, good, all, rooted, grows, up, longer,
          serves⟩ := loop_serves bridge builds rest _ _ _ _ _ batch valid entries bound left ran
        refine ⟨last, lastData, .error error :: later, ?_, kept, good, all, rooted, grows, up,
          longer, fun A agree => ?_⟩
        · rw [← finals, List.reverse_cons, List.append_assoc]
          rfl
        · exact .refused (ServeTurn.turn_refused bridge valid facts (builds state data) bound
            (agree_before bound grows longer agree) parsed outcome) (serves A agree)
      | ok effect =>
        obtain ⟨-, decided⟩ := G4Step.decidePrepared_ok outcome
        have made := ServeTurn.prepared_adds (builds state data) outcome
        have more := made.grows
        have nextValid := G4Step.decide_valid' implementation _ bridge decided valid
        have nextBound := G4Step.decide_rootsBound decided nextValid
          (G4Step.rootsBound_keeps bound more)
        obtain ⟨_, accepted⟩ := WriterLoop.decide_public implementation _ bridge decided valid
        have step : state.counters.operation ≤ effect.state.counters.operation ∧
            EntriesAdmitted (toState effect.state) := by
          cases accepted with
          | effect applied _ _ => exact ⟨Model.applyOperation applied,
              StartupCongruence.apply_entries applied entries⟩
        have added : (toState state).authority <+: (toState effect.state).authority := by
          have extended := (G4Step.decide_extends decided).1.map toEvent
          simpa only [toState, chron_eq] using extended
        rw [outcome] at ran
        obtain ⟨last, lastData, later, finals, kept, good, all, rooted, grows, up, longer,
          serves⟩ := loop_serves bridge builds rest _ _ _ _ _ batch nextValid step.2 nextBound left
            ran
        refine ⟨last, lastData, .ok effect.settle :: later, ?_, kept, good, all, rooted,
          G4Step.dataGrows_trans more grows, Nat.le_trans step.1 up, added.trans longer,
          fun A agree => ?_⟩
        · rw [← finals, List.reverse_cons, List.append_assoc]
          rfl
        · exact .done (ServeTurn.turn_done bridge valid entries facts made
            (agree_before bound (G4Step.dataGrows_trans more grows) (added.trans longer) agree)
            (agree_before nextBound grows longer agree) parsed outcome) (serves A agree)

/-- A run of the engine is one of the reviewed text: what it changes makes one generation, for which
there is a number. -/
theorem batch_settles (bridge : OwnerBridge implementation FvapiSpec.Store.structuralPolicy)
    (builds : ∀ state data, ServeTurn.Builds hash (build state) state data)
    {before : Fvapi.Store.State} {data : Fvapi.Store.CandidateData} {now : Nat}
    {tape : List Fvapi.Store.Entropy} {inputs : List Value} {batch : Fvapi.Store.PreparedBatch}
    (valid : (toState before).Valid) (entries : EntriesAdmitted (toState before))
    (bound : RootsBound before data) (facts : (toFacts ⟨now, tape⟩).Valid)
    (room : before.generation ≤ before.counters.operation)
    (ran : Fvapi.Store.decideBatchPrepared implementation hash before now tape data inputs
      (Fvapi.Store.DevRuntime.commandParser hash) build = .ok batch) :
    Settles (Convert.hash hash) now (toAddress batch.data.address) (batch.remaining.map toEntropy)
      (toState before) (observed data.observe) inputs (tape.map toEntropy) (toState batch.state)
        (batch.outcomes.map told) := by
  unfold Fvapi.Store.decideBatchPrepared at ran
  obtain ⟨last, lastData, later, finals, kept, good, -, -, -, up, -, serves⟩ :=
    loop_serves bridge builds inputs before data tape [] [] batch valid entries bound facts ran
  unfold Fvapi.Store.finalizeOutcomes at finals
  rw [List.reverse_nil, List.nil_append] at finals
  by_cases same : last.counters.operation = before.counters.operation
  · rw [ite_eq_left same] at finals
    obtain ⟨stateIs, outcomesAre⟩ := Prod.mk.inj finals
    rw [← stateIs, ite_eq_left same.symm] at kept
    rw [← stateIs, ← outcomesAre, kept]
    exact .same (serves _ fun _ _ => rfl) same
  · rw [ite_eq_right same] at finals
    have most : last.counters.operation ≤ Fvapi.Store.maxNumber := by
      have bounds := good.2.2.2.2.1
      exact bounds ("operation", last.counters.operation) (by
        simp [FvapiSpec.Store.counterPairs, toState, toCounters])
    have fits : before.generation < Fvapi.Store.maxNumber := by omega
    rw [ite_eq_left fits] at finals
    obtain ⟨stateIs, outcomesAre⟩ := Prod.mk.inj finals
    rw [← stateIs, ite_eq_left rfl] at kept
    rw [← stateIs, ← outcomesAre, kept]
    exact .commits (serves _ fun _ _ => rfl) (by
      show before.counters.operation < last.counters.operation
      omega)

end Run

end FvapiProof.Store.ServeLoop
