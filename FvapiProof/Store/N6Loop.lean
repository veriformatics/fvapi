import FvapiProof.Store.N6Chain
import FvapiProof.Store.ModelDemand

open private Fvapi.Store.typedProposal Fvapi.Store.preparedLoop Fvapi.Store.preparedLoopWith
  Fvapi.Store.proposalDemand Fvapi.Store.preparedDemandLoop Fvapi.Store.preparedDemandLoopWith
  Fvapi.Store.propose from FvapiRef.Store.Apply

/-! Store walks SW-N6a: the driver's indexed decision paths = the frozen ones. With exact
committed indexes for the batch base, the checker-parameterized pure decision + batch loop over
`constructionValidIdx` + `prepareRecordsIdx` equal `decidePreparedFast` / `preparedLoop` over
`constructionValid` + `prepareRecords historyHead?` (every outcome, read list, tape, state,
data):
each serial state extends the base. -/
namespace FvapiProof.Store.N6Loop

open Fvapi.Store FvapiProof.Store.N6Index FvapiProof.Store.N6Chain

/-- An accepted prepared decision's state = its typed proposal ⇒ it extends the command state. -/
theorem decidePreparedFast_extends (policy : OwnerPolicy) (hash : Hash) (state : State)
    (command : Command) (facts : Facts) (data : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) (effect : Effect)
    (accepted : (decidePreparedFast policy hash state command facts data build).1.outcome =
      .ok effect) :
    Extends state effect.state := by
  have grown := typedProposal_extends policy state command facts
  unfold decidePreparedFast at accepted
  generalize Fvapi.Store.typedProposal policy state command facts = proposal at grown accepted
  obtain ⟨next, result, remaining⟩ := proposal
  simp only at grown accepted
  repeat' split at accepted
  all_goals first
    | (simp only [Except.ok.injEq] at accepted; subst accepted; exact grown)
    | cases accepted

/-- The driver's single decision (`apply`) = the frozen prepared decision. -/
theorem decidePreparedFastWith_eq {gens : GenIndex} {rows : RowIndex} {base before : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base) (grown : Extends base before)
    (policy : OwnerPolicy) (hash : Hash) (command : Command) (facts : Facts)
    (data : CandidateData) (founder : String) :
    decidePreparedFastWith (constructionValidIdx gens rows base) policy hash before command facts
        data (prepareRecordsIdx gens rows base founder hash before) =
      decidePreparedFast policy hash before command facts data
        (prepareRecords historyHead? founder hash before) := by
  have proposalGrown := extends_trans grown (typedProposal_extends policy before command facts)
  unfold decidePreparedFastWith decidePreparedFast
  generalize Fvapi.Store.typedProposal policy before command facts = proposal at proposalGrown ⊢
  obtain ⟨next, result, remaining⟩ := proposal
  simp only at proposalGrown ⊢
  cases result with
  | error e => rfl
  | ok result =>
    dsimp only
    rw [prepareRecordsIdx_eq genExact rowExact grown proposalGrown]
    simp only [constructionValidIdx_eq genExact rowExact proposalGrown]

/-- The driver's pure batch loop = the frozen loop, from any serial state extending the base. -/
theorem preparedLoopWith_eq {ρ ε : Type} {gens : GenIndex} {rows : RowIndex} {base : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base) (policy : OwnerPolicy)
    (hash : Hash) (before : State) (now : Nat) (start : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (founder : String) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey)),
      Extends base state →
      Fvapi.Store.preparedLoopWith (constructionValidIdx gens rows base) policy hash before now
          start parse (prepareRecordsIdx gens rows base founder hash) inputs state data remaining
          outcomes reads =
        Fvapi.Store.preparedLoop policy hash before now start parse
          (prepareRecords historyHead? founder hash) inputs state data remaining outcomes reads
  | [], _, _, _, _, _, _ => by
    simp only [Fvapi.Store.preparedLoopWith, Fvapi.Store.preparedLoop]
  | input :: rest, state, data, remaining, outcomes, reads, grown => by
    simp only [Fvapi.Store.preparedLoopWith, Fvapi.Store.preparedLoop]
    cases parse state data input with
    | error e => rfl
    | ok parsed =>
      cases parsed with
      | error e =>
        exact preparedLoopWith_eq genExact rowExact policy hash before now start parse founder rest
          state data remaining _ _ grown
      | ok command =>
        dsimp only
        rw [decidePrepared_eq_fast, decidePreparedFastWith_eq genExact rowExact grown]
        have nextGrown : Extends base (match (decidePreparedFast policy hash state command
            ⟨now, remaining⟩ data (prepareRecords historyHead? founder hash state)).1.outcome with
            | .ok effect => effect.state | .error _ => state) := by
          split
          · rename_i effect accepted
            exact extends_trans grown (decidePreparedFast_extends _ _ _ _ _ _ _ effect accepted)
          · exact grown
        exact preparedLoopWith_eq genExact rowExact policy hash before now start parse founder rest
          _ _ _ _ _ nextGrown

/-- The driver's pure batch (`batch`) = the frozen `decideBatchPrepared`. -/
theorem decideBatchPreparedWith_eq {ρ ε : Type} {gens : GenIndex} {rows : RowIndex}
    {base : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base) (policy : OwnerPolicy)
    (hash : Hash) (now : Nat) (entropy : List Entropy) (start : CandidateData) (inputs : List ρ)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (founder : String) :
    decideBatchPreparedWith (constructionValidIdx gens rows base) policy hash base now entropy
        start inputs parse (prepareRecordsIdx gens rows base founder hash) =
      decideBatchPrepared policy hash base now entropy start inputs parse
        (prepareRecords historyHead? founder hash) :=
  preparedLoopWith_eq genExact rowExact policy hash base now start parse founder inputs base start
    entropy [] [] (extends_refl base)

/-! ### The demand path: program equality (acquisition tags included) -/

/-- `value` = a result some run of `program` can return. -/
inductive Leaf {α : Type} : EntropyDemand α → α → Prop
  | done (value : α) : Leaf (.done value) value
  | next (command : Option Nat) (resume : Entropy → EntropyDemand α) (fact : Entropy)
      (value : α) : Leaf (resume fact) value → Leaf (.next command resume) value

theorem bind_congr_leaf {α β : Type} : ∀ (program : EntropyDemand α)
    {k k' : α → EntropyDemand β}, (∀ value, Leaf program value → k value = k' value) →
      program.bind k = program.bind k'
  | .done value, _, _, same => by
    simp only [EntropyDemand.bind]
    exact same value (.done value)
  | .next command resume, _, _, same => by
    simp only [EntropyDemand.bind]
    congr 1
    funext fact
    exact bind_congr_leaf (resume fact) fun value leaf =>
      same value (.next command resume fact value leaf)

theorem leaf_bind {α β : Type} : ∀ (program : EntropyDemand α) {k : α → EntropyDemand β}
    {value : β}, Leaf (program.bind k) value → ∃ first, Leaf program first ∧ Leaf (k first) value
  | .done first, _, _, leaf => ⟨first, .done first, leaf⟩
  | .next command resume, _, _, leaf => by
    simp only [EntropyDemand.bind] at leaf
    cases leaf with
    | next _ _ fact _ inner =>
      obtain ⟨first, here, rest⟩ := leaf_bind (resume fact) inner
      exact ⟨first, .next command resume fact first here, rest⟩

theorem leaf_serving {α : Type} (command : Nat) : ∀ (program : EntropyDemand α) {value : α},
    Leaf (program.serving command) value → Leaf program value
  | .done _, _, leaf => by
    simp only [EntropyDemand.serving] at leaf
    exact leaf
  | .next tag resume, _, leaf => by
    simp only [EntropyDemand.serving] at leaf
    cases leaf with
    | next _ _ fact _ inner =>
      exact .next tag resume fact _ (leaf_serving command (resume fact) inner)

theorem leaf_done {α : Type} {value result : α} (leaf : Leaf (.done value) result) :
    result = value := by
  cases leaf
  rfl

/-- Every leaf of `program` satisfies `P`. -/
def AllLeaves {α : Type} (P : α → Prop) (program : EntropyDemand α) : Prop :=
  ∀ value, Leaf program value → P value

theorem allLeaves_done {α : Type} {P : α → Prop} {value : α} (holds : P value) :
    AllLeaves P (.done value) := fun _ leaf => by
  rw [leaf_done leaf]
  exact holds

theorem allLeaves_bind {α β : Type} {P : β → Prop} {program : EntropyDemand α}
    {k : α → EntropyDemand β} (each : ∀ first, Leaf program first → AllLeaves P (k first)) :
    AllLeaves P (program.bind k) := fun _ leaf => by
  obtain ⟨first, here, rest⟩ := leaf_bind program leaf
  exact each first here _ rest

/-- Every result of a demand proposal extends its state (rejections keep it). -/
theorem proposalDemand_extends (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    AllLeaves (fun value => Extends state value.1)
      (Fvapi.Store.proposalDemand policy state command facts) := by
  simp only [Fvapi.Store.proposalDemand, Pure.pure, Bind.bind]
  repeat' split
  all_goals first
    | exact allLeaves_done (extends_refl _)
    | (apply allLeaves_bind
       intro first _
       obtain ⟨allocation, consumed⟩ := first
       dsimp only
       repeat' split
       all_goals first
         | exact allLeaves_done (extends_refl _)
         | exact allLeaves_done (propose_extends ‹_›))

/-- An accepted demand decision's state = its proposal ⇒ it extends the command state. -/
theorem decidePreparedDemand_extends (policy : OwnerPolicy) (hash : Hash) (state : State)
    (command : Command) (facts : Facts) (data : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    AllLeaves (fun value => ∀ effect, value.1.outcome = .ok effect → Extends state effect.state)
      (decidePreparedDemand policy hash state command facts data build) := by
  simp only [decidePreparedDemand, Pure.pure, Bind.bind]
  apply allLeaves_bind
  intro first leaf
  have grown := proposalDemand_extends policy state command facts first leaf
  obtain ⟨proposal, result, consumed⟩ := first
  dsimp only at grown ⊢
  repeat' split
  all_goals
    apply allLeaves_done
    intro effect accepted
  all_goals first
    | (cases accepted; done)
    | (cases accepted; exact grown)

/-- The driver's demand decision = the frozen demand decision: equal programs (acquisition
tags, consumed facts, outcomes, reads and data included). -/
theorem decidePreparedDemandWith_eq {gens : GenIndex} {rows : RowIndex} {base before : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base) (grown : Extends base before)
    (policy : OwnerPolicy) (hash : Hash) (command : Command) (facts : Facts)
    (data : CandidateData) (founder : String) :
    decidePreparedDemandWith (constructionValidIdx gens rows base) policy hash before command
        facts data (prepareRecordsIdx gens rows base founder hash before) =
      decidePreparedDemand policy hash before command facts data
        (prepareRecords historyHead? founder hash before) := by
  simp only [decidePreparedDemandWith, decidePreparedDemand, Bind.bind]
  apply bind_congr_leaf
  intro first leaf
  have proposalGrown :=
    extends_trans grown (proposalDemand_extends policy before command facts first leaf)
  obtain ⟨proposal, result, consumed⟩ := first
  dsimp only at proposalGrown ⊢
  cases result with
  | error e => rfl
  | ok result =>
    dsimp only
    rw [prepareRecordsIdx_eq genExact rowExact grown proposalGrown]
    simp only [constructionValidIdx_eq genExact rowExact proposalGrown]

/-- The driver's demand batch loop = the frozen loop (equal programs). -/
theorem preparedDemandLoopWith_eq {ρ ε : Type} {gens : GenIndex} {rows : RowIndex}
    {base : State} (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (policy : OwnerPolicy) (hash : Hash) (before : State) (facts : Facts) (start : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (founder : String) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (consumed : List Entropy), Extends base state →
      Fvapi.Store.preparedDemandLoopWith (constructionValidIdx gens rows base) policy hash before
          facts start parse (prepareRecordsIdx gens rows base founder hash) inputs state data
          outcomes reads consumed =
        Fvapi.Store.preparedDemandLoop policy hash before facts start parse
          (prepareRecords historyHead? founder hash) inputs state data outcomes reads consumed
  | [], _, _, _, _, _, _ => by
    simp only [Fvapi.Store.preparedDemandLoopWith, Fvapi.Store.preparedDemandLoop]
  | input :: rest, state, data, outcomes, reads, consumed, grown => by
    simp only [Fvapi.Store.preparedDemandLoopWith, Fvapi.Store.preparedDemandLoop]
    cases parse state data input with
    | error e => rfl
    | ok parsed =>
      cases parsed with
      | error e =>
        exact preparedDemandLoopWith_eq genExact rowExact policy hash before facts start parse
          founder rest state data _ _ consumed grown
      | ok command =>
        dsimp only
        rw [decidePreparedDemandWith_eq genExact rowExact grown]
        apply bind_congr_leaf
        intro first leaf
        obtain ⟨decision, nextData⟩ := first
        have nextGrown : Extends base (match decision.outcome with
            | .ok effect => effect.state | .error _ => state) := by
          split
          · rename_i effect accepted
            exact extends_trans grown (decidePreparedDemand_extends policy hash state command facts
              data (prepareRecords historyHead? founder hash state) (decision, nextData)
              (leaf_serving _ _ leaf) effect accepted)
          · exact grown
        exact preparedDemandLoopWith_eq genExact rowExact policy hash before facts start parse
          founder rest _ _ _ _ _ nextGrown

/-- The driver's model batch (`batchEvaluation`) = the frozen demand batch (equal programs). -/
theorem decideBatchPreparedDemandWith_eq {ρ ε : Type} {gens : GenIndex} {rows : RowIndex}
    {base : State} (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (policy : OwnerPolicy) (hash : Hash) (facts : Facts) (start : CandidateData) (inputs : List ρ)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (founder : String) :
    decideBatchPreparedDemandWith (constructionValidIdx gens rows base) policy hash base facts
        start inputs parse (prepareRecordsIdx gens rows base founder hash) =
      decideBatchPreparedDemand policy hash base facts start inputs parse
        (prepareRecords historyHead? founder hash) :=
  preparedDemandLoopWith_eq genExact rowExact policy hash base facts start parse founder inputs
    base start [] [] [] (extends_refl base)

end FvapiProof.Store.N6Loop
