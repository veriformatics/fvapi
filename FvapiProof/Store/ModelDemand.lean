import FvapiProof.Store.SurfacePrivate
import Fvapi.Store.Apply

open private Fvapi.Store.typedProposal Fvapi.Store.proposalDemand Fvapi.Store.preparedDemandLoop
  Fvapi.Store.propose Fvapi.Store.missing Fvapi.Store.conflicts Fvapi.Store.mismatchedIntent
  Fvapi.Store.overflowing Fvapi.Store.preparedLoop Fvapi.Store.finalizeOutcomes
  from Fvapi.Store.Apply

/-! W4 (E-A41/E-A26): the resumable decision evaluator — every allocator result supplied through
a suspended `EntropyDemand` — equals the frozen pure decision over the realized entropy tape:
`allocateDemand`/`allocateCommandDemand` refine `allocate`/`allocateCommand`,
`proposalDemand` refines `typedProposal`, `decidePreparedDemand` refines `decidePrepared` and
`decideBatchPreparedDemand` refines `decideBatchPrepared` (state, outcomes, reads, data and the
untouched tape suffix). -/
namespace FvapiProof.Store.ModelDemand

open Fvapi.Store

/-! ## `EntropyDemand.run` algebra -/

theorem run_done {α : Type} (v : α) (facts : List Entropy) :
    (EntropyDemand.done v).run facts = (v, facts) := rfl

theorem run_bind {α β : Type} (p : EntropyDemand α) (k : α → EntropyDemand β) :
    ∀ facts, (p.bind k).run facts = (k (p.run facts).1).run (p.run facts).2 := by
  induction p with
  | done v => intro facts; rfl
  | next c resume ih =>
    intro facts
    cases facts with
    | nil => exact ih .unavailable []
    | cons f rest => exact ih f rest

theorem run_bindM {α β : Type} (p : EntropyDemand α) (k : α → EntropyDemand β)
    (facts : List Entropy) : (p >>= k).run facts = (k (p.run facts).1).run (p.run facts).2 :=
  run_bind p k facts

theorem run_pure {α : Type} (v : α) (facts : List Entropy) :
    (pure v : EntropyDemand α).run facts = (v, facts) := rfl

theorem run_serving {α : Type} (command : Nat) (p : EntropyDemand α) :
    ∀ facts, (p.serving command).run facts = p.run facts := by
  induction p with
  | done v => intro facts; rfl
  | next c resume ih =>
    intro facts
    cases facts with
    | nil => exact ih .unavailable []
    | cons f rest => exact ih f rest

/-! ## Allocation -/

/-- Same result and untouched tape suffix as the pure eight-candidate allocator. -/
theorem allocateDemandWith_run (used : String → Bool) : ∀ (n : Nat) (tape : List Entropy),
    ((allocateDemandWith used n).run tape).1.1 = (allocateWith used n tape).1 ∧
    ((allocateDemandWith used n).run tape).2 = (allocateWith used n tape).2 := by
  intro n
  induction n with
  | zero => intro tape; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro tape
    cases tape with
    | nil => exact ⟨rfl, rfl⟩
    | cons fact rest =>
      cases fact with
      | unavailable => exact ⟨rfl, rfl⟩
      | candidate c =>
        by_cases bad : c.utf8ByteSize ≠ 32 ∨ c.toList.all lowerHex ≠ true
        · simp only [allocateDemandWith, allocateWith, EntropyDemand.run, bad, ↓reduceIte, and_self]
        · by_cases hused : used c = true
          · by_cases hzero : n = 0
            · subst hzero
              simp only [allocateDemandWith, allocateWith, EntropyDemand.run, bad, hused,
                  ↓reduceIte,
                and_self]
            · simp only [allocateDemandWith, allocateWith, EntropyDemand.run, bad, hused, hzero,
                ↓reduceIte]
              rw [run_bind]
              obtain ⟨h₁, h₂⟩ := ih rest
              generalize hout : (allocateDemandWith used n).run rest = out at h₁ h₂
              obtain ⟨⟨result, consumed⟩, rest'⟩ := out
              exact ⟨h₁, h₂⟩
          · simp only [allocateDemandWith, allocateWith, EntropyDemand.run, bad, hused,
              Bool.false_eq_true, ↓reduceIte, and_self]

/-- Running `allocateDemandWith used n` then a continuation = the continuation on the pure
allocator's result (with its acquisition record) from the pure allocator's untouched suffix. -/
theorem run_allocate_bind {β : Type} (used : String → Bool) (n : Nat) (tape : List Entropy)
    (k : Except AllocationError String × List Entropy → EntropyDemand β) :
    (allocateDemandWith used n >>= k).run tape =
      (k ((allocateWith used n tape).1, ((allocateDemandWith used n).run tape).1.2)).run
        (allocateWith used n tape).2 := by
  show ((allocateDemandWith used n).bind k).run tape = _
  rw [run_bind]
  obtain ⟨h₁, h₂⟩ := allocateDemandWith_run used n tape
  rw [← h₁, ← h₂]

theorem allocateDemand_run (used : List String) (n : Nat) (tape : List Entropy) :
    ((allocateDemand used n).run tape).1.1 = (allocate used n tape).1 ∧
    ((allocateDemand used n).run tape).2 = (allocate used n tape).2 :=
  allocateDemandWith_run used.contains n tape

/-- `run_allocate_bind` for a membership list (`allocateDemand used = allocateDemandWith
used.contains`): the cursor-handle allocator. -/
theorem run_allocateDemand_bind {β : Type} (used : List String) (n : Nat) (tape : List Entropy)
    (k : Except AllocationError String × List Entropy → EntropyDemand β) :
    (allocateDemand used n >>= k).run tape =
      (k ((allocate used n tape).1, ((allocateDemand used n).run tape).1.2)).run
        (allocate used n tape).2 :=
  run_allocate_bind used.contains n tape k

/-- A pure selection with its (proposal-unused) tape field cleared, as the demand allocator
returns it. -/
def strip (x : Except AllocationError Selection) : Except AllocationError Selection :=
  x.map fun selection => { selection with remaining := [] }

theorem allocateCommandDemand_run (s : State) (c : Command) (now : Nat) (tape : List Entropy) :
    ((allocateCommandDemand s c).run tape).1.1 = strip (allocateCommand s c ⟨now, tape⟩).1 ∧
    ((allocateCommandDemand s c).run tape).2 = (allocateCommand s c ⟨now, tape⟩).2 := by
  unfold allocateCommandDemand allocateCommand
  cases hrow : needsRow s c
  · cases hans : needsAnswer c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [run_allocate_bind]
      generalize ((allocateDemandWith (allocatedHas s) 8).run tape).1.2 = consumed
      generalize allocateWith (allocatedHas s) 8 tape = out
      obtain ⟨result, rest⟩ := out
      cases result <;> exact ⟨rfl, rfl⟩
  · simp only [↓reduceIte]
    rw [run_allocate_bind]
    generalize ((allocateDemandWith (allocatedHas s) 8).run tape).1.2 = rowConsumed
    generalize allocateWith (allocatedHas s) 8 tape = out
    obtain ⟨result, rest⟩ := out
    cases result with
    | error e => exact ⟨rfl, rfl⟩
    | ok row =>
      cases hans : needsAnswer c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, rfl⟩
      · simp only [↓reduceIte]
        rw [run_allocate_bind]
        generalize ((allocateDemandWith (fun id => id == row || allocatedHas s id) 8).run
            rest).1.2 = answerConsumed
        generalize allocateWith (fun id => id == row || allocatedHas s id) 8 rest = out'
        obtain ⟨answer, remaining⟩ := out'
        cases answer <;> exact ⟨rfl, rfl⟩

/-! ## Proposal -/

/-- `propose` reads the facts' clock and the selection's ids alone. -/
theorem propose_facts (s : State) (c : Command) (now : Nat) (a b : List Entropy)
    (ids : Selection) (r : List Entropy) :
    Fvapi.Store.propose s c ⟨now, a⟩ { ids with remaining := r } =
      Fvapi.Store.propose s c ⟨now, b⟩ ids := rfl

/-- The demand proposal (config facts `ids`, allocator results from the tape) = the pure typed
proposal over the realized tape: same state, result and untouched tape suffix. -/
theorem proposalDemand_run (policy : OwnerPolicy) (state : State) (command : Command)
    (now : Nat) (ids tape : List Entropy) (hids : Facts.Valid ⟨now, ids⟩)
    (htape : Facts.Valid ⟨now, tape⟩) :
    ((Fvapi.Store.proposalDemand policy state command ⟨now, ids⟩).run tape).1.1 =
      (Fvapi.Store.typedProposal policy state command ⟨now, tape⟩).1 ∧
    ((Fvapi.Store.proposalDemand policy state command ⟨now, ids⟩).run tape).1.2.1 =
      (Fvapi.Store.typedProposal policy state command ⟨now, tape⟩).2.1 ∧
    ((Fvapi.Store.proposalDemand policy state command ⟨now, ids⟩).run tape).2 =
      (Fvapi.Store.typedProposal policy state command ⟨now, tape⟩).2.2 := by
  simp only [Fvapi.Store.proposalDemand, Fvapi.Store.typedProposal]
  by_cases g : ¬ Facts.Valid ⟨now, tape⟩ ∨ ¬ commandWellFormed ⟨now, tape⟩ command ∨
      ¬ commandStructure state ⟨now, tape⟩ command
  · have g' : ¬ Facts.Valid ⟨now, ids⟩ ∨ ¬ commandWellFormed ⟨now, ids⟩ command ∨
        ¬ commandStructure state ⟨now, ids⟩ command := by
      rcases g with g | g | g
      · exact absurd htape g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr g)
    simp only [g, g', ↓reduceIte]
    exact ⟨rfl, rfl, rfl⟩
  · have g' : ¬ (¬ Facts.Valid ⟨now, ids⟩ ∨ ¬ commandWellFormed ⟨now, ids⟩ command ∨
        ¬ commandStructure state ⟨now, ids⟩ command) := by
      intro h
      apply g
      rcases h with h | h | h
      · exact absurd hids h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    simp only [g, g', ↓reduceIte]
    by_cases hcb : callerBindings state command
    · simp only [hcb, not_true_eq_false, ↓reduceIte]
      by_cases hbasis : basisInvalid state command
      · simp only [hbasis, ↓reduceIte]
        exact ⟨rfl, rfl, rfl⟩
      · simp only [hbasis, ↓reduceIte]
        cases hm : Fvapi.Store.missing state command with
        | some e => exact ⟨rfl, rfl, rfl⟩
        | none =>
          cases hc : Fvapi.Store.conflicts state command with
          | some e => exact ⟨rfl, rfl, rfl⟩
          | none =>
            cases hmi : Fvapi.Store.mismatchedIntent state command
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases howner : ownerAllowed policy state command
              · simp only [howner, not_true_eq_false, ↓reduceIte]
                rw [run_bindM]
                obtain ⟨h₁, h₂⟩ := allocateCommandDemand_run state command now tape
                generalize (allocateCommandDemand state command).run tape = out at h₁ h₂ ⊢
                generalize allocateCommand state command ⟨now, tape⟩ = pure at h₁ h₂ ⊢
                obtain ⟨⟨allocation, consumed⟩, rest⟩ := out
                obtain ⟨pureAllocation, remaining⟩ := pure
                simp only at h₁ h₂
                subst h₁
                subst h₂
                cases pureAllocation with
                | error e => exact ⟨rfl, rfl, rfl⟩
                | ok selection =>
                  simp only [strip, Except.map]
                  rw [propose_facts state command now ids tape selection []]
                  cases Fvapi.Store.propose state command ⟨now, tape⟩ selection with
                  | error e => exact ⟨rfl, rfl, rfl⟩
                  | ok proposed =>
                    obtain ⟨next, result⟩ := proposed
                    dsimp only
                    cases Fvapi.Store.overflowing next command <;> exact ⟨rfl, rfl, rfl⟩
              · simp only [howner, not_false_eq_true, ↓reduceIte]
                exact ⟨rfl, rfl, rfl⟩
            · simp only [↓reduceIte]
              exact ⟨rfl, rfl, rfl⟩
    · simp only [hcb, not_false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl, rfl⟩

/-! ## Decision -/

/-- Neither the root set nor the construction check reads the input's facts. -/
theorem candidateRoots_facts (before : State) (command : Command) (f₁ f₂ : Facts)
    (address : AddressMap) (objects : ObjectObservations) (proposal : State) :
    candidateRoots ⟨before, command, f₁, address, objects⟩ proposal =
      candidateRoots ⟨before, command, f₂, address, objects⟩ proposal := rfl

theorem constructionValid_facts (hash : Hash) (before : State) (command : Command)
    (f₁ f₂ : Facts) (address : AddressMap) (objects : ObjectObservations) (proposal : State)
    (cache : ReadCache) :
    constructionValid hash ⟨before, command, f₁, address, objects⟩ proposal cache =
      constructionValid hash ⟨before, command, f₂, address, objects⟩ proposal cache := rfl

/-- The demand decision over config facts `ids` = the pure prepared decision over the realized
tape: same outcome, reads, retained data and untouched tape suffix. -/
theorem decidePreparedDemand_run (policy : OwnerPolicy) (hash : Hash) (before : State)
    (command : Command) (now : Nat) (ids tape : List Entropy) (base : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩) :
    ((decidePreparedDemand policy hash before command ⟨now, ids⟩ base build).run tape).1.1.outcome =
      (decidePrepared policy hash before command ⟨now, tape⟩ base build).1.outcome ∧
    ((decidePreparedDemand policy hash before command ⟨now, ids⟩ base build).run tape).1.1.reads =
      (decidePrepared policy hash before command ⟨now, tape⟩ base build).1.reads ∧
    ((decidePreparedDemand policy hash before command ⟨now, ids⟩ base build).run tape).1.2 =
      (decidePrepared policy hash before command ⟨now, tape⟩ base build).2 ∧
    ((decidePreparedDemand policy hash before command ⟨now, ids⟩ base build).run tape).2 =
      (decidePrepared policy hash before command ⟨now, tape⟩ base build).1.remaining := by
  rw [decidePrepared_eq_fast]
  simp only [decidePreparedDemand, decidePreparedFast]
  rw [run_bindM]
  obtain ⟨h₁, h₂, h₃⟩ := proposalDemand_run policy before command now ids tape hids htape
  generalize (Fvapi.Store.proposalDemand policy before command ⟨now, ids⟩).run tape = out
    at h₁ h₂ h₃ ⊢
  generalize Fvapi.Store.typedProposal policy before command ⟨now, tape⟩ = pure at h₁ h₂ h₃ ⊢
  obtain ⟨⟨proposal, result, consumed⟩, rest⟩ := out
  obtain ⟨pureProposal, pureResult, remaining⟩ := pure
  simp only at h₁ h₂ h₃
  subst h₁
  subst h₂
  subst h₃
  cases result with
  | error e => exact ⟨rfl, rfl, rfl, rfl⟩
  | ok result =>
    dsimp only
    cases build base proposal result with
    | error e => exact ⟨rfl, rfl, rfl, rfl⟩
    | ok data =>
      dsimp only
      rw [candidateRoots_facts before command ⟨now, consumed⟩ ⟨now, tape⟩]
      generalize visitList hash data.observe [] (candidateRoots
        ⟨before, command, ⟨now, tape⟩, data.address, data.observe⟩ proposal) = visited
      obtain ⟨loaded, reads⟩ := visited
      cases loaded with
      | error e => exact ⟨rfl, rfl, rfl, rfl⟩
      | ok cache =>
        dsimp only
        rw [constructionValid_facts hash before command ⟨now, consumed⟩ ⟨now, tape⟩]
        by_cases hvalid : constructionValid hash
            ⟨before, command, ⟨now, tape⟩, data.address, data.observe⟩ proposal cache = true
        · simp only [hvalid, ↓reduceIte]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · simp only [hvalid]
          exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Batch -/

/-- A run consumes a prefix: its untouched suffix holds only tape events. -/
theorem run_subset {α : Type} (p : EntropyDemand α) :
    ∀ tape, ∀ e ∈ (p.run tape).2, e ∈ tape := by
  induction p with
  | done v => intro tape e he; exact he
  | next c resume ih =>
    intro tape e he
    cases tape with
    | nil => exact ih .unavailable [] e he
    | cons f rest => exact List.mem_cons_of_mem f (ih f rest e he)

theorem valid_subset {now : Nat} {tape rest : List Entropy} (h : Facts.Valid ⟨now, tape⟩)
    (sub : ∀ e ∈ rest, e ∈ tape) : Facts.Valid ⟨now, rest⟩ :=
  ⟨h.1, fun e he => h.2 e (sub e he)⟩

/-- A demand batch run against a pure prepared batch: the same transport failure, or the same
state, retained data, outcomes and reads with the run's untouched suffix = the pure remainder. -/
def BatchAgree {ε : Type} : Except ε DemandBatch × List Entropy → Except ε PreparedBatch → Prop
  | (.error e₁, _), .error e₂ => e₁ = e₂
  | (.ok d, rest), .ok p => d.state = p.state ∧ d.data = p.data ∧ d.outcomes = p.outcomes ∧
      d.reads = p.reads ∧ rest = p.remaining
  | _, _ => False

theorem loop_run {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash) (before : State) (now : Nat)
    (ids : List Entropy) (base : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    (hids : Facts.Valid ⟨now, ids⟩) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (consumed : List Entropy), Facts.Valid ⟨now, remaining⟩ →
      BatchAgree ((Fvapi.Store.preparedDemandLoop policy hash before ⟨now, ids⟩ base parse build
          inputs state data outcomes reads consumed).run remaining)
        (Fvapi.Store.preparedLoop policy hash before now base parse build inputs state data
          remaining outcomes reads) := by
  intro inputs
  induction inputs with
  | nil =>
    intro state data remaining outcomes reads consumed _
    simp only [Fvapi.Store.preparedDemandLoop, Fvapi.Store.preparedLoop]
    generalize Fvapi.Store.finalizeOutcomes before state outcomes.reverse = finalized
    obtain ⟨final, outcomes'⟩ := finalized
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons input rest ih =>
    intro state data remaining outcomes reads consumed hvalid
    simp only [Fvapi.Store.preparedDemandLoop, Fvapi.Store.preparedLoop]
    cases parse state data input with
    | error e => rfl
    | ok parsed =>
      cases parsed with
      | error error => exact ih state data remaining _ _ consumed hvalid
      | ok command =>
        dsimp only
        rw [run_bind, run_serving]
        obtain ⟨h₁, h₂, h₃, h₄⟩ := decidePreparedDemand_run policy hash state command now ids
          remaining data (build state) hids hvalid
        have hsub := run_subset
          (decidePreparedDemand policy hash state command ⟨now, ids⟩ data (build state)) remaining
        generalize (decidePreparedDemand policy hash state command ⟨now, ids⟩ data
          (build state)).run remaining = out at h₁ h₂ h₃ h₄ hsub ⊢
        generalize decidePrepared policy hash state command ⟨now, remaining⟩ data (build state) =
          pure at h₁ h₂ h₃ h₄ ⊢
        obtain ⟨⟨decision, nextData⟩, rest'⟩ := out
        obtain ⟨pureDecision, pureData⟩ := pure
        simp only at h₁ h₂ h₃ h₄ hsub
        subst h₃
        subst h₄
        dsimp only
        rw [h₁, h₂]
        exact ih _ _ _ _ _ _ (valid_subset hvalid hsub)

/-- W4 headline: the resumable decision batch (config facts `ids`, every allocator result through
a suspended demand) run on the realized entropy tape = the pure prepared batch over that tape. -/
theorem decideBatchPreparedDemand_run {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash)
    (before : State) (now : Nat) (ids tape : List Entropy) (base : CandidateData)
    (inputs : List ρ) (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩) :
    BatchAgree ((decideBatchPreparedDemand policy hash before ⟨now, ids⟩ base inputs parse
        build).run tape)
      (decideBatchPrepared policy hash before now tape base inputs parse build) :=
  loop_run policy hash before now ids base parse build hids inputs before base tape [] [] [] htape

#print axioms decideBatchPreparedDemand_run

end FvapiProof.Store.ModelDemand
