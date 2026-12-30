import FvapiProof.Store.K7Chain

open private Fvapi.Store.typedProposal Fvapi.Store.proposalDemand
  Fvapi.Store.preparedDemandLoopWith Fvapi.Store.propose from FvapiRef.Store.Apply

/-! Store walks SW-K7, the model's demand path: the shipped checker's demand decision + batch loop
= the indexed ones as programs (acquisition tags, consumed facts, outcomes, reads, data). The
checker runs only at a `proposalDemand` leaf with an accepted proposal; such a leaf is reached by
serving valid facts (the allocator turns an unavailable, malformed or exhausted draw into an error
leaf), so its proposal = the typed proposal over those facts (`proposalDemand_run`) and is valid. -/
namespace FvapiProof.Store.K7Demand

open Fvapi.Store FvapiProof.Store.K7Step FvapiProof.Store.K7Chain FvapiProof.Store.G4Step
  FvapiProof.Store.N6Index FvapiProof.Store.N6Loop FvapiProof.Store.K2Clean

variable {hash : Fvapi.Store.Hash}

/-! ### Leaves reached by valid served facts -/

/-- `Facts.Valid`'s per-fact clause. -/
def FactValid : Entropy → Prop
  | .candidate s => Hex 32 s
  | .unavailable => True

/-- `v` is reached in `p` by serving `served`, each fact valid. -/
inductive ValidLeaf {α : Type} : EntropyDemand α → α → List Entropy → Prop
  | done (v : α) : ValidLeaf (.done v) v []
  | next (command : Option Nat) (resume : Entropy → EntropyDemand α) (fact : Entropy) (v : α)
      (served : List Entropy) :
      FactValid fact → ValidLeaf (resume fact) v served →
        ValidLeaf (.next command resume) v (fact :: served)

theorem validLeaf_run {α : Type} : ∀ {p : EntropyDemand α} {v : α} {served : List Entropy},
    ValidLeaf p v served → p.run served = (v, [])
  | _, _, _, .done _ => rfl
  | _, _, _, .next _ _ _ _ _ _ inner => by
    simp only [EntropyDemand.run]
    exact validLeaf_run inner

theorem validLeaf_facts {α : Type} : ∀ {p : EntropyDemand α} {v : α} {served : List Entropy},
    ValidLeaf p v served → ∀ f ∈ served, FactValid f
  | _, _, _, .done _ => by simp
  | _, _, _, .next _ _ _ _ _ h inner => by
    intro f hf
    rcases List.mem_cons.mp hf with same | rest
    · rw [same]
      exact h
    · exact validLeaf_facts inner f rest

theorem validLeaf_bind {α β : Type} {k : α → EntropyDemand β} {v : β} {s2 : List Entropy} :
    ∀ {p : EntropyDemand α} {a : α} {s1 : List Entropy}, ValidLeaf p a s1 →
      ValidLeaf (k a) v s2 → ValidLeaf (p.bind k) v (s1 ++ s2)
  | _, _, _, .done _, second => by
    simp only [EntropyDemand.bind, List.nil_append]
    exact second
  | _, _, _, .next command resume fact _ served h inner, second => by
    simp only [EntropyDemand.bind, List.cons_append]
    exact .next command _ fact v _ h (validLeaf_bind inner second)

theorem facts_valid {now : Nat} {served : List Entropy} (clock : now ≤ maxNumber)
    (each : ∀ f ∈ served, FactValid f) : Facts.Valid ⟨now, served⟩ := by
  refine ⟨clock, fun f hf => ?_⟩
  have h := each f hf
  cases f with
  | candidate s => exact h
  | unavailable => trivial

/-! ### The allocator's accepted leaves -/

theorem hex_of_check {c : String} (ok : ¬ (c.utf8ByteSize ≠ 32 ∨ c.toList.all lowerHex ≠ true)) :
    Hex 32 c := by
  obtain ⟨size, chars⟩ := not_or.mp ok
  exact ⟨Classical.not_not.mp size, Classical.not_not.mp chars⟩

theorem allocateDemandWith_ok (used : String → Bool) : ∀ (n : Nat)
    {v : Except AllocationError String × List Entropy},
    Leaf (allocateDemandWith used n) v → v.1.isOk = true →
      ∃ served, ValidLeaf (allocateDemandWith used n) v served
  | 0, _, leaf, ok => by
    simp only [allocateDemandWith] at leaf
    rw [leaf_done leaf] at ok
    cases ok
  | budget + 1, v, leaf, ok => by
    simp only [allocateDemandWith] at leaf ⊢
    cases leaf with
    | next _ _ fact _ inner =>
      cases fact with
      | unavailable =>
        rw [leaf_done inner] at ok
        cases ok
      | candidate c =>
        by_cases bad : c.utf8ByteSize ≠ 32 ∨ c.toList.all lowerHex ≠ true
        · simp only [bad, ↓reduceIte] at inner
          rw [leaf_done inner] at ok
          cases ok
        · simp only [bad, ↓reduceIte] at inner ⊢
          have factOk : FactValid (.candidate c) := hex_of_check bad
          by_cases hused : used c = true
          · by_cases hzero : budget = 0
            · simp only [hused, hzero, ↓reduceIte] at inner
              rw [leaf_done inner] at ok
              cases ok
            · simp only [hused, hzero, ↓reduceIte] at inner ⊢
              obtain ⟨first, here, rest⟩ := leaf_bind _ inner
              obtain ⟨result, consumed⟩ := first
              have same := leaf_done rest
              subst same
              obtain ⟨served, reach⟩ := allocateDemandWith_ok used budget here ok
              refine ⟨.candidate c :: (served ++ []), .next none _ (.candidate c) _ _ factOk ?_⟩
              simp only [bad, hused, ↓reduceIte]
              exact validLeaf_bind (k := fun out => .done (out.1, .candidate c :: out.2)) reach
                (.done _)
          · simp only [hused, Bool.false_eq_true, ↓reduceIte] at inner ⊢
            have same := leaf_done inner
            subst same
            exact ⟨[.candidate c], .next none _ (.candidate c) _ [] factOk (by
              simp only [bad, hused, Bool.false_eq_true, ↓reduceIte]
              exact .done _)⟩

/-! ### Accepted leaves of composed programs -/

/-- Every leaf of `p` satisfying `OK` is reached by serving valid facts. -/
def OkReach {α : Type} (OK : α → Prop) (p : EntropyDemand α) : Prop :=
  ∀ v, Leaf p v → OK v → ∃ served, ValidLeaf p v served

theorem okReach_done {α : Type} {OK : α → Prop} (v : α) : OkReach OK (.done v) :=
  fun w leaf _ => ⟨[], by rw [leaf_done leaf]; exact .done _⟩

theorem okReach_bind {α β : Type} {OKa : α → Prop} {OK : β → Prop} {p : EntropyDemand α}
    {k : α → EntropyDemand β} (first : OkReach OKa p)
    (each : ∀ a, Leaf p a → ∀ v, Leaf (k a) v → OK v → OKa a)
    (second : ∀ a, OkReach OK (k a)) : OkReach OK (p.bind k) := by
  intro v leaf ok
  obtain ⟨a, here, rest⟩ := leaf_bind p leaf
  obtain ⟨s1, reach1⟩ := first a here (each a here v rest ok)
  obtain ⟨s2, reach2⟩ := second a v rest ok
  exact ⟨s1 ++ s2, validLeaf_bind reach1 reach2⟩

theorem allocateDemandWith_okReach (used : String → Bool) (n : Nat) :
    OkReach (fun v : Except AllocationError String × List Entropy => v.1.isOk = true)
      (allocateDemandWith used n) :=
  fun _ leaf ok => allocateDemandWith_ok used n leaf ok

theorem allocateCommandDemand_okReach (state : State) (command : Command) :
    OkReach (fun v : Except AllocationError Selection × List Entropy => v.1.isOk = true)
      (allocateCommandDemand state command) := by
  simp only [allocateCommandDemand, Pure.pure, Bind.bind]
  split
  · apply okReach_bind (allocateDemandWith_okReach _ 8)
    · intro a _ v rest ok
      obtain ⟨r, f⟩ := a
      cases r with
      | error e =>
        dsimp only at rest
        rw [leaf_done rest] at ok
        cases ok
      | ok _ => rfl
    · intro a
      obtain ⟨r, f⟩ := a
      dsimp only
      split
      · exact okReach_done _
      · split
        · apply okReach_bind (allocateDemandWith_okReach _ 8)
          · intro b _ v rest ok
            obtain ⟨r2, f2⟩ := b
            cases r2 with
            | error e =>
              dsimp only at rest
              rw [leaf_done rest] at ok
              cases ok
            | ok _ => rfl
          · intro b
            obtain ⟨r2, f2⟩ := b
            dsimp only
            split
            · exact okReach_done _
            · exact okReach_done _
        · exact okReach_done _
  · split
    · apply okReach_bind (allocateDemandWith_okReach _ 8)
      · intro a _ v rest ok
        obtain ⟨r, f⟩ := a
        cases r with
        | error e =>
          dsimp only at rest
          rw [leaf_done rest] at ok
          cases ok
        | ok _ => rfl
      · intro a
        obtain ⟨r, f⟩ := a
        dsimp only
        split
        · exact okReach_done _
        · exact okReach_done _
    · exact okReach_done _

/-- An accepted proposal leaf of `proposalDemand` is reached by serving valid facts. -/
theorem proposalDemand_okReach (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    OkReach (fun v : State × Except Error Result × List Entropy => v.2.1.isOk = true)
      (Fvapi.Store.proposalDemand policy state command facts) := by
  simp only [Fvapi.Store.proposalDemand, Pure.pure, Bind.bind]
  repeat' split
  all_goals first
    | exact okReach_done _
    | (apply okReach_bind (allocateCommandDemand_okReach state command)
       · intro a _ v rest ok
         obtain ⟨r, f⟩ := a
         cases r with
         | error e =>
           dsimp only at rest
           rw [leaf_done rest] at ok
           cases ok
         | ok _ => rfl
       · intro a
         obtain ⟨r, f⟩ := a
         dsimp only
         repeat' split
         all_goals exact okReach_done _)

#print axioms proposalDemand_okReach

/-! ### One demand decision -/

open FvapiSpec.StoreModel in
/-- An accepted proposal leaf of a valid state's `proposalDemand` over valid configured ids: the
proposal = the typed proposal over the served facts, in step shape and valid. -/
theorem okLeaf_facts (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {state : State} {command : Command} {now : Nat} {ids : List Entropy}
    (hids : Facts.Valid ⟨now, ids⟩) (valid : (toState state).Valid)
    {v : State × Except Error Result × List Entropy}
    (leaf : Leaf (Fvapi.Store.proposalDemand implementation state command ⟨now, ids⟩) v)
    (ok : v.2.1.isOk = true) :
    StepShape state command v.1 ∧ (toState v.1).Valid := by
  obtain ⟨served, reach⟩ :=
    proposalDemand_okReach implementation state command ⟨now, ids⟩ v leaf ok
  have htape := facts_valid hids.1 (validLeaf_facts reach)
  have run := validLeaf_run reach
  obtain ⟨h1, -, -⟩ := FvapiProof.Store.ModelDemand.proposalDemand_run implementation state
    command now ids served hids htape
  rw [run] at h1
  dsimp only at h1
  rw [h1]
  exact ⟨typedProposal_shape implementation state command _,
    typedProposal_valid implementation policy bridge valid
      ((FvapiProof.Store.Model.factsValidExact _).mp htape)⟩

open FvapiSpec.StoreModel in
/-- One demand decision: the shipped checker's program = the indexed one's. -/
theorem decidePreparedDemandWith_step {gens : GenIndex} {rows : RowIndex} {base : State}
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) {hash : Hash} {state : State}
    {command : Command} {now : Nat} {ids : List Entropy} {data : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData}
    (hids : Facts.Valid ⟨now, ids⟩)
    (keeps : ∀ p r d', Extends state p → build data p r = .ok d' → LogicalKeeps data d')
    (valid : (toState state).Valid) (bound : RootsBound state data)
    (inv : deliveryEventsExact state data.address = true) :
    decidePreparedDemandWith (constructionValidStep gens rows base) implementation hash state
        command ⟨now, ids⟩ data build =
      decidePreparedDemandWith (constructionValidIdx gens rows base) implementation hash state
        command ⟨now, ids⟩ data build := by
  simp only [decidePreparedDemandWith, Bind.bind]
  apply bind_congr_leaf
  intro first leaf
  have grown := proposalDemand_extends implementation state command ⟨now, ids⟩ first leaf
  obtain ⟨p, result, consumed⟩ := first
  cases result with
  | error e => rfl
  | ok r =>
    obtain ⟨shape, validNext⟩ := okLeaf_facts implementation policy bridge hids valid leaf rfl
    dsimp only at shape validNext grown ⊢
    cases hb : build data p r with
    | error e => rfl
    | ok d' =>
      dsimp only
      obtain ⟨agreeAudit, agreeAnswer⟩ := agree_of_keeps valid bound (keeps p r d' grown hb)
      have checker : ∀ cache, constructionValidStep gens rows base hash
          ⟨state, command, ⟨now, consumed⟩, d'.address, d'.observe⟩ p cache =
          constructionValidIdx gens rows base hash
            ⟨state, command, ⟨now, consumed⟩, d'.address, d'.observe⟩ p cache := by
        intro cache
        simp only [constructionValidStep, constructionValidIdx, constructionValidBy_eq_keyed]
        exact constructionValidStepK_eq shape inv valid validNext agreeAudit agreeAnswer
      simp only [checker]

#print axioms decidePreparedDemandWith_step

/-! ### The demand batch loop -/

/-- An accepted frozen demand decision leaf is reached by serving valid facts. -/
theorem decisionDemand_okReach (policy : OwnerPolicy) (hash : Hash) (state : State)
    (command : Command) (facts : Facts) (data : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    OkReach (fun v : DemandDecision × CandidateData => v.1.outcome.isOk = true)
      (decidePreparedDemand policy hash state command facts data build) := by
  simp only [decidePreparedDemand, Bind.bind]
  apply okReach_bind (proposalDemand_okReach policy state command facts)
  · intro a _ v rest ok
    obtain ⟨p, r, c⟩ := a
    cases r with
    | error e =>
      dsimp only at rest
      rw [leaf_done rest] at ok
      cases ok
    | ok _ => rfl
  · intro a
    obtain ⟨p, r, c⟩ := a
    dsimp only
    repeat' split
    all_goals exact okReach_done _

/-- A refused decision leaf (any checker) keeps the staged data. -/
theorem decisionDemand_refused (checker : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (state : State) (command : Command) (facts : Facts) (data : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    AllLeaves (fun v : DemandDecision × CandidateData => v.1.outcome.isOk = false → v.2 = data)
      (decidePreparedDemandWith checker policy hash state command facts data build) := by
  simp only [decidePreparedDemandWith, Bind.bind]
  apply allLeaves_bind
  intro a _
  obtain ⟨p, r, c⟩ := a
  dsimp only
  repeat' split
  all_goals first
    | (exact allLeaves_done fun _ => rfl)
    | (exact allLeaves_done fun refused => by cases refused)

open FvapiSpec.StoreModel in
/-- After an accepted indexed demand decision leaf on a serial state extending the base: the next
state extends the base, is valid, its roots are bound in the leaf's data, and the delivery
invariant holds over that data's bindings. -/
theorem demand_accepted {gens : GenIndex} {rows : RowIndex} {base : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) {hash : Hash} {state : State}
    {command : Command} {now : Nat} {ids : List Entropy} {data : CandidateData}
    {founder : String} (hids : Facts.Valid ⟨now, ids⟩) (grown : Extends base state)
    (valid : (toState state).Valid) (bound : RootsBound state data)
    {decision : DemandDecision} {nextData : CandidateData}
    (leaf : Leaf (decidePreparedDemandWith (constructionValidIdx gens rows base) implementation
      hash state command ⟨now, ids⟩ data (prepareRecordsIdx gens rows base founder hash state))
      (decision, nextData))
    {effect : Effect} (ok : decision.outcome = .ok effect) :
    Extends base effect.state ∧ (toState effect.state).Valid ∧
      RootsBound effect.state nextData ∧
      deliveryEventsExact effect.state nextData.address = true := by
  rw [FvapiProof.Store.N6Loop.decidePreparedDemandWith_eq genExact rowExact grown] at leaf
  obtain ⟨served, reach⟩ := decisionDemand_okReach implementation hash state command
    ⟨now, ids⟩ data (prepareRecords historyHead? founder hash state) _ leaf
    (by show decision.outcome.isOk = true; rw [ok]; rfl)
  have htape := facts_valid hids.1 (validLeaf_facts reach)
  have run := validLeaf_run reach
  obtain ⟨hout, -, hdata, -⟩ := FvapiProof.Store.ModelDemand.decidePreparedDemand_run
    implementation hash state command now ids served data
    (prepareRecords historyHead? founder hash state) hids htape
  rw [run] at hout hdata
  dsimp only at hout hdata
  rw [ok] at hout
  obtain ⟨dataIs, decided⟩ := decidePrepared_ok hout.symm
  have dataGrows : DataGrows data (decidePrepared implementation hash state command
      ⟨now, served⟩ data (prepareRecords historyHead? founder hash state)).2 := by
    rcases dataIs with same | ⟨p, r, built⟩
    · rw [same]
      exact dataGrows_refl data
    · exact prepareRecords_grows built
  have validNext := decide_valid' implementation policy bridge decided valid
  have rb := decide_rootsBound decided validNext (rootsBound_keeps bound dataGrows)
  have del := decide_delivery decided
  dsimp only at del
  rw [hdata]
  exact ⟨extends_trans grown (decide_extends decided), validNext, rb, del⟩

open FvapiSpec.StoreModel in
/-- The driver's demand batch loop with the shipped checker = with the indexed checker (equal
programs), from any serial state extending the base that is valid, has its roots bound in the
staged data and holds the delivery invariant over that data's bindings. -/
theorem preparedDemandLoopWith_step {ρ ε : Type} {gens : GenIndex} {rows : RowIndex}
    {base : State} (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (hash : Hash) (before : State) (now : Nat)
    (ids : List Entropy) (hids : Facts.Valid ⟨now, ids⟩) (start : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (founder : String) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (consumed : List Entropy),
      Extends base state → (toState state).Valid → RootsBound state data →
      deliveryEventsExact state data.address = true →
      Fvapi.Store.preparedDemandLoopWith (constructionValidStep gens rows base) implementation
          hash before ⟨now, ids⟩ start parse (prepareRecordsIdx gens rows base founder hash)
          inputs state data outcomes reads consumed =
        Fvapi.Store.preparedDemandLoopWith (constructionValidIdx gens rows base) implementation
          hash before ⟨now, ids⟩ start parse (prepareRecordsIdx gens rows base founder hash)
          inputs state data outcomes reads consumed
  | [], _, _, _, _, _, _, _, _, _ => by
    simp only [Fvapi.Store.preparedDemandLoopWith]
  | input :: rest, state, data, outcomes, reads, consumed, grown, valid, bound, inv => by
    simp only [Fvapi.Store.preparedDemandLoopWith]
    cases parse state data input with
    | error e => rfl
    | ok parsed =>
      cases parsed with
      | error e =>
        exact preparedDemandLoopWith_step genExact rowExact implementation policy bridge hash
          before now ids hids start parse founder rest state data _ _ consumed grown valid bound
          inv
      | ok command =>
        dsimp only
        have keeps : ∀ p r d', Extends state p →
            prepareRecordsIdx gens rows base founder hash state data p r = .ok d' →
              LogicalKeeps data d' := by
          intro p r d' grownP built
          rw [FvapiProof.Store.N6Chain.prepareRecordsIdx_eq genExact rowExact grown
            (extends_trans grown grownP)] at built
          exact (prepareRecords_grows built).2
        rw [decidePreparedDemandWith_step implementation policy bridge hids keeps valid bound inv]
        apply bind_congr_leaf
        intro first leaf
        have leaf' := leaf_serving _ _ leaf
        obtain ⟨decision, nextData⟩ := first
        cases hout : decision.outcome with
        | ok effect =>
          obtain ⟨g, v, b, i⟩ := demand_accepted genExact rowExact implementation policy bridge
            hids grown valid bound leaf' hout
          dsimp only
          exact preparedDemandLoopWith_step genExact rowExact implementation policy bridge hash
            before now ids hids start parse founder rest effect.state nextData _ _ _ g v b i
        | error e =>
          have same := decisionDemand_refused (constructionValidIdx gens rows base)
            implementation hash state command ⟨now, ids⟩ data
            (prepareRecordsIdx gens rows base founder hash state) _ leaf' (by rw [hout]; rfl)
          dsimp only at same
          dsimp only
          simp only [same]
          exact preparedDemandLoopWith_step genExact rowExact implementation policy bridge hash
            before now ids hids start parse founder rest state data _ _ _ grown valid bound inv

open FvapiSpec.StoreModel in
/-- The model batch (`batchEvaluation`'s demand) with the shipped checker = with the indexed
checker (equal programs), from a valid base whose roots are bound in the staged data and whose
delivery invariant holds over its bindings, over valid configured ids. -/
theorem decideBatchPreparedDemandWith_step {ρ ε : Type} {gens : GenIndex} {rows : RowIndex}
    {base : State} (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (hash : Hash) (now : Nat) (ids : List Entropy)
    (hids : Facts.Valid ⟨now, ids⟩) (start : CandidateData) (inputs : List ρ)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (founder : String) (valid : (toState base).Valid) (bound : RootsBound base start)
    (inv : deliveryEventsExact base start.address = true) :
    decideBatchPreparedDemandWith (constructionValidStep gens rows base) implementation hash base
        ⟨now, ids⟩ start inputs parse (prepareRecordsIdx gens rows base founder hash) =
      decideBatchPreparedDemandWith (constructionValidIdx gens rows base) implementation hash base
        ⟨now, ids⟩ start inputs parse (prepareRecordsIdx gens rows base founder hash) :=
  preparedDemandLoopWith_step genExact rowExact implementation policy bridge hash base now ids
    hids start parse founder inputs base start [] [] [] (extends_refl base) valid bound inv

#print axioms decideBatchPreparedDemandWith_step

open FvapiSpec.StoreModel in
/-- SW-K7 at an installed root: the model batch demand over the shipped checker = over the indexed
checker, for staged data growing from the root's and valid configured ids. -/
theorem demandStep_idx {ρ ε : Type} {root : SealedRoot} {staged : CandidateData}
    (inv : RootInv hash root) (grows : DataGrows root.data staged) {now : Nat} {ids : List Entropy}
    (hids : Facts.Valid ⟨now, ids⟩) (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {hash : Hash} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {founder : String} :
    decideBatchPreparedDemandWith (constructionValidStep root.gens root.rows root.state)
        implementation hash root.state ⟨now, ids⟩ staged inputs parse
        (prepareRecordsIdx root.gens root.rows root.state founder hash) =
      decideBatchPreparedDemandWith (constructionValidIdx root.gens root.rows root.state)
        implementation hash root.state ⟨now, ids⟩ staged inputs parse
        (prepareRecordsIdx root.gens root.rows root.state founder hash) :=
  decideBatchPreparedDemandWith_step inv.gens inv.rows implementation policy bridge hash now ids
    hids staged inputs parse founder inv.valid (rootsBound_keeps inv.roots grows)
    (by rw [delivery_keeps inv.valid inv.roots grows.2]; exact inv.delivery)

#print axioms demandStep_idx

end FvapiProof.Store.K7Demand
