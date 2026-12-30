import FvapiProof.Store.K7Step
import FvapiProof.Store.G4Step
import FvapiProof.Store.N6Loop

open private Fvapi.Store.typedProposal Fvapi.Store.preparedLoopWith Fvapi.Store.checkedWith
  from FvapiRef.Store.Apply

/-! Store walks SW-K7, the driver chain: on every serial state of a batch whose base root holds the
committed delivery invariant, the shipped checker `constructionValidStep` decides as
`constructionValidIdx`; the pure single decision + batch loop are equal (every outcome, read
list, tape, state, data). Invariant carried per serial step: extends the base, reviewed validity,
authority roots bound in the staged data, `deliveryEventsExact` over its bindings. -/
namespace FvapiProof.Store.K7Chain

open Fvapi.Store FvapiProof.Store.K7Step FvapiProof.Store.G4Step FvapiProof.Store.N6Index
  FvapiProof.Store.K2Clean

variable {hash : Fvapi.Store.Hash}

/-! ### Typed proposals are valid from a valid state -/

open FvapiSpec.StoreModel in
theorem facts_valid_of_ok {implementation : Fvapi.Store.OwnerPolicy} {before : State}
    {command : Command} {facts : Facts} {p : State} {r : Result} {rem : List Entropy}
    (ok : Fvapi.Store.typedProposal implementation before command facts = (p, .ok r, rem)) :
    (toFacts facts).Valid := by
  rw [← FvapiProof.Store.Model.factsValidExact]
  apply Classical.byContradiction
  intro invalid
  rw [FvapiProof.Store.Model.typedInvalid implementation before command facts (Or.inl invalid)]
    at ok
  simp at ok

open FvapiSpec.StoreModel in
theorem typedProposal_valid (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {before : State} {command : Command} {facts : Facts}
    (valid : (toState before).Valid) (factsValid : (toFacts facts).Valid) :
    (toState (Fvapi.Store.typedProposal implementation before command facts).1).Valid := by
  have proj : FvapiProof.Store.Model.privateApplyProjection implementation (toState before)
      (toCommand command) (toFacts facts) =
      (toState (Fvapi.Store.typedProposal implementation before command facts).1,
        (((Fvapi.Store.typedProposal implementation before command facts).2.1).map
          toResult).mapError toError) := by
    simp only [FvapiProof.Store.Model.privateApplyProjection, stateRoundTrip, commandRoundTrip,
      factsRoundTrip]
  have rel := (FvapiProof.Store.Model.privateApplyExact implementation policy bridge _ _ _ _ _
    valid factsValid).mp proj
  exact FvapiProof.Store.Model.applyPreservesWithoutLaws _ _ _ _ _ _ valid factsValid rel

/-! ### One serial decision -/

/-- Agreement of the post-build bindings with the pre-build ones on OLD audit/answer roots. -/
theorem agree_of_keeps {before : State} {data data' : CandidateData}
    (valid : (FvapiSpec.StoreModel.toState before).Valid) (bound : RootsBound before data)
    (keeps : LogicalKeeps data data') :
    (∀ x ∈ before.audits.toList, data'.address (.audit x.ordinal) = data.address (.audit x.ordinal))
      ∧ ∀ n ∈ before.answers.toList,
        data'.address (.answer n.caller n.id) = data.address (.answer n.caller n.id) := by
  constructor
  · intro x hx
    obtain ⟨e, he, hr⟩ := audit_rooted valid hx
    exact FvapiProof.Store.F2Authority.address_keeps keeps
      (bound _ (by
        simp only [FvapiProof.Store.Hist.flatMap_eq]
        exact List.mem_flatMap.mpr ⟨e, he, hr⟩))
  · intro n hn
    obtain ⟨e, he, hr⟩ := answer_rooted valid hn
    exact FvapiProof.Store.F2Authority.address_keeps keeps
      (bound _ (by
        simp only [FvapiProof.Store.Hist.flatMap_eq]
        exact List.mem_flatMap.mpr ⟨e, he, hr⟩))

open FvapiSpec.StoreModel in
/-- One serial decision: the shipped checker decides as the indexed one (equal decision + data). -/
theorem decidePreparedFastWith_step {gens : GenIndex} {rows : RowIndex} {base : State}
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) {hash : Hash} {state : State}
    {command : Command} {facts : Facts} {data : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData}
    (keeps : ∀ r d', build data (Fvapi.Store.typedProposal implementation state command facts).1 r =
      .ok d' → LogicalKeeps data d')
    (valid : (toState state).Valid) (bound : RootsBound state data)
    (inv : deliveryEventsExact state data.address = true) :
    decidePreparedFastWith (constructionValidStep gens rows base) implementation hash state
        command facts data build =
      decidePreparedFastWith (constructionValidIdx gens rows base) implementation hash state
        command facts data build := by
  have shape := typedProposal_shape implementation state command facts
  have validNextOf : ∀ r rem p, Fvapi.Store.typedProposal implementation state command facts =
      (p, .ok r, rem) → (toState p).Valid := by
    intro r rem p same
    have v := typedProposal_valid implementation policy bridge (command := command) valid
      (facts_valid_of_ok same)
    rw [same] at v
    exact v
  unfold decidePreparedFastWith
  generalize hprop : Fvapi.Store.typedProposal implementation state command facts = out
    at shape validNextOf keeps
  obtain ⟨p, result, remaining⟩ := out
  dsimp only at shape keeps
  cases result with
  | error e => rfl
  | ok r =>
    have validNext := validNextOf r remaining p rfl
    dsimp only
    cases hb : build data p r with
    | error e => rfl
    | ok d' =>
      dsimp only
      obtain ⟨agreeAudit, agreeAnswer⟩ := agree_of_keeps valid bound (keeps r d' hb)
      have checker : ∀ cache, constructionValidStep gens rows base hash
          ⟨state, command, facts, d'.address, d'.observe⟩ p cache =
          constructionValidIdx gens rows base hash ⟨state, command, facts, d'.address, d'.observe⟩
            p cache := by
        intro cache
        simp only [constructionValidStep, constructionValidIdx, constructionValidBy_eq_keyed]
        exact constructionValidStepK_eq shape inv valid validNext agreeAudit agreeAnswer
      simp only [checker]

#print axioms decidePreparedFastWith_step

/-! ### The pure batch loop -/

open FvapiSpec.StoreModel in
/-- After an accepted indexed decision on a serial state extending the base: the next state
extends the base, is valid, its roots are bound in the decision's data, and the delivery invariant
holds over that data's bindings (the frozen check's delivery conjunct passed). -/
theorem idx_accepted {gens : GenIndex} {rows : RowIndex} {base : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) {hash : Hash} {state : State}
    {command : Command} {facts : Facts} {data : CandidateData} {founder : String}
    {effect : Effect} (grown : Extends base state) (valid : (toState state).Valid)
    (bound : RootsBound state data)
    (ok : (decidePreparedFastWith (constructionValidIdx gens rows base) implementation hash state
      command facts data (prepareRecordsIdx gens rows base founder hash state)).1.outcome =
        .ok effect) :
    Extends base effect.state ∧ (toState effect.state).Valid ∧
      RootsBound effect.state (decidePreparedFastWith (constructionValidIdx gens rows base)
        implementation hash state command facts data
        (prepareRecordsIdx gens rows base founder hash state)).2 ∧
      deliveryEventsExact effect.state (decidePreparedFastWith (constructionValidIdx gens rows base)
        implementation hash state command facts data
        (prepareRecordsIdx gens rows base founder hash state)).2.address = true := by
  have heq := FvapiProof.Store.N6Loop.decidePreparedFastWith_eq genExact rowExact grown
    implementation hash command facts data founder
  rw [← decidePrepared_eq_fast] at heq
  rw [heq] at ok ⊢
  obtain ⟨dataIs, decided⟩ := decidePrepared_ok ok
  have validNext := decide_valid' implementation policy bridge decided valid
  have ext := extends_trans grown (decide_extends decided)
  have del := decide_delivery decided
  have dataGrows : DataGrows data (decidePrepared implementation hash state command facts data
      (prepareRecords historyHead? founder hash state)).2 := by
    rcases dataIs with same | ⟨p, r, built⟩
    · rw [same]
      exact dataGrows_refl data
    · exact prepareRecords_grows built
  have rb := decide_rootsBound decided validNext (rootsBound_keeps bound dataGrows)
  dsimp only at del
  exact ⟨ext, validNext, rb, del⟩

/-- A refused decision keeps the staged data. -/
theorem refused_keeps {checker : ConstructionChecker} {policy : OwnerPolicy} {hash : Hash}
    {state : State} {command : Command} {facts : Facts} {data : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData} {e : DecisionError}
    (refused : (decidePreparedFastWith checker policy hash state command facts data
      build).1.outcome = .error e) :
    (decidePreparedFastWith checker policy hash state command facts data build).2 = data := by
  unfold decidePreparedFastWith at refused ⊢
  generalize Fvapi.Store.typedProposal policy state command facts = out at refused ⊢
  obtain ⟨p, result, remaining⟩ := out
  cases result with
  | error _ => rfl
  | ok r =>
    dsimp only at refused ⊢
    generalize build data p r = built at refused ⊢
    cases built with
    | error _ => rfl
    | ok d' =>
      dsimp only at refused ⊢
      generalize (visitList hash d'.observe [] (candidateRoots
        ⟨state, command, facts, d'.address, d'.observe⟩ p)) = visited at refused ⊢
      obtain ⟨loaded, reads⟩ := visited
      cases loaded with
      | error _ => rfl
      | ok cache =>
        dsimp only at refused ⊢
        split at refused
        · cases refused
        · rename_i unchecked
          simp only [unchecked, Bool.false_eq_true, ↓reduceIte, Except.isOk, Except.toBool]

open FvapiSpec.StoreModel in
/-- The prepared indexed build keeps bindings for a typed proposal of a state extending the base. -/
theorem idx_keeps {gens : GenIndex} {rows : RowIndex} {base : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (implementation : Fvapi.Store.OwnerPolicy) {hash : Hash} {state : State}
    {command : Command} {facts : Facts} {data : CandidateData} {founder : String}
    (grown : Extends base state) :
    ∀ r d', prepareRecordsIdx gens rows base founder hash state data
      (Fvapi.Store.typedProposal implementation state command facts).1 r = .ok d' →
        LogicalKeeps data d' := by
  intro r d' built
  have proposalGrown := extends_trans grown
    (FvapiProof.Store.N6Chain.typedProposal_extends implementation state command facts)
  rw [FvapiProof.Store.N6Chain.prepareRecordsIdx_eq genExact rowExact grown proposalGrown]
    at built
  exact (prepareRecords_grows built).2

open FvapiSpec.StoreModel in
/-- The driver's pure batch loop with the shipped checker = with the indexed checker, from any
serial state extending the base that is valid, has its roots bound in the staged data and holds
the delivery invariant over that data's bindings. -/
theorem preparedLoopWith_step {ρ ε : Type} {gens : GenIndex} {rows : RowIndex} {base : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (hash : Hash) (before : State) (now : Nat)
    (start : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (founder : String) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey)),
      Extends base state → (toState state).Valid → RootsBound state data →
      deliveryEventsExact state data.address = true →
      Fvapi.Store.preparedLoopWith (constructionValidStep gens rows base) implementation hash
          before now start parse (prepareRecordsIdx gens rows base founder hash) inputs state data
          remaining outcomes reads =
        Fvapi.Store.preparedLoopWith (constructionValidIdx gens rows base) implementation hash
          before now start parse (prepareRecordsIdx gens rows base founder hash) inputs state data
          remaining outcomes reads
  | [], _, _, _, _, _, _, _, _, _ => by
    simp only [Fvapi.Store.preparedLoopWith]
  | input :: rest, state, data, remaining, outcomes, reads, grown, valid, bound, inv => by
    simp only [Fvapi.Store.preparedLoopWith]
    cases parse state data input with
    | error e => rfl
    | ok parsed =>
      cases parsed with
      | error e =>
        exact preparedLoopWith_step genExact rowExact implementation policy bridge hash before now
          start parse founder rest state data remaining _ _ grown valid bound inv
      | ok command =>
        dsimp only
        rw [decidePreparedFastWith_step implementation policy bridge
          (idx_keeps genExact rowExact implementation grown) valid bound inv]
        cases hout : (decidePreparedFastWith (constructionValidIdx gens rows base) implementation
            hash state command ⟨now, remaining⟩ data
            (prepareRecordsIdx gens rows base founder hash state)).1.outcome with
        | ok effect =>
          obtain ⟨g, v, b, i⟩ :=
            idx_accepted genExact rowExact implementation policy bridge grown valid bound hout
          dsimp only
          exact preparedLoopWith_step genExact rowExact implementation policy bridge hash before
            now start parse founder rest effect.state _ _ _ _ g v b i
        | error e =>
          simp only [refused_keeps hout]
          exact preparedLoopWith_step genExact rowExact implementation policy bridge hash before
            now start parse founder rest state data _ _ _ grown valid bound inv

open FvapiSpec.StoreModel in
/-- The driver's pure batch (`batch`) with the shipped checker = with the indexed checker, from a
valid base whose roots are bound in the staged data and whose delivery invariant holds over its
bindings. -/
theorem decideBatchPreparedWith_step {ρ ε : Type} {gens : GenIndex} {rows : RowIndex}
    {base : State} (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (hash : Hash) (now : Nat)
    (entropy : List Entropy) (start : CandidateData) (inputs : List ρ)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (founder : String) (valid : (toState base).Valid) (bound : RootsBound base start)
    (inv : deliveryEventsExact base start.address = true) :
    decideBatchPreparedWith (constructionValidStep gens rows base) implementation hash base now
        entropy start inputs parse (prepareRecordsIdx gens rows base founder hash) =
      decideBatchPreparedWith (constructionValidIdx gens rows base) implementation hash base now
        entropy start inputs parse (prepareRecordsIdx gens rows base founder hash) :=
  preparedLoopWith_step genExact rowExact implementation policy bridge hash base now start parse
    founder inputs base start entropy [] [] (extends_refl base) valid bound inv

#print axioms decideBatchPreparedWith_step

open FvapiSpec.StoreModel in
/-- SW-K7 at an installed root (reviewer-33 G9): the driver's single decision (pure `apply`) with
the shipped checker = with the indexed checker, for staged data growing from the root's. -/
theorem applyStep_idx {root : SealedRoot} {staged : CandidateData} (inv : RootInv hash root)
    (grows : DataGrows root.data staged) (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {hash : Hash} {command : Command} {facts : Facts} {founder : String} :
    decidePreparedFastWith (constructionValidStep root.gens root.rows root.state) implementation
        hash root.state command facts staged
        (prepareRecordsIdx root.gens root.rows root.state founder hash root.state) =
      decidePreparedFastWith (constructionValidIdx root.gens root.rows root.state) implementation
        hash root.state command facts staged
        (prepareRecordsIdx root.gens root.rows root.state founder hash root.state) :=
  decidePreparedFastWith_step implementation policy bridge
    (idx_keeps inv.gens inv.rows implementation (extends_refl _)) inv.valid
    (rootsBound_keeps inv.roots grows)
    (by rw [delivery_keeps inv.valid inv.roots grows.2]; exact inv.delivery)

#print axioms applyStep_idx

end FvapiProof.Store.K7Chain
