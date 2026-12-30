import FvapiProof.Store.A3Agrees
import FvapiProof.Store.A6Meaning
import FvapiProof.Store.A1Bind
import FvapiProof.Store.K7Demand
import Fvapi.Store.DevRuntime
import FvapiRef.Store.DevRuntime

open private Fvapi.Store.typedProposal Fvapi.Store.proposalDemand from FvapiRef.Store.Apply
open private Fvapi.Store.DevRuntime.commandParser from FvapiRef.Store.DevRuntime
open private Fvapi.Store.DevRuntime.commandParserBy from Fvapi.Store.DevRuntime

/-! Store walks section A at the driver: `DevRuntime`'s switched sites (`apply`, `batch`,
`batchEvaluation`, `enqueue`; SW-A3's overlay-read checker + build; SW-A2's replay + allocation
fields; SW-A6's delta meaning checker; SW-A1's P17 by key) = their `…With` forms over an exact root
(`RootInv`: rows, chunks, positions, points, facts, basis (SW-A5), gens (SW-A8: the N6a index),
valid; each accepted step's
StepShape stamps it); each G4 consumer rewrites with these before its existing N6a/K7 steps. -/
namespace FvapiProof.Store.A3Driver

open Fvapi.Store FvapiProof.Store.A0Seam FvapiProof.Store.A3Agrees FvapiProof.Store.N6Loop
  FvapiProof.Store.G4Step FvapiProof.Store.K7Step FvapiProof.Store.K2Index
  FvapiProof.Store.SectionDelta FvapiProof.Store.A7Build

variable {hash : Fvapi.Store.Hash}

/-- An accepted pure prepared decision (any checker) = its typed proposal's state. -/
theorem fastWith_accepted {checker : ConstructionChecker} {policy : OwnerPolicy} {hash : Hash}
    {state : State} {command : Command} {facts : Facts} {data : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData} {effect : Effect}
    (accepted : (decidePreparedFastWith checker policy hash state command facts data
      build).1.outcome = .ok effect) :
    ∃ r rem, Fvapi.Store.typedProposal policy state command facts = (effect.state, .ok r, rem) := by
  unfold decidePreparedFastWith at accepted
  generalize hp : Fvapi.Store.typedProposal policy state command facts = proposal at accepted
  obtain ⟨p, result, rem⟩ := proposal
  cases result with
  | error e => simp at accepted
  | ok r =>
    simp only at accepted
    repeat' split at accepted
    all_goals first
      | (simp only [Except.ok.injEq] at accepted; subst accepted
         first | exact ⟨r, rem, hp⟩ | exact ⟨r, rem, rfl⟩)
      | cases accepted

open FvapiSpec.StoreModel in
/-- An accepted pure step from a valid state appends to it and stays valid. -/
theorem fastWith_step (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {checker : ConstructionChecker} {hash : Hash} {state : State} {command : Command}
    {facts : Facts} {data : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData} {effect : Effect}
    (valid : (toState state).Valid)
    (accepted : (decidePreparedFastWith checker implementation hash state command facts data
      build).1.outcome = .ok effect) :
    Appends state effect.state ∧ (toState effect.state).Valid ∧
      FvapiProof.Store.A5Basis.Stamped state effect.state := by
  obtain ⟨r, rem, hp⟩ := fastWith_accepted accepted
  have grows := typedProposal_appends implementation state command facts
  have stays := FvapiProof.Store.K7Chain.typedProposal_valid implementation policy bridge
    (command := command) valid (FvapiProof.Store.K7Chain.facts_valid_of_ok hp)
  have shape := typedProposal_shape implementation state command facts
  rw [hp] at grows stays shape
  exact ⟨grows, stays, FvapiProof.Store.A5Basis.stamped_of_shape shape⟩

/-- An accepted demand decision leaf (any checker) = an accepted proposal leaf's state. -/
theorem demandWith_accepted {checker : ConstructionChecker} {policy : OwnerPolicy}
    {hash : Hash} {state : State} {command : Command} {facts : Facts} {data : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData}
    {decision : DemandDecision} {nextData : CandidateData} {effect : Effect}
    (leaf : Leaf (decidePreparedDemandWith checker policy hash state command facts data build)
      (decision, nextData))
    (accepted : decision.outcome = .ok effect) :
    ∃ r consumed, Leaf (Fvapi.Store.proposalDemand policy state command facts)
      (effect.state, .ok r, consumed) := by
  simp only [decidePreparedDemandWith, Bind.bind] at leaf
  obtain ⟨first, here, rest⟩ := leaf_bind _ leaf
  obtain ⟨p, result, consumed⟩ := first
  cases result with
  | error e =>
    have same := leaf_done rest
    simp only [Prod.mk.injEq] at same
    rw [same.1] at accepted
    cases accepted
  | ok r =>
    dsimp only at rest
    repeat' split at rest
    all_goals
      have same := leaf_done rest
      simp only [Prod.mk.injEq] at same
      rw [same.1] at accepted
    all_goals first
      | cases accepted; done
      | (simp only [Except.ok.injEq] at accepted; subst accepted; exact ⟨r, consumed, here⟩)

open FvapiSpec.StoreModel in
/-- An accepted demand step from a valid state over valid configured ids appends to it and stays
valid. -/
theorem demandWith_step (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {checker : ConstructionChecker} {hash : Hash} {state : State} {command : Command}
    {now : Nat} {ids : List Entropy} (hids : Facts.Valid ⟨now, ids⟩) {data : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData}
    {decision : DemandDecision} {nextData : CandidateData} {effect : Effect}
    (valid : (toState state).Valid)
    (leaf : Leaf (decidePreparedDemandWith checker implementation hash state command ⟨now, ids⟩
      data build) (decision, nextData))
    (accepted : decision.outcome = .ok effect) :
    Appends state effect.state ∧ (toState effect.state).Valid ∧
      FvapiProof.Store.A5Basis.Stamped state effect.state := by
  obtain ⟨r, consumed, proposalLeaf⟩ := demandWith_accepted leaf accepted
  obtain ⟨shape, stays⟩ := FvapiProof.Store.K7Demand.okLeaf_facts implementation policy bridge
    hids valid proposalLeaf rfl
  exact ⟨appends_of_shape shape, stays, FvapiProof.Store.A5Basis.stamped_of_shape shape⟩

/-! ### The switched driver sites -/

open FvapiSpec.StoreModel in
/-- `DevRuntime.batch`'s decision over an exact root = the `…With` batch it replaced. -/
theorem batch_eq {root : SealedRoot} (inv : RootInv hash root)
    (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (now : Nat) (ids : List Entropy) (staged : CandidateData) (commands : List Fvapi.Json.Value)
    (founder : String) :
    decideBatchPreparedBy a3Source (constructionValidA1 root.gens root.state) implementation
        hash root.state (A3Overlay.ofRoot root) now ids staged commands
        (fun pre overlay => Fvapi.Store.DevRuntime.commandParserBy hash (latestRowA3 overlay) pre)
        (fun pre overlay => prepareRecordsA7 root.gens root.state founder hash overlay pre) =
      decideBatchPreparedWith (constructionValidStep root.gens root.rows root.state)
        implementation hash root.state now ids staged commands
        (Fvapi.Store.DevRuntime.commandParser hash)
        (prepareRecordsIdx root.gens root.rows root.state founder hash) :=
  a3_batch root _ _ implementation hash root.state now ids staged commands
    (fun latest => Fvapi.Store.DevRuntime.commandParserBy hash latest)
    (Fvapi.Store.DevRuntime.commandParser hash) (fun _ => rfl) _
    (prepareRecordsIdx root.gens root.rows root.state founder hash) inv.rows inv.chunks inv.points
    inv.facts inv.basis inv.gens inv.valid
    (fun state grown valid command facts _ _ _ proposed _ => by
      have ext := typedProposal_extends implementation state command facts valid
      rw [proposed] at ext
      exact prepareRecordsA7_eq root.gens founder hash inv.rows inv.positions
        inv.facts grown valid ext)
    (fun state grown valid command facts _ _ _ proposed data cache => by
      have shape := typedProposal_shape implementation state command facts
      have one := FvapiProof.Store.A6Meaning.typedProposal_rows implementation state command facts
      have next := FvapiProof.Store.K7Chain.typedProposal_valid implementation policy bridge
        (command := command) valid
        (FvapiProof.Store.K7Chain.facts_valid_of_ok proposed)
      have ext := typedProposal_appends implementation state command facts
      rw [proposed] at shape one next ext
      exact FvapiProof.Store.A1Bind.constructionValidA1_eq root.gens inv.rows inv.positions
        inv.facts inv.points (appends_trans grown ext) valid next shape one hash facts data cache)
    (fun _ _ _ _ _ _ valid accepted => fastWith_step implementation policy bridge valid accepted)

open FvapiSpec.StoreModel in
/-- `DevRuntime.batchEvaluation`'s demand program over an exact root = the `…With` program. -/
theorem batchDemand_eq {root : SealedRoot} (inv : RootInv hash root)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) {now : Nat} {ids : List Entropy}
    (hids : Facts.Valid ⟨now, ids⟩) (staged : CandidateData) (commands : List Fvapi.Json.Value)
    (founder : String) :
    decideBatchPreparedDemandBy a3Source (constructionValidA1 root.gens root.state)
        implementation hash root.state (A3Overlay.ofRoot root) ⟨now, ids⟩ staged commands
        (fun pre overlay => Fvapi.Store.DevRuntime.commandParserBy hash (latestRowA3 overlay) pre)
        (fun pre overlay => prepareRecordsA7 root.gens root.state founder hash overlay pre) =
      decideBatchPreparedDemandWith (constructionValidStep root.gens root.rows root.state)
        implementation hash root.state ⟨now, ids⟩ staged commands
        (Fvapi.Store.DevRuntime.commandParser hash)
        (prepareRecordsIdx root.gens root.rows root.state founder hash) :=
  a3_batchDemand root _ _ implementation hash root.state ⟨now, ids⟩ staged commands
    (fun latest => Fvapi.Store.DevRuntime.commandParserBy hash latest)
    (Fvapi.Store.DevRuntime.commandParser hash) (fun _ => rfl) _
    (prepareRecordsIdx root.gens root.rows root.state founder hash) inv.rows inv.chunks inv.points
    inv.facts inv.basis inv.gens inv.valid
    (fun _ grown valid _ _ _ _ leaf _ =>
      prepareRecordsA7_eq root.gens founder hash inv.rows inv.positions inv.facts
        grown valid (demandLeaf_extends implementation hids valid leaf rfl))
    (fun state grown valid command _ _ _ leaf data cache => by
      obtain ⟨shape, next⟩ := FvapiProof.Store.K7Demand.okLeaf_facts implementation policy bridge
        hids valid leaf rfl
      have one := FvapiProof.Store.A6Meaning.demandLeaf_rows implementation hids leaf rfl
      have ext := proposalDemand_appends implementation state command ⟨now, ids⟩ _ leaf
      exact FvapiProof.Store.A1Bind.constructionValidA1_eq root.gens inv.rows inv.positions
        inv.facts inv.points (appends_trans grown ext) valid next shape one hash _ data cache)
    (fun _ _ _ _ _ _ _ valid leaf accepted =>
      demandWith_step implementation policy bridge hids valid leaf accepted)

/-- `DevRuntime.applyWith`'s decision over an exact root, for an overlay-read checker equal to
`checker` at the exact overlay of every proposal = the `…With` decision. -/
theorem apply_eq {root : SealedRoot} (inv : RootInv hash root)
    (checker' : A3Overlay → ConstructionChecker) (checker : ConstructionChecker)
    (implementation : Fvapi.Store.OwnerPolicy) (command : Command) (facts : Facts)
    (checked : ∀ proposal result remaining,
      Fvapi.Store.typedProposal implementation root.state command facts =
          (proposal, .ok result, remaining) →
        ∀ (data : CandidateData) cache, checker' (overlayOf root root.state proposal) hash
            ⟨root.state, command, facts, data.address, data.observe⟩ proposal cache =
          checker hash ⟨root.state, command, facts, data.address, data.observe⟩ proposal cache)
    (data : CandidateData) (founder : String) :
    decidePreparedFastBy a3Source checker' implementation hash root.state
        (A3Overlay.ofRoot root) command facts data
        (prepareRecordsA7 root.gens root.state founder hash (A3Overlay.ofRoot root)
          root.state) =
      decidePreparedFastWith checker implementation hash root.state command facts data
        (prepareRecordsIdx root.gens root.rows root.state founder hash root.state) := by
  refine a3_apply root checker' checker implementation hash root.state command facts data _ _
    inv.rows inv.chunks inv.points inv.facts inv.basis inv.gens inv.valid ?_ checked
  intro proposal result remaining proposed data
  have ext := typedProposal_extends implementation root.state command facts inv.valid
  rw [proposed] at ext
  have built := prepareRecordsA7_eq root.gens founder hash inv.rows inv.positions
    inv.facts (FvapiProof.Store.SectionDelta.appends_refl root.state) inv.valid (data := data)
    (result := result) ext
  rw [overlayOf_self] at built
  exact built

/-- `apply`: the shipped checker (SW-A1, over SW-A6's NEW meaning) at the root = the K7 step
checker. -/
theorem apply_eq_a3 {root : SealedRoot} (inv : RootInv hash root)
    (implementation : Fvapi.Store.OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : FvapiSpec.StoreModel.OwnerBridge implementation policy) (command : Command)
    (facts : Facts)
    (data : CandidateData) (founder : String) :
    decidePreparedFastBy a3Source (constructionValidA1 root.gens root.state) implementation hash
        root.state (A3Overlay.ofRoot root) command facts data
        (prepareRecordsA7 root.gens root.state founder hash (A3Overlay.ofRoot root)
          root.state) =
      decidePreparedFastWith (constructionValidStep root.gens root.rows root.state)
        implementation hash root.state command facts data
        (prepareRecordsIdx root.gens root.rows root.state founder hash root.state) :=
  apply_eq inv _ _ implementation command facts (fun _ _ _ proposed data cache => by
    have shape := typedProposal_shape implementation root.state command facts
    have one :=
      FvapiProof.Store.A6Meaning.typedProposal_rows implementation root.state command facts
    have next := FvapiProof.Store.K7Chain.typedProposal_valid implementation policy bridge
      (command := command) inv.valid
      (FvapiProof.Store.K7Chain.facts_valid_of_ok proposed)
    have ext := typedProposal_appends implementation root.state command facts
    rw [proposed] at shape one next ext
    exact FvapiProof.Store.A1Bind.constructionValidA1_eq root.gens inv.rows inv.positions
      inv.facts inv.points ext inv.valid next shape one hash facts data cache) data founder

/-- An overlay-independent checker (`G4Driver.apply_idx`'s indexed wrapper). -/
theorem apply_eq_const {root : SealedRoot} (inv : RootInv hash root) (checker : ConstructionChecker)
    (implementation : Fvapi.Store.OwnerPolicy) (command : Command) (facts : Facts)
    (data : CandidateData) (founder : String) :
    decidePreparedFastBy a3Source (fun _ => checker) implementation hash root.state
        (A3Overlay.ofRoot root) command facts data
        (prepareRecordsA7 root.gens root.state founder hash (A3Overlay.ofRoot root)
          root.state) =
      decidePreparedFastWith checker implementation hash root.state command facts data
        (prepareRecordsIdx root.gens root.rows root.state founder hash root.state) :=
  apply_eq inv _ _ implementation command facts (fun _ _ _ _ _ _ => rfl) data founder

/-- The `apply` + `enqueue` parse at the root = the frozen parse of the root's state. -/
theorem root_parser {root : SealedRoot} (inv : RootInv hash root) :
    Fvapi.Store.DevRuntime.commandParserBy hash (latestRowA3 (A3Overlay.ofRoot root)) root.state =
      Fvapi.Store.DevRuntime.commandParser hash root.state := by
  rw [a3_root_latest inv.rows]
  rfl

end FvapiProof.Store.A3Driver
