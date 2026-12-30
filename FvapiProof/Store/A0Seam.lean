import FvapiProof.Store.N6Loop
import Fvapi.Store.ProposalBy
import FvapiRef.Store.ProposalBy

open private Fvapi.Store.typedProposal Fvapi.Store.proposalDemand Fvapi.Store.propose
  Fvapi.Store.missing Fvapi.Store.conflicts Fvapi.Store.mismatchedIntent Fvapi.Store.overflowing
  Fvapi.Store.preparedLoopWith Fvapi.Store.preparedDemandLoopWith from FvapiRef.Store.Apply

/-! Store walks section A seam (`Fvapi/Store/ProposalBy.lean`): the twins over a `StateOracle`
= the frozen chain. (1) The frozen instance gives each frozen stage. (2) `OracleAgrees o s`: every
field of `o` = the frozen oracle's on the query domain of its call sites (path conditions from the
chain) ⇒ the twin typed proposal + demand program = the frozen ones. (3) The prepared decisions
+ serial loops over an `OracleSource` = the checker-parameterized frozen ones (`…With`) under an
invariant `I` on (serial state, overlay) that gives `OracleAgrees`, the parse/build/checker
agreements and its own preservation by accepted frozen steps. (4) Witnesses: the frozen oracle
agrees; the frozen oracle over a `Unit` overlay meets (3) with `I = True`. -/
namespace FvapiProof.Store.A0Seam

open Fvapi.Store FvapiProof.Store.N6Loop

/-! ### (1) The frozen instance -/

section Fields

variable (s : State)

theorem frozen_latestRow : (StateOracle.frozen s).latestRow = Fvapi.Store.latestRow s := rfl
theorem frozen_coalescingRow :
    (StateOracle.frozen s).coalescingRow = Fvapi.Store.coalescingRow s := rfl
theorem frozen_openBinding : (StateOracle.frozen s).openBinding =
    fun old u => Decidable.decide (OpenBindingPreserved s old u) := rfl
theorem frozen_entryAt : (StateOracle.frozen s).entryAt = Fvapi.Store.entryAt s := rfl
theorem frozen_committedChallenge : (StateOracle.frozen s).committedChallenge =
    fun receipt => Decidable.decide (CommittedChallenge s receipt) := rfl
theorem frozen_issueEntryRetained : (StateOracle.frozen s).issueEntryRetained =
    fun receipt => Decidable.decide (IssueEntryRetained s receipt) := rfl
theorem frozen_basisInvalid : (StateOracle.frozen s).basisInvalid =
    fun c => Decidable.decide (Fvapi.Store.basisInvalid s c) := rfl
theorem frozen_descriptorHas : (StateOracle.frozen s).descriptorHas =
    fun ref => Decidable.decide (ref ∈ s.descriptors) := rfl
theorem frozen_attemptAppend : (StateOracle.frozen s).attemptAppend =
    fun old a => Decidable.decide (AttemptAppend old a) := rfl
theorem frozen_updateShape : (StateOracle.frozen s).updateShape =
    fun old u now => Decidable.decide (updateRow s old u now).Shape := rfl
theorem frozen_admitShape : (StateOracle.frozen s).admitShape =
    fun old a now => Decidable.decide (admitRow s old a now).Shape := rfl
theorem overflowing_frozen : (StateOracle.frozen s).overflowing = Fvapi.Store.overflowing := rfl

end Fields

theorem requestReplayBy_frozen (s : State) (ctx : Context) (key : Option String) :
    requestReplayBy (StateOracle.frozen s) ctx key = requestReplay s ctx key := rfl

theorem needsRowBy_frozen (s : State) (c : Command) :
    needsRowBy (StateOracle.frozen s) c = needsRow s c := by
  cases c <;> rfl

theorem updateStructureBy_frozen (s : State) (facts : Facts) (old : Row) (u : Update) :
    UpdateStructureBy (StateOracle.frozen s) s facts old u ↔ UpdateStructure s facts old u := by
  simp only [UpdateStructureBy, UpdateStructure, frozen_openBinding, frozen_attemptAppend,
    frozen_updateShape, decide_eq_true_eq, iff_self]

theorem commandStructureBy_frozen (s : State) (facts : Facts) (c : Command) :
    commandStructureBy (StateOracle.frozen s) s facts c ↔ commandStructure s facts c := by
  cases c
  case update u =>
    simp only [commandStructureBy, updateStructureBy_frozen]
    exact Iff.rfl
  case admit a =>
    simp only [commandStructureBy, frozen_attemptAppend, frozen_admitShape, decide_eq_true_eq]
    exact Iff.rfl
  all_goals exact Iff.rfl

theorem callerBindingsBy_frozen (s : State) (c : Command) :
    callerBindingsBy (StateOracle.frozen s) s c ↔ callerBindings s c := by
  cases c
  case admit a =>
    simp only [callerBindingsBy, frozen_committedChallenge, decide_eq_true_eq]
    exact Iff.rfl
  case issue caller receipt =>
    simp only [callerBindingsBy, frozen_issueEntryRetained, decide_eq_true_eq]
    exact Iff.rfl
  all_goals exact Iff.rfl

theorem ownerAllowedBy_frozen (policy : OwnerPolicy) (s : State) (c : Command) :
    ownerAllowedBy (StateOracle.frozen s) policy s c ↔ ownerAllowed policy s c := by
  cases c <;> exact Iff.rfl

theorem missingBy_frozen (s : State) (c : Command) :
    missingBy (StateOracle.frozen s) c = Fvapi.Store.missing s c := by
  cases c <;> rfl

theorem conflictsBy_frozen (s : State) (c : Command) :
    conflictsBy (StateOracle.frozen s) c = Fvapi.Store.conflicts s c := by
  cases c <;> rfl

theorem mismatchedIntentBy_frozen (s : State) (c : Command) :
    mismatchedIntentBy (StateOracle.frozen s) c = Fvapi.Store.mismatchedIntent s c := by
  cases c <;> rfl

theorem allocateCommandBy_frozen (s : State) (c : Command) (facts : Facts) :
    allocateCommandBy (StateOracle.frozen s) c facts = allocateCommand s c facts := by
  unfold allocateCommandBy allocateCommand
  rw [needsRowBy_frozen]
  rfl

theorem allocateCommandDemandBy_frozen (s : State) (c : Command) :
    allocateCommandDemandBy (StateOracle.frozen s) c = allocateCommandDemand s c := by
  unfold allocateCommandDemandBy allocateCommandDemand
  rw [needsRowBy_frozen]
  rfl

theorem proposeBy_frozen (s : State) (c : Command) (facts : Facts) (ids : Selection) :
    proposeBy (StateOracle.frozen s) s c facts ids = Fvapi.Store.propose s c facts ids := by
  cases c <;> first
    | rfl
    | simp only [proposeBy, Fvapi.Store.propose, frozen_descriptorHas, decide_eq_true_eq]

/-- typedProposal's do-block = its guard stage, then its proposal stage. -/
theorem typedProposal_eq_frozen (policy : OwnerPolicy) (s : State) (c : Command)
    (facts : Facts) :
    Fvapi.Store.typedProposal policy s c facts =
      typedProposalBy (StateOracle.frozen s) policy s c facts := by
  simp only [typedProposalBy, guardBy, proposalStageBy, commandStructureBy_frozen,
    callerBindingsBy_frozen, missingBy_frozen, conflictsBy_frozen, mismatchedIntentBy_frozen,
    ownerAllowedBy_frozen, allocateCommandBy_frozen, proposeBy_frozen, overflowing_frozen,
    frozen_basisInvalid, decide_eq_true_eq, Fvapi.Store.typedProposal, Id.run]
  by_cases invalid : ¬ facts.Valid ∨ ¬ commandWellFormed facts c ∨ ¬ commandStructure s facts c
  · simp only [invalid, ↓reduceIte]
    rfl
  simp only [invalid, ↓reduceIte]
  by_cases unbound : ¬ callerBindings s c
  · simp only [unbound]
    rfl
  simp only [unbound, ↓reduceIte]
  by_cases stale : basisInvalid s c
  · simp only [stale, ↓reduceIte]
    rfl
  simp only [stale, ↓reduceIte]
  cases Fvapi.Store.missing s c with
  | some e => rfl
  | none =>
    cases Fvapi.Store.conflicts s c with
    | some e => rfl
    | none =>
      by_cases mismatch : Fvapi.Store.mismatchedIntent s c = true
      · simp only [mismatch, ↓reduceIte]
        rfl
      simp only [mismatch, Bool.false_eq_true, ↓reduceIte]
      by_cases rejected : ¬ ownerAllowed policy s c
      · simp only [rejected]
        rfl
      simp only [rejected, ↓reduceIte]
      cases allocateCommand s c facts with
      | mk allocation remaining =>
        cases allocation with
        | error e => rfl
        | ok ids =>
          dsimp only
          cases Fvapi.Store.propose s c facts ids with
          | error e => rfl
          | ok pair =>
            obtain ⟨next, result⟩ := pair
            dsimp only
            cases Fvapi.Store.overflowing next c with
            | some field => rfl
            | none => rfl

/-- proposalDemand's do-block = its guard stage, then its demand stage (equal programs). -/
theorem proposalDemand_eq_frozen (policy : OwnerPolicy) (s : State) (c : Command)
    (facts : Facts) :
    Fvapi.Store.proposalDemand policy s c facts =
      proposalDemandBy (StateOracle.frozen s) policy s c facts := by
  simp only [proposalDemandBy, guardBy, proposalDemandStageBy, commandStructureBy_frozen,
    callerBindingsBy_frozen, missingBy_frozen, conflictsBy_frozen, mismatchedIntentBy_frozen,
    ownerAllowedBy_frozen, allocateCommandDemandBy_frozen, proposeBy_frozen, overflowing_frozen,
    frozen_basisInvalid, decide_eq_true_eq, Fvapi.Store.proposalDemand, Bind.bind]
  by_cases invalid : ¬ facts.Valid ∨ ¬ commandWellFormed facts c ∨ ¬ commandStructure s facts c
  · simp only [invalid, ↓reduceIte]
    rfl
  simp only [invalid, ↓reduceIte]
  by_cases unbound : ¬ callerBindings s c
  · simp only [unbound]
    rfl
  simp only [unbound, ↓reduceIte]
  by_cases stale : basisInvalid s c
  · simp only [stale, ↓reduceIte]
    rfl
  simp only [stale, ↓reduceIte]
  cases Fvapi.Store.missing s c with
  | some e => rfl
  | none =>
    cases Fvapi.Store.conflicts s c with
    | some e => rfl
    | none =>
      by_cases mismatch : Fvapi.Store.mismatchedIntent s c = true
      · simp only [mismatch, ↓reduceIte]
        rfl
      simp only [mismatch, Bool.false_eq_true, ↓reduceIte]
      by_cases rejected : ¬ ownerAllowed policy s c
      · simp only [rejected]
        rfl
      simp only [rejected, ↓reduceIte]
      apply bind_congr_leaf
      intro first _
      obtain ⟨allocation, consumed⟩ := first
      cases allocation with
      | error e => rfl
      | ok ids =>
        dsimp only
        cases Fvapi.Store.propose s c facts ids with
        | error e => rfl
        | ok pair =>
          obtain ⟨next, result⟩ := pair
          dsimp only
          cases Fvapi.Store.overflowing next c with
          | some field => rfl
          | none => rfl

/-! ### (2) Agreement on the call-site domains -/

/-- `o` answers every call site of the typed chain as `StateOracle.frozen s` does, on a domain that
contains that site's queries: total sites everywhere; `openBinding`, `attemptAppend`, `updateShape`
+ `admitShape` for the rows the chain reads through `latestRow s` (any `now`); `overflowing` on
every successful raw `propose`, guards passed or not (sufficient, wider than the reached calls). -/
structure OracleAgrees (o : StateOracle) (s : State) : Prop where
  latestRow : ∀ caller id, o.latestRow caller id = (StateOracle.frozen s).latestRow caller id
  coalescingRow : ∀ caller keys,
    o.coalescingRow caller keys = (StateOracle.frozen s).coalescingRow caller keys
  idempotentOrigin : ∀ caller key,
    o.idempotentOrigin caller key = (StateOracle.frozen s).idempotentOrigin caller key
  allocatedHas : ∀ id, o.allocatedHas id = (StateOracle.frozen s).allocatedHas id
  entryAt : ∀ identity, o.entryAt identity = (StateOracle.frozen s).entryAt identity
  latestEntryRevision : ∀ id,
    o.latestEntryRevision id = (StateOracle.frozen s).latestEntryRevision id
  deliveryDuplicate : ∀ receipt,
    o.deliveryDuplicate receipt = (StateOracle.frozen s).deliveryDuplicate receipt
  committedChallenge : ∀ receipt,
    o.committedChallenge receipt = (StateOracle.frozen s).committedChallenge receipt
  issueEntryRetained : ∀ receipt,
    o.issueEntryRetained receipt = (StateOracle.frozen s).issueEntryRetained receipt
  basisInvalid : ∀ command, o.basisInvalid command = (StateOracle.frozen s).basisInvalid command
  descriptorHas : ∀ ref, o.descriptorHas ref = (StateOracle.frozen s).descriptorHas ref
  openBinding : ∀ (u : Update) old,
    Fvapi.Store.latestRow s u.context.actor.caller u.id = some old →
      o.openBinding old u = (StateOracle.frozen s).openBinding old u
  attemptAppend : ∀ caller id old, Fvapi.Store.latestRow s caller id = some old →
    ∀ attempt, o.attemptAppend old attempt = (StateOracle.frozen s).attemptAppend old attempt
  updateShape : ∀ (u : Update) old,
    Fvapi.Store.latestRow s u.context.actor.caller u.id = some old →
      ∀ now, o.updateShape old u now = (StateOracle.frozen s).updateShape old u now
  admitShape : ∀ (a : Admission) row old, a.row = some row →
    Fvapi.Store.latestRow s a.context.actor.caller row.1 = some old →
      ∀ now, o.admitShape old a now = (StateOracle.frozen s).admitShape old a now
  overflowing : ∀ command facts ids next result,
    Fvapi.Store.propose s command facts ids = .ok (next, result) →
      o.overflowing next command = (StateOracle.frozen s).overflowing next command

theorem agrees_frozen (s : State) : OracleAgrees (StateOracle.frozen s) s where
  latestRow _ _ := rfl
  coalescingRow _ _ := rfl
  idempotentOrigin _ _ := rfl
  allocatedHas _ := rfl
  entryAt _ := rfl
  latestEntryRevision _ := rfl
  deliveryDuplicate _ := rfl
  committedChallenge _ := rfl
  issueEntryRetained _ := rfl
  basisInvalid _ := rfl
  descriptorHas _ := rfl
  openBinding _ _ _ := rfl
  attemptAppend _ _ _ _ _ := rfl
  updateShape _ _ _ _ := rfl
  admitShape _ _ _ _ _ _ := rfl
  overflowing _ _ _ _ _ _ := rfl

section Agreement

variable {o : StateOracle} {s : State}

theorem requestReplayBy_agrees (h : OracleAgrees o s) (ctx : Context) (key : Option String) :
    requestReplayBy o ctx key = requestReplayBy (StateOracle.frozen s) ctx key := by
  simp only [requestReplayBy, h.idempotentOrigin]

theorem needsRowBy_agrees (h : OracleAgrees o s) (c : Command) :
    needsRowBy o c = needsRowBy (StateOracle.frozen s) c := by
  cases c <;> simp only [needsRowBy, requestReplayBy, h.idempotentOrigin, h.coalescingRow,
    eq_self]

theorem updateStructureBy_agrees (h : OracleAgrees o s) (facts : Facts) {old : Row}
    {u : Update} (hold : Fvapi.Store.latestRow s u.context.actor.caller u.id = some old) :
    UpdateStructureBy o s facts old u ↔ UpdateStructureBy (StateOracle.frozen s) s facts old u := by
  simp only [UpdateStructureBy, h.openBinding u old hold, h.updateShape u old hold,
    h.attemptAppend u.context.actor.caller u.id old hold, iff_self]

theorem commandStructureBy_agrees (h : OracleAgrees o s) (facts : Facts) (c : Command) :
    commandStructureBy o s facts c ↔ commandStructureBy (StateOracle.frozen s) s facts c := by
  cases c
  case update u =>
    simp only [commandStructureBy, h.latestRow]
    exact and_congr Iff.rfl (forall_congr' fun old =>
      imp_congr_right fun hold => updateStructureBy_agrees h facts hold)
  case admit a =>
    simp only [commandStructureBy, h.latestRow]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    refine forall_congr' fun row => imp_congr_right fun hrow => ?_
    refine forall_congr' fun old => imp_congr_right fun hold => ?_
    simp only [h.attemptAppend a.context.actor.caller row.1 old hold,
      h.admitShape a row old hrow hold, iff_self]
  all_goals simp only [commandStructureBy, requestReplayBy, h.idempotentOrigin, h.coalescingRow,
    iff_self]

theorem callerBindingsBy_agrees (h : OracleAgrees o s) (c : Command) :
    callerBindingsBy o s c ↔ callerBindingsBy (StateOracle.frozen s) s c := by
  cases c <;> simp only [callerBindingsBy, CheckOffersBy, h.entryAt, h.committedChallenge,
    h.issueEntryRetained, iff_self]

theorem ownerAllowedBy_agrees (h : OracleAgrees o s) (policy : OwnerPolicy) (c : Command) :
    ownerAllowedBy o policy s c ↔ ownerAllowedBy (StateOracle.frozen s) policy s c := by
  cases c <;> simp only [ownerAllowedBy, h.latestRow, iff_self]

theorem missingBy_agrees (h : OracleAgrees o s) (c : Command) :
    missingBy o c = missingBy (StateOracle.frozen s) c := by
  cases c <;> simp only [missingBy, h.entryAt, h.latestRow, eq_self]

theorem conflictsBy_agrees (h : OracleAgrees o s) (c : Command) :
    conflictsBy o c = conflictsBy (StateOracle.frozen s) c := by
  cases c <;> simp only [conflictsBy, h.latestRow, h.latestEntryRevision, h.entryAt,
    h.deliveryDuplicate, eq_self]

theorem mismatchedIntentBy_agrees (h : OracleAgrees o s) (c : Command) :
    mismatchedIntentBy o c = mismatchedIntentBy (StateOracle.frozen s) c := by
  cases c <;> simp only [mismatchedIntentBy, requestReplayBy, h.idempotentOrigin, eq_self]

theorem guardBy_agrees (h : OracleAgrees o s) (policy : OwnerPolicy) (c : Command)
    (facts : Facts) :
    guardBy o policy s c facts = guardBy (StateOracle.frozen s) policy s c facts := by
  simp only [guardBy, commandStructureBy_agrees h facts c, callerBindingsBy_agrees h c,
    h.basisInvalid c, missingBy_agrees h c, conflictsBy_agrees h c, mismatchedIntentBy_agrees h c,
    ownerAllowedBy_agrees h policy c, eq_self]

theorem allocateCommandBy_agrees (h : OracleAgrees o s) (c : Command) (facts : Facts) :
    allocateCommandBy o c facts = allocateCommandBy (StateOracle.frozen s) c facts := by
  have used : o.allocatedHas = (StateOracle.frozen s).allocatedHas := funext h.allocatedHas
  simp only [allocateCommandBy, used, needsRowBy_agrees h c, eq_self]

theorem allocateCommandDemandBy_agrees (h : OracleAgrees o s) (c : Command) :
    allocateCommandDemandBy o c = allocateCommandDemandBy (StateOracle.frozen s) c := by
  have used : o.allocatedHas = (StateOracle.frozen s).allocatedHas := funext h.allocatedHas
  simp only [allocateCommandDemandBy, used, needsRowBy_agrees h c, eq_self]

theorem proposeBy_agrees (h : OracleAgrees o s) (c : Command) (facts : Facts) (ids : Selection) :
    proposeBy o s c facts ids = proposeBy (StateOracle.frozen s) s c facts ids := by
  cases c <;> simp only [proposeBy, requestReplayBy, h.idempotentOrigin, h.latestRow,
    h.coalescingRow, h.descriptorHas, eq_self]

theorem proposalStageBy_agrees (h : OracleAgrees o s) (c : Command) (facts : Facts) :
    proposalStageBy o s c facts = proposalStageBy (StateOracle.frozen s) s c facts := by
  unfold proposalStageBy
  rw [allocateCommandBy_agrees h]
  cases allocateCommandBy (StateOracle.frozen s) c facts with
  | mk allocation remaining =>
    cases allocation with
    | error e => rfl
    | ok ids =>
      dsimp only
      rw [proposeBy_agrees h]
      cases hq : proposeBy (StateOracle.frozen s) s c facts ids with
      | error e => rfl
      | ok pair =>
        obtain ⟨next, result⟩ := pair
        dsimp only
        rw [h.overflowing c facts ids next result (by rw [← proposeBy_frozen]; exact hq)]

theorem proposalDemandStageBy_agrees (h : OracleAgrees o s) (c : Command) (facts : Facts) :
    proposalDemandStageBy o s c facts = proposalDemandStageBy (StateOracle.frozen s) s c facts := by
  unfold proposalDemandStageBy
  rw [allocateCommandDemandBy_agrees h]
  apply bind_congr_leaf
  intro first _
  obtain ⟨allocation, consumed⟩ := first
  cases allocation with
  | error e => rfl
  | ok ids =>
    dsimp only
    rw [proposeBy_agrees h]
    cases hq : proposeBy (StateOracle.frozen s) s c facts ids with
    | error e => rfl
    | ok pair =>
      obtain ⟨next, result⟩ := pair
      dsimp only
      rw [h.overflowing c facts ids next result (by rw [← proposeBy_frozen]; exact hq)]

/-- An agreeing oracle's typed proposal = the frozen typed proposal. -/
theorem typedProposalBy_agrees (h : OracleAgrees o s) (policy : OwnerPolicy) (c : Command)
    (facts : Facts) :
    typedProposalBy o policy s c facts = Fvapi.Store.typedProposal policy s c facts := by
  rw [typedProposal_eq_frozen]
  unfold typedProposalBy
  rw [guardBy_agrees h, proposalStageBy_agrees h]

/-- An agreeing oracle's demand proposal = the frozen demand proposal (equal programs). -/
theorem proposalDemandBy_agrees (h : OracleAgrees o s) (policy : OwnerPolicy) (c : Command)
    (facts : Facts) :
    proposalDemandBy o policy s c facts = Fvapi.Store.proposalDemand policy s c facts := by
  rw [proposalDemand_eq_frozen]
  unfold proposalDemandBy
  rw [guardBy_agrees h, proposalDemandStageBy_agrees h]

end Agreement

/-! ### (3) Prepared decisions + serial loops -/

/-- The pure prepared decision: an agreeing oracle at the prestate, `build'` = `build` and the
checker at the tentative overlay = `checker` at the decision's own call (its `hash`, its checked
input) on the successful proposal ⇒ the frozen decision. `built` + `checked` range over every
backing `data` and `cache`, not only the decision's own build + visit (sufficient). -/
theorem decidePreparedFastBy_eq {Ω : Type} (src : OracleSource Ω)
    (checker' : Ω → ConstructionChecker) (checker : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (before : State) (ov : Ω) (command : Command) (facts : Facts)
    (base : CandidateData)
    (build' build : CandidateData → State → Result → Except ReadError CandidateData)
    (agrees : OracleAgrees (src.oracle before ov) before)
    (built : ∀ proposal result remaining,
      Fvapi.Store.typedProposal policy before command facts = (proposal, .ok result, remaining) →
        ∀ data, build' data proposal result = build data proposal result)
    (checked : ∀ proposal result remaining,
      Fvapi.Store.typedProposal policy before command facts = (proposal, .ok result, remaining) →
        ∀ (data : CandidateData) cache,
          checker' (src.observe before proposal ov) hash
              ⟨before, command, facts, data.address, data.observe⟩ proposal cache =
            checker hash ⟨before, command, facts, data.address, data.observe⟩ proposal cache) :
    decidePreparedFastBy src checker' policy hash before ov command facts base build' =
      decidePreparedFastWith checker policy hash before command facts base build := by
  unfold decidePreparedFastBy decidePreparedFastWith
  rw [typedProposalBy_agrees agrees]
  generalize Fvapi.Store.typedProposal policy before command facts = proposal at built checked ⊢
  obtain ⟨proposal, result, remaining⟩ := proposal
  cases result with
  | error e => rfl
  | ok result =>
    simp only [built proposal result remaining rfl, checked proposal result remaining rfl]
    rfl

/-- The pure serial loop: from any (state, overlay) in `I` = the frozen `preparedLoopWith`. -/
theorem preparedLoopBy_eq {ρ ε Ω : Type} (src : OracleSource Ω)
    (checker' : Ω → ConstructionChecker) (checker : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (before : State) (now : Nat) (base : CandidateData)
    (parse' : State → Ω → CandidateData → ρ → Except ε (Except DecisionError Command))
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build' : State → Ω → CandidateData → State → Result → Except ReadError CandidateData)
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    (I : State → Ω → Prop)
    (agrees : ∀ state ov, I state ov → OracleAgrees (src.oracle state ov) state)
    (parsed : ∀ state ov, I state ov → parse' state ov = parse state)
    (built : ∀ state ov, I state ov → ∀ command facts proposal result remaining,
      Fvapi.Store.typedProposal policy state command facts = (proposal, .ok result, remaining) →
        ∀ data, build' state ov data proposal result = build state data proposal result)
    (checked : ∀ state ov, I state ov → ∀ command facts proposal result remaining,
      Fvapi.Store.typedProposal policy state command facts = (proposal, .ok result, remaining) →
        ∀ (data : CandidateData) cache,
          checker' (src.observe state proposal ov) hash
              ⟨state, command, facts, data.address, data.observe⟩ proposal cache =
            checker hash ⟨state, command, facts, data.address, data.observe⟩ proposal cache)
    (step : ∀ state ov, I state ov → ∀ command facts data effect,
      (decidePreparedFastWith checker policy hash state command facts data
        (build state)).1.outcome = .ok effect →
      I effect.state (src.observe state effect.state ov)) :
    ∀ (inputs : List ρ) (state : State) (ov : Ω) (data : CandidateData)
      (remaining : List Entropy) (outcomes : List (Except DecisionError Settled))
      (reads : List (List ObjectKey)), I state ov →
      preparedLoopBy src checker' policy hash before now base parse' build' inputs state ov data
          remaining outcomes reads =
        Fvapi.Store.preparedLoopWith checker policy hash before now base parse build inputs state
          data remaining outcomes reads
  | [], _, _, _, _, _, _, _ => by
    simp only [preparedLoopBy, Fvapi.Store.preparedLoopWith, finalizeOutcomesOf]
    rfl
  | input :: rest, state, ov, data, remaining, outcomes, reads, inv => by
    simp only [preparedLoopBy, Fvapi.Store.preparedLoopWith, parsed state ov inv]
    cases parse state data input with
    | error e => rfl
    | ok parsedCommand =>
      cases parsedCommand with
      | error e =>
        exact preparedLoopBy_eq src checker' checker policy hash before now base parse' parse
          build' build I agrees parsed built checked step rest state ov data remaining _ _ inv
      | ok command =>
        dsimp only
        rw [decidePreparedFastBy_eq src checker' checker policy hash state ov command
          ⟨now, remaining⟩ data (build' state ov) (build state) (agrees state ov inv)
          (built state ov inv command ⟨now, remaining⟩)
          (checked state ov inv command ⟨now, remaining⟩)]
        have nextInv : I
            (match (decidePreparedFastWith checker policy hash state command ⟨now, remaining⟩ data
              (build state)).1.outcome with | .ok effect => effect.state | .error _ => state)
            (match (decidePreparedFastWith checker policy hash state command ⟨now, remaining⟩ data
              (build state)).1.outcome with
              | .ok effect => src.observe state effect.state ov
              | .error _ => ov) := by
          cases hd : (decidePreparedFastWith checker policy hash state command ⟨now, remaining⟩
              data (build state)).1.outcome with
          | ok effect => exact step state ov inv command ⟨now, remaining⟩ data effect hd
          | error e => exact inv
        exact preparedLoopBy_eq src checker' checker policy hash before now base parse' parse
          build' build I agrees parsed built checked step rest _ _ _ _ _ _ nextInv

/-- The pure batch: `decideBatchPreparedBy` from (before, ov) in `I` = `decideBatchPreparedWith`. -/
theorem decideBatchPreparedBy_eq {ρ ε Ω : Type} (src : OracleSource Ω)
    (checker' : Ω → ConstructionChecker) (checker : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (before : State) (ov : Ω) (now : Nat) (entropy : List Entropy)
    (base : CandidateData) (inputs : List ρ)
    (parse' : State → Ω → CandidateData → ρ → Except ε (Except DecisionError Command))
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build' : State → Ω → CandidateData → State → Result → Except ReadError CandidateData)
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    (I : State → Ω → Prop)
    (agrees : ∀ state ov, I state ov → OracleAgrees (src.oracle state ov) state)
    (parsed : ∀ state ov, I state ov → parse' state ov = parse state)
    (built : ∀ state ov, I state ov → ∀ command facts proposal result remaining,
      Fvapi.Store.typedProposal policy state command facts = (proposal, .ok result, remaining) →
        ∀ data, build' state ov data proposal result = build state data proposal result)
    (checked : ∀ state ov, I state ov → ∀ command facts proposal result remaining,
      Fvapi.Store.typedProposal policy state command facts = (proposal, .ok result, remaining) →
        ∀ (data : CandidateData) cache,
          checker' (src.observe state proposal ov) hash
              ⟨state, command, facts, data.address, data.observe⟩ proposal cache =
            checker hash ⟨state, command, facts, data.address, data.observe⟩ proposal cache)
    (step : ∀ state ov, I state ov → ∀ command facts data effect,
      (decidePreparedFastWith checker policy hash state command facts data
        (build state)).1.outcome = .ok effect →
      I effect.state (src.observe state effect.state ov))
    (start : I before ov) :
    decideBatchPreparedBy src checker' policy hash before ov now entropy base inputs parse'
        build' =
      decideBatchPreparedWith checker policy hash before now entropy base inputs parse build :=
  preparedLoopBy_eq src checker' checker policy hash before now base parse' parse build' build I
    agrees parsed built checked step inputs before ov base entropy [] [] start

/-- The demand decision: the pure decision's premises over the proposal program's leaves ⇒ the
frozen demand decision (equal programs). -/
theorem decidePreparedDemandBy_eq {Ω : Type} (src : OracleSource Ω)
    (checker' : Ω → ConstructionChecker) (checker : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (before : State) (ov : Ω) (command : Command) (facts : Facts)
    (base : CandidateData)
    (build' build : CandidateData → State → Result → Except ReadError CandidateData)
    (agrees : OracleAgrees (src.oracle before ov) before)
    (built : ∀ proposal result consumed,
      Leaf (Fvapi.Store.proposalDemand policy before command facts)
        (proposal, .ok result, consumed) →
        ∀ data, build' data proposal result = build data proposal result)
    (checked : ∀ proposal result consumed,
      Leaf (Fvapi.Store.proposalDemand policy before command facts)
        (proposal, .ok result, consumed) →
        ∀ (data : CandidateData) cache,
          checker' (src.observe before proposal ov) hash
              ⟨before, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩ proposal cache =
            checker hash ⟨before, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩
              proposal cache) :
    decidePreparedDemandBy src checker' policy hash before ov command facts base build' =
      decidePreparedDemandWith checker policy hash before command facts base build := by
  simp only [decidePreparedDemandBy, decidePreparedDemandWith, Bind.bind,
    proposalDemandBy_agrees agrees]
  apply bind_congr_leaf
  intro first leaf
  obtain ⟨proposal, result, consumed⟩ := first
  cases result with
  | error e => rfl
  | ok result =>
    simp only [built proposal result consumed leaf, checked proposal result consumed leaf]
    rfl

/-- The demand serial loop: from any (state, overlay) in `I` = the frozen
`preparedDemandLoopWith` (equal programs). -/
theorem preparedDemandLoopBy_eq {ρ ε Ω : Type} (src : OracleSource Ω)
    (checker' : Ω → ConstructionChecker) (checker : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (before : State) (facts : Facts) (base : CandidateData)
    (parse' : State → Ω → CandidateData → ρ → Except ε (Except DecisionError Command))
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build' : State → Ω → CandidateData → State → Result → Except ReadError CandidateData)
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    (I : State → Ω → Prop)
    (agrees : ∀ state ov, I state ov → OracleAgrees (src.oracle state ov) state)
    (parsed : ∀ state ov, I state ov → parse' state ov = parse state)
    (built : ∀ state ov, I state ov → ∀ command proposal result consumed,
      Leaf (Fvapi.Store.proposalDemand policy state command facts)
        (proposal, .ok result, consumed) →
        ∀ data, build' state ov data proposal result = build state data proposal result)
    (checked : ∀ state ov, I state ov → ∀ command proposal result consumed,
      Leaf (Fvapi.Store.proposalDemand policy state command facts)
        (proposal, .ok result, consumed) →
        ∀ (data : CandidateData) cache,
          checker' (src.observe state proposal ov) hash
              ⟨state, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩ proposal cache =
            checker hash ⟨state, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩
              proposal cache)
    (step : ∀ state ov, I state ov → ∀ command data decision nextData effect,
      Leaf (decidePreparedDemandWith checker policy hash state command facts data (build state))
        (decision, nextData) →
      decision.outcome = .ok effect → I effect.state (src.observe state effect.state ov)) :
    ∀ (inputs : List ρ) (state : State) (ov : Ω) (data : CandidateData)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (consumed : List Entropy), I state ov →
      preparedDemandLoopBy src checker' policy hash before facts base parse' build' inputs state ov
          data outcomes reads consumed =
        Fvapi.Store.preparedDemandLoopWith checker policy hash before facts base parse build
          inputs state data outcomes reads consumed
  | [], _, _, _, _, _, _, _ => by
    simp only [preparedDemandLoopBy, Fvapi.Store.preparedDemandLoopWith, finalizeOutcomesOf]
    rfl
  | input :: rest, state, ov, data, outcomes, reads, consumed, inv => by
    simp only [preparedDemandLoopBy, Fvapi.Store.preparedDemandLoopWith, parsed state ov inv]
    cases parse state data input with
    | error e => rfl
    | ok parsedCommand =>
      cases parsedCommand with
      | error e =>
        exact preparedDemandLoopBy_eq src checker' checker policy hash before facts base parse'
          parse build' build I agrees parsed built checked step rest state ov data _ _ consumed
          inv
      | ok command =>
        dsimp only
        rw [decidePreparedDemandBy_eq src checker' checker policy hash state ov command facts data
          (build' state ov) (build state) (agrees state ov inv) (built state ov inv command)
          (checked state ov inv command)]
        apply bind_congr_leaf
        intro first leaf
        obtain ⟨decision, nextData⟩ := first
        have nextInv : I
            (match decision.outcome with | .ok effect => effect.state | .error _ => state)
            (match decision.outcome with
              | .ok effect => src.observe state effect.state ov
              | .error _ => ov) := by
          cases hd : decision.outcome with
          | ok effect =>
            exact step state ov inv command data decision nextData effect
              (leaf_serving _ _ leaf) hd
          | error e => exact inv
        exact preparedDemandLoopBy_eq src checker' checker policy hash before facts base parse'
          parse build' build I agrees parsed built checked step rest _ _ _ _ _ _ nextInv

/-- The demand batch: from (before, ov) in `I` = `decideBatchPreparedDemandWith`. -/
theorem decideBatchPreparedDemandBy_eq {ρ ε Ω : Type} (src : OracleSource Ω)
    (checker' : Ω → ConstructionChecker) (checker : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (before : State) (ov : Ω) (facts : Facts) (base : CandidateData)
    (inputs : List ρ)
    (parse' : State → Ω → CandidateData → ρ → Except ε (Except DecisionError Command))
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build' : State → Ω → CandidateData → State → Result → Except ReadError CandidateData)
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    (I : State → Ω → Prop)
    (agrees : ∀ state ov, I state ov → OracleAgrees (src.oracle state ov) state)
    (parsed : ∀ state ov, I state ov → parse' state ov = parse state)
    (built : ∀ state ov, I state ov → ∀ command proposal result consumed,
      Leaf (Fvapi.Store.proposalDemand policy state command facts)
        (proposal, .ok result, consumed) →
        ∀ data, build' state ov data proposal result = build state data proposal result)
    (checked : ∀ state ov, I state ov → ∀ command proposal result consumed,
      Leaf (Fvapi.Store.proposalDemand policy state command facts)
        (proposal, .ok result, consumed) →
        ∀ (data : CandidateData) cache,
          checker' (src.observe state proposal ov) hash
              ⟨state, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩ proposal cache =
            checker hash ⟨state, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩
              proposal cache)
    (step : ∀ state ov, I state ov → ∀ command data decision nextData effect,
      Leaf (decidePreparedDemandWith checker policy hash state command facts data (build state))
        (decision, nextData) →
      decision.outcome = .ok effect → I effect.state (src.observe state effect.state ov))
    (start : I before ov) :
    decideBatchPreparedDemandBy src checker' policy hash before ov facts base inputs parse'
        build' =
      decideBatchPreparedDemandWith checker policy hash before facts base inputs parse build :=
  preparedDemandLoopBy_eq src checker' checker policy hash before facts base parse' parse build'
    build I agrees parsed built checked step inputs before ov base [] [] [] start

/-! ### (4) Witness: the frozen oracle over a `Unit` overlay -/

/-- The frozen oracle at every prestate; the overlay carries nothing. -/
def frozenSource : OracleSource Unit where
  oracle state _ := StateOracle.frozen state
  observe _ _ _ := ()

theorem decideBatchPreparedBy_frozen {ρ ε : Type} (checker : ConstructionChecker)
    (policy : OwnerPolicy) (hash : Hash) (before : State) (now : Nat) (entropy : List Entropy)
    (base : CandidateData) (inputs : List ρ)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    decideBatchPreparedBy frozenSource (fun _ => checker) policy hash before () now entropy base
        inputs (fun state _ => parse state) (fun state _ => build state) =
      decideBatchPreparedWith checker policy hash before now entropy base inputs parse build :=
  decideBatchPreparedBy_eq frozenSource (fun _ => checker) checker policy hash before () now
    entropy base inputs (fun state _ => parse state) parse (fun state _ => build state) build
    (fun _ _ => True) (fun state _ _ => agrees_frozen state) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; trivial) trivial

theorem decideBatchPreparedDemandBy_frozen {ρ ε : Type} (checker : ConstructionChecker)
    (policy : OwnerPolicy) (hash : Hash) (before : State) (facts : Facts) (base : CandidateData)
    (inputs : List ρ)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    decideBatchPreparedDemandBy frozenSource (fun _ => checker) policy hash before () facts base
        inputs (fun state _ => parse state) (fun state _ => build state) =
      decideBatchPreparedDemandWith checker policy hash before facts base inputs parse build :=
  decideBatchPreparedDemandBy_eq frozenSource (fun _ => checker) checker policy hash before ()
    facts base inputs (fun state _ => parse state) parse (fun state _ => build state) build
    (fun _ _ => True) (fun state _ _ => agrees_frozen state) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; trivial) trivial

end FvapiProof.Store.A0Seam
