import FvapiProof.Store.K7Step
import FvapiProof.Store.N6Seal
import FvapiRef.Store.PointSidecars

open private Fvapi.Store.propose Fvapi.Store.typedProposal Fvapi.Store.proposalDemand
  Fvapi.Store.preparedLoop from FvapiRef.Store.Apply

/-! Store walks section A: `Appends base later` = every history of `later` extends `base`'s
(chronological prefixes) — the serial step relation the section A overlays read, each consumer
taking the NEW suffixes it needs (`StateDelta`). Every typed proposal (accepted or rejected), every
demand proposal leaf and every pure prepared batch is one; it gives K2's `Grows` and N6a's
`Extends`; the NEW suffixes of a two-step prefix split. -/
namespace FvapiProof.Store.SectionDelta

open Fvapi.Store FvapiProof.Store.N6Index FvapiProof.Store.N6Loop FvapiProof.Store.K7Step

structure Appends (base later : State) : Prop where
  entries : base.entries.toList <+: later.entries.toList
  origins : base.origins.toList <+: later.origins.toList
  revisions : base.revisions.toList <+: later.revisions.toList
  audits : base.audits.toList <+: later.audits.toList
  answers : base.answers.toList <+: later.answers.toList
  admissions : base.admissions.toList <+: later.admissions.toList
  deliveries : base.deliveries.toList <+: later.deliveries.toList
  descriptors : base.descriptors.toList <+: later.descriptors.toList
  authority : base.authority.toList <+: later.authority.toList

theorem appends_refl (s : State) : Appends s s :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _⟩

theorem appends_trans {a b c : State} (ab : Appends a b) (bc : Appends b c) : Appends a c :=
  ⟨ab.entries.trans bc.entries, ab.origins.trans bc.origins, ab.revisions.trans bc.revisions,
    ab.audits.trans bc.audits, ab.answers.trans bc.answers, ab.admissions.trans bc.admissions,
    ab.deliveries.trans bc.deliveries, ab.descriptors.trans bc.descriptors,
    ab.authority.trans bc.authority⟩

theorem Appends.grows {base later : State} (a : Appends base later) :
    FvapiProof.Store.K2Index.Grows base later :=
  ⟨a.entries, a.revisions, a.origins⟩

theorem Appends.extends {base later : State} (a : Appends base later) : Extends base later :=
  ⟨a.authority, a.revisions⟩

theorem extend_appends (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    Appends s (extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [extend, FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]
    exact List.prefix_append _ _

theorem appends_of_shape {s : State} {c : Command} {p : State} (shape : StepShape s c p) :
    Appends s p := by
  rcases shape with rfl | ⟨tag, caller, audits, origins, rows, entries, answers, admissions,
    deliveries, descriptors, rfl, -⟩
  · exact appends_refl _
  · exact extend_appends s tag caller audits origins rows entries answers admissions deliveries
      descriptors

theorem propose_appends {s : State} {c : Command} {facts : Facts} {ids : Selection}
    {next : State} {r : Result} (ok : Fvapi.Store.propose s c facts ids = .ok (next, r)) :
    Appends s next :=
  appends_of_shape (propose_shape ok)

/-- Every typed proposal (accepted or rejected) appends to its state. -/
theorem typedProposal_appends (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) : Appends state (Fvapi.Store.typedProposal policy state command facts).1 :=
  appends_of_shape (typedProposal_shape policy state command facts)

/-- Every result of a demand proposal appends to its state (rejections keep it). -/
theorem proposalDemand_appends (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    AllLeaves (fun value => Appends state value.1)
      (Fvapi.Store.proposalDemand policy state command facts) := by
  simp only [Fvapi.Store.proposalDemand, Pure.pure, Bind.bind]
  repeat' split
  all_goals first
    | exact allLeaves_done (appends_refl _)
    | (apply allLeaves_bind
       intro first _
       obtain ⟨allocation, consumed⟩ := first
       dsimp only
       repeat' split
       all_goals first
         | exact allLeaves_done (appends_refl _)
         | exact allLeaves_done (propose_appends ‹_›))

/-- An accepted prepared decision's state = its typed proposal ⇒ it appends to the command
state. -/
theorem decidePreparedFast_appends (policy : OwnerPolicy) (hash : Hash) (state : State)
    (command : Command) (facts : Facts) (data : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) (effect : Effect)
    (accepted : (decidePreparedFast policy hash state command facts data build).1.outcome =
      .ok effect) :
    Appends state effect.state := by
  have grown := typedProposal_appends policy state command facts
  unfold decidePreparedFast at accepted
  generalize Fvapi.Store.typedProposal policy state command facts = proposal at grown accepted
  obtain ⟨next, result, remaining⟩ := proposal
  simp only at grown accepted
  repeat' split at accepted
  all_goals first
    | (simp only [Except.ok.injEq] at accepted; subst accepted; exact grown)
    | cases accepted

theorem finalize_appends {α : Type} (base state : State) (outcomes : List (Except DecisionError α))
    (grown : Appends base state) :
    Appends base (Fvapi.Store.finalizeOutcomes base state outcomes).1 := by
  unfold Fvapi.Store.finalizeOutcomes
  split
  · exact appends_refl base
  · split
    · exact ⟨grown.entries, grown.origins, grown.revisions, grown.audits, grown.answers,
        grown.admissions, grown.deliveries, grown.descriptors, grown.authority⟩
    · exact appends_refl base

theorem preparedLoop_appends {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash) (before : State)
    (now : Nat) (start : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (batch : PreparedBatch), Appends before state →
      Fvapi.Store.preparedLoop policy hash before now start parse build inputs state data
        remaining outcomes reads = .ok batch → Appends before batch.state
  | [], state, data, remaining, outcomes, reads, batch, grown, ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    revert ran
    have final := finalize_appends before state outcomes.reverse grown
    generalize Fvapi.Store.finalizeOutcomes before state outcomes.reverse = finalized at final
    obtain ⟨final', finalized'⟩ := finalized
    intro ran
    simp only [Except.ok.injEq] at ran
    subst ran
    exact final
  | input :: rest, state, data, remaining, outcomes, reads, batch, grown, ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    split at ran
    · cases ran
    · exact preparedLoop_appends policy hash before now start parse build rest state data
        remaining _ _ batch grown ran
    · rename_i command _
      rw [decidePrepared_eq_fast] at ran
      refine preparedLoop_appends policy hash before now start parse build rest _ _ _ _ _ batch
        ?_ ran
      split
      · rename_i effect accepted
        exact appends_trans grown (decidePreparedFast_appends _ _ _ _ _ _ _ effect accepted)
      · exact grown

/-- The pure batch's prepared state appends to the base (the point sidecars' seal premise). -/
theorem decideBatchPrepared_appends {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash)
    (before : State) (now : Nat) (entropy : List Entropy) (start : CandidateData)
    (inputs : List ρ) (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    {batch : PreparedBatch}
    (ran : decideBatchPrepared policy hash before now entropy start inputs parse build =
      .ok batch) :
    Appends before batch.state :=
  preparedLoop_appends policy hash before now start parse build inputs before start entropy [] []
    batch (appends_refl before) ran

/-! ### NEW suffixes -/

@[simp] theorem StateDelta.append_revisions (a b : StateDelta) :
    (a ++ b).revisions = a.revisions ++ b.revisions := rfl

@[simp] theorem StateDelta.append_origins (a b : StateDelta) :
    (a ++ b).origins = a.origins ++ b.origins := rfl

@[simp] theorem StateDelta.append_answers (a b : StateDelta) :
    (a ++ b).answers = a.answers ++ b.answers := rfl

@[simp] theorem StateDelta.append_entries (a b : StateDelta) :
    (a ++ b).entries = a.entries ++ b.entries := rfl

@[simp] theorem StateDelta.append_deliveries (a b : StateDelta) :
    (a ++ b).deliveries = a.deliveries ++ b.deliveries := rfl

theorem drop_split {α : Type} {a b c : Hist α} (p1 : a.toList <+: b.toList)
    (p2 : b.toList <+: c.toList) :
    c.drop a.length = b.drop a.length ++ c.drop b.length := by
  obtain ⟨x, hx⟩ := p1
  obtain ⟨y, hy⟩ := p2
  rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.drop_eq,
    FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq,
    FvapiProof.Store.Hist.length_eq, ← hy, ← hx]
  simp

/-- A two-step prefix's NEW suffixes = the first step's then the second's. -/
theorem delta_split {base pre next : State} (p1 : Appends base pre) (p2 : Appends pre next) :
    StateDelta.of base next = StateDelta.of base pre ++ StateDelta.of pre next := by
  unfold StateDelta.of
  rw [drop_split p1.revisions p2.revisions, drop_split p1.origins p2.origins,
    drop_split p1.answers p2.answers, drop_split p1.entries p2.entries,
    drop_split p1.deliveries p2.deliveries]
  rfl

theorem delta_self (s : State) : StateDelta.of s s = ⟨[], [], [], [], []⟩ := by
  simp only [StateDelta.of, FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq,
    List.drop_length]

end FvapiProof.Store.SectionDelta
