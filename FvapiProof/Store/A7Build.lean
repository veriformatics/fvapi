import FvapiProof.Store.A7Facts
import FvapiProof.Store.A3Agrees
import FvapiProof.Store.K7Demand

open private Fvapi.Store.propose Fvapi.Store.typedProposal Fvapi.Store.proposalDemand
  from FvapiRef.Store.Apply

/-! Store walks SW-A7 (checkpoint 2): the shipped build's NEW-row `attempt_count` from the prestate
overlay's attempt facts (`prepareRecordsA7`) = the frozen walk (`prepareRecordsIdx`) on every
accepted step: each NEW revision of an `.ok` proposal has no attempts or extends its row's current
revision (`typedProposal_extends`), and there the facts' count = `attemptCount`
(`countAfter_eq`). -/
namespace FvapiProof.Store.A7Build

open Fvapi.Store FvapiProof.Store.A7Facts FvapiProof.Store.N6Loop

theorem rowValue_eq_with (address : AddressMap) (head : Fvapi.Json.Value) (r : Row) :
    rowValue address head r = rowValueWith address head r (attemptCount r.attempts) := rfl

theorem prepareRecordsBy_eq_count (latest : State → String → String → Option Row)
    (oldGen : State → GenOracle) (newGen : State → LogicalRef → Option Nat) (founder : String)
    (hash : Hash) :
    prepareRecordsBy latest oldGen newGen founder hash =
      prepareRecordsCountBy latest oldGen newGen (fun _ r => attemptCount r.attempts) founder
        hash :=
  rfl

/-- The count is read for the NEW rows alone. -/
theorem prepareRecordsCountBy_congr (latest : State → String → String → Option Row)
    (oldGen : State → GenOracle) (newGen : State → LogicalRef → Option Nat)
    {c₁ c₂ : State → Row → Nat} (founder : String) (hash : Hash) (before : State)
    (start : CandidateData) (next : State) (result : Result)
    (same : ∀ row ∈ next.revisions.drop before.revisions.length,
      c₁ before row = c₂ before row) :
    prepareRecordsCountBy latest oldGen newGen c₁ founder hash before start next result =
      prepareRecordsCountBy latest oldGen newGen c₂ founder hash before start next result := by
  unfold prepareRecordsCountBy
  apply FvapiProof.Store.N4Spine.bind_congr_ok
  intro _ _
  apply FvapiProof.Store.N4Spine.bind_congr_ok
  intro _ _
  dsimp only
  congr 1
  exact FvapiProof.Store.K2Sizes.forIn_eq_mem _ _ _
    (fun row hrow s => by simp only [same row hrow]) _

/-! ### The facts' count -/

/-- A row without attempts, or extending its key's current revision's attempts. -/
abbrev RowExtends (s : State) (r : Row) : Prop :=
  r.attempts.toList = [] ∨
    ∃ old, latestRow s r.caller r.id = some old ∧ old.attempts.toList <+: r.attempts.toList

/-- Each NEW revision of `p` over `s` extends (`RowExtends`). -/
def NewRowsExtend (s p : State) : Prop :=
  ∀ r ∈ p.revisions.drop s.revisions.length, RowExtends s r

/-- Over facts exact for `s`, a row without attempts or extending its row's current revision:
the facts' count = the frozen `attemptCount`. -/
theorem countAfter_eq {facts : AttemptFacts} {s : State} (exact : FactsExact facts s) {r : Row}
    (grown : RowExtends s r) :
    facts.countAfter r = attemptCount r.attempts := by
  unfold AttemptFacts.countAfter
  by_cases e : r.attempts.isEmpty = true
  · simp only [e, ↓reduceIte]
    rw [FvapiProof.Store.Hist.isEmpty_eq] at e
    rw [attemptCount_eq, List.isEmpty_iff.mp e]
    rfl
  · simp only [e, Bool.false_eq_true, ↓reduceIte]
    rcases grown with empty | ⟨old, found, suffix, same⟩
    · rw [FvapiProof.Store.Hist.isEmpty_eq, empty] at e
      exact absurd rfl e
    · have row := exact r.caller r.id
      rw [attemptsOf_latest found] at row
      rw [FvapiProof.Store.Hist.drop_eq, row.events, ← same, List.drop_left, row.max,
        attemptCount_eq, ← same]
      simp [maxOf, List.foldl_append]

/-! ### The NEW revisions of an `.ok` proposal -/

theorem extend_rows (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    (extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors).revisions.drop s.revisions.length = rows := by
  simp [extend, FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq]

theorem self_extends (s : State) : NewRowsExtend s s := by
  intro r member
  simp [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq] at member

theorem latest_self {s : State} {caller id : String} {old : Row}
    (found : latestRow s caller id = some old) : latestRow s old.caller old.id = some old := by
  obtain ⟨rfl, rfl⟩ := key_of_latest found
  exact found

/-- A coalesced miss's row = its key's current revision (E-A39 revision uniqueness). -/
theorem coalescing_latest {s : State} (valid : (FvapiSpec.StoreModel.toState s).Valid)
    {caller : String} {keys : Keys} {old : Row} (found : coalescingRow s caller keys = some old) :
    latestRow s old.caller old.id = some old := by
  rw [FvapiProof.Store.TierB.coalescingRow_listMeaning] at found
  exact FvapiProof.Store.A3Agrees.current_latest
    (FvapiProof.Store.K2Index.rowFacts_of_valid valid) (List.mem_of_find?_eq_some found)

theorem appended_prefix (old : Row) (xs : List Attempt) :
    old.attempts.toList <+: (old.attempts ++ xs).toList := by
  rw [FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]
  exact List.prefix_append _ _

/-- An appended row (update, attached admit) over its key's current revision `old`. -/
theorem extends_appended {s : State} {caller id : String} {old r : Row} {xs : List Attempt}
    (found : require (latestRow s caller id) = .ok old) (hc : r.caller = old.caller)
    (hi : r.id = old.id) (ha : r.attempts = old.attempts ++ xs) : RowExtends s r := by
  refine Or.inr ⟨old, ?_, ?_⟩
  · rw [hc, hi]
    exact latest_self (FvapiProof.Store.K7Step.require_eq_ok.mp found)
  · rw [ha]
    exact appended_prefix old xs

/-- A coalesced miss's row (attempts kept) over the found current revision `old`. -/
theorem extends_kept {s : State} (valid : (FvapiSpec.StoreModel.toState s).Valid)
    {caller : String} {keys : Keys} {old r : Row} (found : coalescingRow s caller keys = some old)
    (hc : r.caller = old.caller) (hi : r.id = old.id) (ha : r.attempts = old.attempts) :
    RowExtends s r := by
  refine Or.inr ⟨old, ?_, ?_⟩
  · rw [hc, hi]
    exact coalescing_latest valid found
  · rw [ha]
    exact List.prefix_refl _

/-- Every `.ok` raw proposal of a valid state: its NEW revisions (≤ 1) have no attempts (a first
row) or extend their row's current revision (update / attached admit append ≤ 1, a coalesced miss
keeps them). -/
theorem propose_extends {s : State} {c : Command} {facts : Facts} {ids : Selection}
    {next : State} {r : Result} (valid : (FvapiSpec.StoreModel.toState s).Valid)
    (ok : Fvapi.Store.propose s c facts ids = .ok (next, r)) : NewRowsExtend s next := by
  simp only [Fvapi.Store.propose] at ok
  repeat' (first
    | split at ok
    | (have peeled := FvapiProof.Store.StartupSound.bind_ok.mp ok
       clear ok
       obtain ⟨_, _, ok⟩ := peeled))
  all_goals (try simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok)
  all_goals (try obtain ⟨rfl, -⟩ := ok)
  -- tactic-level alternatives alone: a nested `by` logs its error instead of failing `first`
  all_goals first
    | exact self_extends s
    | (intro row member
       rw [extend_rows] at member
       simp only [List.mem_singleton] at member
       subst member
       first
        | exact Or.inl rfl
        | (apply extends_appended
           case found => assumption
           all_goals rfl)
        | (apply extends_kept valid
           case found => assumption
           all_goals rfl))
    -- `admit`: the loop has split `match request.row`; its rows = the bind's `pure` (none | one)
    | (rename_i rows found
       simp only [pure, Except.pure, Except.ok.injEq] at found
       subst found
       intro row member
       rw [extend_rows] at member
       simp only [List.mem_singleton, List.not_mem_nil] at member
       all_goals
         subst member
         apply extends_appended
         case found => assumption
         all_goals rfl)
    | cases ok

theorem typedProposal_extends (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) (valid : (FvapiSpec.StoreModel.toState state).Valid) :
    NewRowsExtend state (Fvapi.Store.typedProposal policy state command facts).1 := by
  simp only [Fvapi.Store.typedProposal, Id.run]
  repeat' split
  all_goals first
    | exact self_extends state
    | exact propose_extends valid ‹Fvapi.Store.propose _ _ _ _ = Except.ok _›

open FvapiSpec.StoreModel in
/-- An accepted proposal leaf of a valid state's `proposalDemand` over valid configured ids: the
proposal = the typed proposal over the served facts (K7Demand.okLeaf_facts' route), so its NEW
revisions extend. -/
theorem demandLeaf_extends (implementation : Fvapi.Store.OwnerPolicy) {state : State}
    {command : Command} {now : Nat} {ids : List Entropy} (hids : Facts.Valid ⟨now, ids⟩)
    (valid : (toState state).Valid) {v : State × Except Error Result × List Entropy}
    (leaf : Leaf (Fvapi.Store.proposalDemand implementation state command ⟨now, ids⟩) v)
    (ok : v.2.1.isOk = true) : NewRowsExtend state v.1 := by
  obtain ⟨served, reach⟩ :=
    FvapiProof.Store.K7Demand.proposalDemand_okReach implementation state command ⟨now, ids⟩ v
      leaf ok
  have htape := FvapiProof.Store.K7Demand.facts_valid hids.1
    (FvapiProof.Store.K7Demand.validLeaf_facts reach)
  have run := FvapiProof.Store.K7Demand.validLeaf_run reach
  obtain ⟨h1, -, -⟩ := FvapiProof.Store.ModelDemand.proposalDemand_run implementation state
    command now ids served hids htape
  rw [run] at h1
  dsimp only at h1
  rw [h1]
  exact typedProposal_extends implementation state command _ valid

/-! ### The build twin = the frozen build on every accepted step -/

/-- At the exact overlay of a valid state growing from `base`, over a proposal whose NEW revisions
extend: the SW-A7 build = the N6a build. -/
theorem prepareRecordsA7_eq {root : SealedRoot} {base state : State} (gens : GenIndex)
    (founder : String) (hash : Hash) (rowExact : FvapiProof.Store.N6Index.RowExact root.rows base)
    (positions : FvapiProof.Store.A3Positions.PositionsExact root.positions base)
    (factsExact : FactsExact root.points.facts base)
    (grows : FvapiProof.Store.SectionDelta.Appends base state)
    (valid : (FvapiSpec.StoreModel.toState state).Valid) {data : CandidateData} {next : State}
    {result : Result} (grown : NewRowsExtend state next) :
    prepareRecordsA7 gens base founder hash (FvapiProof.Store.A3Agrees.overlayOf root base state)
        state data next result =
      prepareRecordsIdx gens root.rows base founder hash state data next result := by
  have facts := factsExact_extend factsExact grows.revisions valid
  unfold prepareRecordsA7
  rw [prepareRecordsCountBy_congr _ _ _ founder hash state data next result
    (c₂ := fun _ r => attemptCount r.attempts)
    (fun row member => countAfter_eq facts (grown row member)), ← prepareRecordsBy_eq_count]
  exact congrFun (congrFun (congrFun (FvapiProof.Store.A3Agrees.prepareRecordsA3_eq gens founder
    hash rowExact positions grows.revisions) data) next) result

end FvapiProof.Store.A7Build
