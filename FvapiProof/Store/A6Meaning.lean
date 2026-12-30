import FvapiProof.Store.A7Build

open private Fvapi.Store.propose Fvapi.Store.typedProposal Fvapi.Store.proposalDemand
  from FvapiRef.Store.Apply

/-! Store walks SW-A6 (`docs/contracts/U4A-storewalk.md` `| SW-A6 |`): the construction checker's
NEW-root meaning over the serial step's delta (`meaningStep`, Fvapi/Store/GraphBy.lean) = the frozen
`meaningBy` at every NEW root of a typed step (`StepShape`), for every address, World, ref and
payload (`none`, wrong ref/kind/bytes, payload, binding, history/item/generation and founder cases
are inputs, not premises). Uniqueness from the reviewed validity alone: an OLD item's logical ref is
rooted in an OLD event (`AuthorityExact`: `logicalRefs` ⊆ the roots) and the step's roots are
disjoint from every OLD root (`roots_nodup` at the proposal, valid by the typed transition:
`typedProposal_valid`), so no OLD item carries a NEW root's identity whether or not the NEW witness
holds. The row arm reads SW-A7's exact encoder at `count`, equal to `attemptCount` on the NEW rows
(`counted`). -/

namespace FvapiProof.Store.A6Meaning

open Fvapi.Store FvapiSpec.StoreModel
open FvapiProof.Store.K7Step

/-- A scan over OLD ++ NEW = over NEW when no OLD item passes. -/
theorem any_old_free {α : Type} {old new : List α} {f : α → Bool}
    (free : ∀ x ∈ old, f x = false) : (old ++ new).any f = new.any f := by
  rw [List.any_append]
  have none : old.any f = false := by
    rw [List.any_eq_false]
    intro x hx
    simp only [free x hx, Bool.false_eq_true, not_false_eq_true]
  rw [none, Bool.false_or]

/-- `List.any` congruence over the list's own members. -/
theorem any_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.any_cons, List.any_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- The step's chronological lists = OLD ++ the appended ones. -/
theorem extend_lists (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    let p := extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors
    p.entries.toList = s.entries.toList ++ entries ∧
      p.origins.toList = s.origins.toList ++ origins ∧
      p.revisions.toList = s.revisions.toList ++ rows ∧
      p.audits.toList = s.audits.toList ++ audits ∧
      p.answers.toList = s.answers.toList ++ answers ∧
      p.admissions.toList = s.admissions.toList ++ admissions ∧
      p.deliveries.toList =
        s.deliveries.toList ++ deliveries.map (fun v => (s.counters.operation + 1, v)) ∧
      p.descriptors.toList = s.descriptors.toList ++ descriptors ∧
      p.founder = s.founder := by
  intro p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p, extend, FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]

/-- `h.drop h.length-prefix` of a grown history = the appended suffix. -/
theorem drop_grown {α : Type} {h g : Hist α} {xs : List α} (grown : g.toList = h.toList ++ xs) :
    g.drop h.length = xs := by
  rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, grown, List.drop_left]

/-! ### OLD items are rooted in OLD events (the K7Step template over the spec's `logicalRefs`) -/

theorem origin_rooted {s : State} (valid : (toState s).Valid) {o : Origin}
    (ho : o ∈ s.origins.toList) :
    ∃ e ∈ s.authority.toList, LogicalRef.origin o.caller o.id ∈ e.roots := by
  have here : FvapiSpec.Store.LogicalRef.origin o.caller o.id ∈
      (toState s).origins.map (fun o => FvapiSpec.Store.LogicalRef.origin o.caller o.id) := by
    simp only [toState, chron_eq, List.map_map]
    exact List.mem_map.mpr ⟨o, ho, rfl⟩
  apply rooted_of_spec (r := LogicalRef.origin o.caller o.id)
  apply valid.2.2.1.2.2.1.subset
  simp only [FvapiSpec.Store.logicalRefs, List.mem_append, toLogicalRef, here, true_or, or_true]

theorem row_rooted {s : State} (valid : (toState s).Valid) {r : Row}
    (hr : r ∈ s.revisions.toList) :
    ∃ e ∈ s.authority.toList, LogicalRef.row r.caller r.id r.revision ∈ e.roots := by
  have here : FvapiSpec.Store.LogicalRef.row r.caller r.id r.revision ∈
      (toState s).revisions.map
        (fun r => FvapiSpec.Store.LogicalRef.row r.caller r.id r.revision) := by
    simp only [toState, chron_eq, List.map_map]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  apply rooted_of_spec (r := LogicalRef.row r.caller r.id r.revision)
  apply valid.2.2.1.2.2.1.subset
  simp only [FvapiSpec.Store.logicalRefs, List.mem_append, toLogicalRef, here, true_or, or_true]

theorem entry_rooted {s : State} (valid : (toState s).Valid) {x : Entry}
    (hx : x ∈ s.entries.toList) :
    ∃ e ∈ s.authority.toList, LogicalRef.entry x.identity ∈ e.roots := by
  have here : FvapiSpec.Store.LogicalRef.entry (toEntryId x.identity) ∈
      (toState s).entries.map (fun e => FvapiSpec.Store.LogicalRef.entry e.identity) := by
    simp only [toState, chron_eq, List.map_map]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  apply rooted_of_spec (r := LogicalRef.entry x.identity)
  apply valid.2.2.1.2.2.1.subset
  simp only [FvapiSpec.Store.logicalRefs, List.mem_append, toLogicalRef, here, true_or]

theorem admission_rooted {s : State} (valid : (toState s).Valid)
    {a : EntryId × Fvapi.Json.Value} (ha : a ∈ s.admissions.toList) :
    ∃ e ∈ s.authority.toList, LogicalRef.admission a.1 ∈ e.roots := by
  have here : FvapiSpec.Store.LogicalRef.admission (toEntryId a.1) ∈
      (toState s).admissions.map (fun r => FvapiSpec.Store.LogicalRef.admission r.1) := by
    simp only [toState, chron_eq, List.map_map]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  apply rooted_of_spec (r := LogicalRef.admission a.1)
  apply valid.2.2.1.2.2.1.subset
  simp only [FvapiSpec.Store.logicalRefs, List.mem_append, toLogicalRef, here, true_or, or_true]

theorem descriptor_rooted {s : State} (valid : (toState s).Valid) {d : AnyRecordRef}
    (hd : d ∈ s.descriptors.toList) :
    ∃ e ∈ s.authority.toList, LogicalRef.descriptor d ∈ e.roots := by
  have here : FvapiSpec.Store.LogicalRef.descriptor (toAnyRecordRef d) ∈
      (toState s).descriptors.map FvapiSpec.Store.LogicalRef.descriptor := by
    simp only [toState, chron_eq, List.map_map]
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  apply rooted_of_spec (r := LogicalRef.descriptor d)
  apply valid.2.2.1.2.2.1.subset
  simp only [FvapiSpec.Store.logicalRefs, List.mem_append, toLogicalRef, here, or_true]

/-! ### The NEW root is fresh -/

/-- A root of the step's one event is no OLD event's root. -/
theorem fresh_root {s p : State} {ev : Event} {logical : LogicalRef}
    (grown : p.authority.toList = s.authority.toList ++ [ev]) (validNext : (toState p).Valid)
    (root : logical ∈ ev.roots) : ∀ e ∈ s.authority.toList, logical ∉ e.roots := by
  intro e he hr
  have nd := roots_nodup validNext
  rw [grown, List.flatMap_append] at nd
  have apart := (List.nodup_append.mp nd).2.2
  exact apart logical (List.mem_flatMap.mpr ⟨e, he, hr⟩) logical
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, root]) rfl

/-! ### Pointwise equality at a NEW root -/

theorem meaningStep_eq {gen : GenOracle} {before p : State} {command : Command}
    {address : AddressMap} {world : World} {count : Row → Nat}
    (shape : StepShape before command p)
    (validBefore : (toState before).Valid) (validNext : (toState p).Valid)
    (counted : ∀ r ∈ p.revisions.drop before.revisions.length, count r = attemptCount r.attempts)
    {logical : LogicalRef}
    (root : logical ∈ (p.authority.drop before.authority.length).flatMap Event.roots)
    (ref : AnyRecordRef) (payload : Fvapi.Json.Value) :
    meaningStep gen before p address world count logical ref payload =
      meaningBy gen p address world logical ref payload := by
  rcases shape with same | ⟨tag, caller, audits, origins, rows, entries, answers, admissions,
    deliveries, descriptors, hp, -⟩
  · subst same
    simp only [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, List.drop_length,
      List.flatMap_nil, List.not_mem_nil] at root
  obtain ⟨hA, -, -, -, -, -, -, -⟩ := extend_step before tag caller audits origins rows entries
    answers admissions deliveries descriptors
  obtain ⟨hE, hO, hR, hAu, hAn, hAd, hD, hDe, -⟩ := extend_lists before tag caller audits
    origins rows entries answers admissions deliveries descriptors
  rw [← hp] at hA hE hO hR hAu hAn hAd hD hDe
  rw [drop_grown hA, List.flatMap_cons, List.flatMap_nil, List.append_nil] at root
  have fresh := fresh_root hA validNext root
  by_cases guard : ref = address logical ∧ world.records ref = some payload
  case neg =>
    cases logical <;> simp only [meaningStep, meaningBy, meaning, eq_false guard,
      not_false_eq_true, ↓reduceIte]
  cases logical with
  | entry identity =>
    simp only [meaningStep, meaningBy, meaning, eq_true guard, not_true_eq_false, ↓reduceIte,
      FvapiProof.Store.Hist.any_eq, hE, drop_grown hE]
    rw [any_old_free]
    (try rfl)
    intro x hx
    have hne : x.identity ≠ identity := fun same => by
      obtain ⟨e, he, hr⟩ := entry_rooted validBefore hx
      exact fresh e he (same ▸ hr)
    exact decide_eq_false fun h => hne h.1
  | origin caller id =>
    simp only [meaningStep, meaningBy, meaning, eq_true guard, not_true_eq_false, ↓reduceIte,
      FvapiProof.Store.Hist.any_eq, hO, drop_grown hO]
    rw [any_old_free]
    (try rfl)
    intro x hx
    refine decide_eq_false fun h => ?_
    obtain ⟨e, he, hr⟩ := origin_rooted validBefore hx
    exact fresh e he (h.1 ▸ h.2.1 ▸ hr)
  | row caller id revision =>
    simp only [meaningStep, meaningBy, eq_true guard, not_true_eq_false, ↓reduceIte,
      FvapiProof.Store.Hist.any_eq, hR, drop_grown hR]
    rw [any_old_free]
    · refine congrArg (Decidable.decide _ && ·) (any_congr_mem fun x hx => ?_)
      rw [counted x (by rw [drop_grown hR]; exact hx)]
      rfl
    · intro x hx
      have hne : ¬ (x.caller = caller ∧ x.id = id ∧ x.revision = revision) := fun h => by
        obtain ⟨e, he, hr⟩ := row_rooted validBefore hx
        exact fresh e he (h.1 ▸ h.2.1 ▸ h.2.2 ▸ hr)
      have off : Decidable.decide (x.caller = caller ∧ x.id = id ∧ x.revision = revision ∧
          payload = rowValue address (field payload "attempts") x) = false :=
        decide_eq_false fun h => hne ⟨h.1, h.2.1, h.2.2.1⟩
      simp only [off, Bool.false_and]
  | audit ordinal =>
    simp only [meaningStep, meaningBy, meaning, eq_true guard, not_true_eq_false, ↓reduceIte,
      FvapiProof.Store.Hist.any_eq, hAu, drop_grown hAu]
    rw [any_old_free]
    (try rfl)
    intro x hx
    have hne : x.ordinal ≠ ordinal := fun same => by
      obtain ⟨e, he, hr⟩ := audit_rooted validBefore hx
      exact fresh e he (same ▸ hr)
    have off : Decidable.decide (x.ordinal = ordinal) = false := decide_eq_false hne
    simp only [off, Bool.false_and]
  | answer caller id =>
    simp only [meaningStep, meaningBy, meaning, eq_true guard, not_true_eq_false, ↓reduceIte,
      FvapiProof.Store.Hist.any_eq, hAn, drop_grown hAn]
    rw [any_old_free]
    (try rfl)
    intro x hx
    refine decide_eq_false fun h => ?_
    obtain ⟨e, he, hr⟩ := answer_rooted validBefore hx
    exact fresh e he (h.1 ▸ h.2.1 ▸ hr)
  | admission identity =>
    simp only [meaningStep, meaningBy, meaning, eq_true guard, not_true_eq_false, ↓reduceIte,
      FvapiProof.Store.Hist.any_eq, hAd, drop_grown hAd]
    rw [any_old_free]
    (try rfl)
    intro x hx
    refine decide_eq_false fun h => ?_
    obtain ⟨e, he, hr⟩ := admission_rooted validBefore hx
    exact fresh e he (h.1 ▸ hr)
  | delivery operation =>
    simp only [meaningStep, meaningBy, meaning, eq_true guard, not_true_eq_false, ↓reduceIte,
      FvapiProof.Store.Hist.any_eq, hD, drop_grown hD]
    rw [any_old_free]
    (try rfl)
    intro x hx
    refine decide_eq_false fun h => ?_
    obtain ⟨e, he, hr⟩ := delivery_rooted validBefore hx
    exact fresh e he (h.1 ▸ hr)
  | descriptor original =>
    have old : original ∉ before.descriptors.toList := fun hold => by
      obtain ⟨e, he, hr⟩ := descriptor_rooted validBefore hold
      exact fresh e he hr
    simp only [meaningStep, meaningBy, meaning, eq_true guard, not_true_eq_false, ↓reduceIte,
      drop_grown hDe]
    by_cases r : ref = original
    case neg =>
      simp only [r, false_and, decide_false, Bool.false_and]
    subst r
    have held : ref ∈ p.descriptors ↔ ref ∈ descriptors := by
      rw [FvapiProof.Store.Hist.mem_iff, hDe, List.mem_append]
      exact ⟨fun h => h.resolve_left old, Or.inr⟩
    simp only [held, true_and]

theorem logicalMeaningStep_eq {gen : GenOracle} {before p : State} {command : Command}
    {address : AddressMap} {world : World} {count : Row → Nat}
    (shape : StepShape before command p)
    (validBefore : (toState before).Valid) (validNext : (toState p).Valid)
    (counted : ∀ r ∈ p.revisions.drop before.revisions.length, count r = attemptCount r.attempts) :
    ((p.authority.drop before.authority.length).flatMap Event.roots).all
        (logicalMeaningStep gen before p address world count) =
      ((p.authority.drop before.authority.length).flatMap Event.roots).all
        (logicalMeaningBy gen p address world) := by
  apply all_congr_mem
  intro logical root
  dsimp only [logicalMeaningStep, logicalMeaningBy]
  cases world.records (address logical) with
  | none => rfl
  | some payload => exact meaningStep_eq shape validBefore validNext counted root _ _

/-- The SW-A6 checker = the K7 step checker on a typed step whose NEW rows have an exact `count`
(the same visit + every other conjunct). -/
theorem constructionValidA6K_eq {gen : GenOracle} {count : Row → Nat} {hash : Hash}
    {input : CheckedInput} {p : State} {cache : ReadCache}
    (shape : StepShape input.before input.command p)
    (validBefore : (toState input.before).Valid) (validNext : (toState p).Valid)
    (counted : ∀ r ∈ p.revisions.drop input.before.revisions.length,
      count r = attemptCount r.attempts) :
    constructionValidA6K gen count hash input p cache =
      constructionValidStepK gen hash input p cache := by
  unfold constructionValidA6K constructionValidStepK
  dsimp only
  split
  · rfl
  · rw [logicalMeaningStep_eq shape validBefore validNext counted]

/-! ### A typed step appends at most one row (`propose`'s arms) -/

theorem self_rows (s : State) : (s.revisions.drop s.revisions.length).length ≤ 1 := by
  simp [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq]

theorem propose_rows {s : State} {c : Command} {facts : Facts} {ids : Selection}
    {next : State} {r : Result} (ok : Fvapi.Store.propose s c facts ids = .ok (next, r)) :
    (next.revisions.drop s.revisions.length).length ≤ 1 := by
  obtain ⟨rows, grown, effect⟩ := FvapiProof.Store.A4Overflow.propose_rows ok
  have dropped : next.revisions.drop s.revisions.length = rows := by
    rw [grown, FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.append_eq,
      FvapiProof.Store.Hist.toList_pushMany, FvapiProof.Store.Hist.length_eq, List.drop_left]
  rw [dropped]
  rcases effect with rfl | ⟨row, rfl, -⟩ <;> simp

theorem typedProposal_rows (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    ((Fvapi.Store.typedProposal policy state command facts).1.revisions.drop
      state.revisions.length).length ≤ 1 := by
  simp only [Fvapi.Store.typedProposal, Id.run]
  repeat' split
  all_goals first
    | exact self_rows state
    | exact propose_rows ‹Fvapi.Store.propose _ _ _ _ = Except.ok _›

open FvapiSpec.StoreModel in
theorem demandLeaf_rows (implementation : Fvapi.Store.OwnerPolicy) {state : State}
    {command : Command} {now : Nat} {ids : List Entropy} (hids : Facts.Valid ⟨now, ids⟩)
    {v : State × Except Error Result × List Entropy}
    (leaf : FvapiProof.Store.N6Loop.Leaf
      (Fvapi.Store.proposalDemand implementation state command ⟨now, ids⟩) v)
    (ok : v.2.1.isOk = true) : (v.1.revisions.drop state.revisions.length).length ≤ 1 := by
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
  exact typedProposal_rows implementation state command _

/-! ### The row encoder's count at the tentative overlay -/

/-- The one NEW row of a step is its key's current revision. -/
theorem latest_new {before p : State} {command : Command} (shape : StepShape before command p)
    (one : (p.revisions.drop before.revisions.length).length ≤ 1) {r : Row}
    (hr : r ∈ p.revisions.drop before.revisions.length) : latestRow p r.caller r.id = some r := by
  rcases shape with same | ⟨tag, caller, audits, origins, rows, entries, answers, admissions,
    deliveries, descriptors, hp, -⟩
  · subst same
    simp only [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, List.drop_length,
      List.not_mem_nil] at hr
  subst hp
  rw [FvapiProof.Store.A7Build.extend_rows] at hr one
  match rows, hr, one with
  | [x], hx, _ =>
    rw [List.mem_singleton] at hx
    subst hx
    simp [FvapiProof.Store.TierB.latestRow_listMeaning, extend]
  | _ :: _ :: _, _, h => simp only [List.length_cons] at h; omega

open FvapiSpec.StoreModel in
/-- At the exact overlay of a valid typed step's proposal: SW-A7's count = `attemptCount` on every
NEW row. -/
theorem counted_overlay {root : SealedRoot} {base state p : State} {command : Command}
    (factsExact : FvapiProof.Store.A7Facts.FactsExact root.points.facts base)
    (grown : base.revisions.toList <+: p.revisions.toList) (validNext : (toState p).Valid)
    (shape : StepShape state command p)
    (one : (p.revisions.drop state.revisions.length).length ≤ 1) :
    ∀ r ∈ p.revisions.drop state.revisions.length,
      (FvapiProof.Store.A3Agrees.overlayOf root base p).points.facts.countAfter r =
        attemptCount r.attempts := by
  intro r hr
  have facts := FvapiProof.Store.A7Facts.factsExact_extend factsExact grown validNext
  exact FvapiProof.Store.A7Build.countAfter_eq facts
    (Or.inr ⟨r, latest_new shape one hr, List.prefix_refl _⟩)

open FvapiSpec.StoreModel in
/-- The shipped checker at the exact overlay of a valid typed step's proposal (its state valid,
growing from `base`) = the K7 step checker over the root's committed indexes. -/
theorem constructionValidA6_eq {root : SealedRoot} {base state p : State} (gens : GenIndex)
    (rowExact : FvapiProof.Store.N6Index.RowExact root.rows base)
    (positions : FvapiProof.Store.A3Positions.PositionsExact root.positions base)
    (factsExact : FvapiProof.Store.A7Facts.FactsExact root.points.facts base)
    (grown : base.revisions.toList <+: p.revisions.toList)
    (validState : (toState state).Valid) (validNext : (toState p).Valid)
    {command : Command} (shape : StepShape state command p)
    (one : (p.revisions.drop state.revisions.length).length ≤ 1)
    (hash : Hash) (facts : Facts) (data : CandidateData) (cache : ReadCache) :
    constructionValidA6 gens base (FvapiProof.Store.A3Agrees.overlayOf root base p) hash
        ⟨state, command, facts, data.address, data.observe⟩ p cache =
      constructionValidStep gens root.rows base hash
        ⟨state, command, facts, data.address, data.observe⟩ p cache := by
  unfold constructionValidA6
  rw [constructionValidA6K_eq shape validState validNext
    (counted_overlay factsExact grown validNext shape one)]
  exact FvapiProof.Store.A3Agrees.constructionValidA3_eq gens rowExact positions grown hash _ cache

end FvapiProof.Store.A6Meaning
