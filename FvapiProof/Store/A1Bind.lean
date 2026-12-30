import FvapiProof.Store.A6Meaning
import FvapiProof.Store.A3Agrees
import Fvapi.Store.A3Overlay

/-! Store walks SW-A1 (A1b): P17 by key. `entryValue` = C07's literal tuple (its two keys sort as
written), so a payload's `entry` field names at most one identity; with the point sidecars' entry
map exact for a proposal and its identities unique (the proposal's reviewed validity), the keyed
binding `deliveryBindingA1` = the frozen `deliveryBinding` for every payload and World ⇒
`crossRecordA1` / `recordCrossValidA1` = the `…By` ones at both P17 sites ⇒ `constructionValidA1K` =
`constructionValidA6K`; the driver checker `constructionValidA1` at the exact overlay of a valid
typed step = `constructionValidStep` (∘ `A6Meaning.constructionValidA6_eq`), so K7's chain transport
is unchanged. -/
namespace FvapiProof.Store.A1Bind

open Fvapi.Store FvapiProof.Store.A2Points FvapiProof.Store.SectionDelta FvapiProof.Store.K7Step

/-- `entryValue` = C07's literal tuple: the two keys sort as written (`String.reduceLE`). -/
theorem entryValue_obj (e : EntryId) :
    entryValue e = .obj [("id", .str e.id), ("revision", .int e.revision)] := by
  unfold entryValue jsonObject Fvapi.Json.Value.object Fvapi.Json.Value.sortMembers
  rw [List.mergeSort_of_pairwise]
  simp

theorem entryKeyOf?_entryValue (e : EntryId) :
    entryKeyOf? (entryValue e) = some (e.id, e.revision) := by
  rw [entryValue_obj]
  exact FvapiProof.Store.A1Points.entryKeyOf?_eq_some.mpr rfl

/-- One entry instead of the scan: with an exact map and unique identities, a predicate that
requires the entry's tuple to equal `v` holds for some entry ⇔ it holds for the entry `v`'s key
names. -/
theorem any_by_key {points : PointSidecars} {p : State} (exact : PointsExact points p)
    (unique : (p.entries.toList.map Entry.identity).Nodup) (v : Fvapi.Json.Value)
    (P : Entry → Bool) (needs : ∀ e, P e = true → entryValue e.identity = v) :
    ((entryKeyOf? v).bind fun key => points.entries.get? key).any P = p.entries.toList.any P := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  cases hk : entryKeyOf? v with
  | none =>
    simp only [Option.bind_none, Option.any_none, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    intro e _ holds
    have back := entryKeyOf?_entryValue e.identity
    rw [needs e holds, hk] at back
    cases back
  | some key =>
    simp only [Option.bind_some]
    constructor
    · intro found
      rw [exact.entries key, FvapiProof.Store.Hist.find?_eq] at found
      cases hf : p.entries.toList.find? (fun e => e.identity == ⟨key.1, key.2⟩) with
      | none =>
        rw [hf] at found
        cases found
      | some e =>
        rw [hf] at found
        exact ⟨e, List.mem_of_find?_eq_some hf, found⟩
    · rintro ⟨e, member, holds⟩
      have same : entryKeyOf? v = some (e.identity.id, e.identity.revision) := by
        rw [← needs e holds]
        exact entryKeyOf?_entryValue e.identity
      rw [hk] at same
      have keyIs := Option.some.inj same
      subst keyIs
      rw [exact.entryAt e.identity, FvapiProof.Store.K7Step.entryAt_unique unique member]
      exact holds

/-- A valid proposal's P17 binding by key = the frozen scan, for every payload + World. -/
theorem deliveryBindingA1_eq {points : PointSidecars} {p : State} (exact : PointsExact points p)
    (unique : (p.entries.toList.map Entry.identity).Nodup) (world : World)
    (payload : Fvapi.Json.Value) :
    deliveryBindingA1 (fun key => points.entries.get? key) world payload =
      deliveryBinding p world payload := by
  unfold deliveryBindingA1 deliveryBinding
  rw [FvapiProof.Store.Hist.any_eq]
  refine any_by_key exact unique _ _ (fun e holds => ?_)
  simp only [receiptBinds, Bool.and_eq_true, decide_eq_true_eq] at holds
  exact holds.1.1

theorem crossRecordA1_eq {points : PointSidecars} {p : State} (exact : PointsExact points p)
    (unique : (p.entries.toList.map Entry.identity).Nodup) (gen : GenOracle) (hash : Hash)
    (world : World) (kind : Kind) (payload : Fvapi.Json.Value) :
    crossRecordA1 gen (fun key => points.entries.get? key) hash p world kind payload =
      crossRecordBy gen hash p world kind payload := by
  cases kind <;> first
    | rfl
    | simp only [crossRecordA1, crossRecordBy, crossRecord, deliveryBindingA1_eq exact unique]

theorem recordCrossValidA1_eq {points : PointSidecars} {p : State} (exact : PointsExact points p)
    (unique : (p.entries.toList.map Entry.identity).Nodup) (gen : GenOracle) (hash : Hash)
    (world : World) :
    recordCrossValidA1 gen (fun key => points.entries.get? key) hash p world =
      recordCrossValidBy gen hash p world := by
  funext entry
  simp only [recordCrossValidA1, crossRecordA1_eq exact unique]
  rfl

/-- SW-A1's checker = SW-A6's on a proposal its entry map is exact for, with unique identities. -/
theorem constructionValidA1K_eq {gen : GenOracle} {count : Row → Nat} {points : PointSidecars}
    {hash : Hash} {input : CheckedInput} {p : State} {cache : ReadCache}
    (exact : PointsExact points p) (unique : (p.entries.toList.map Entry.identity).Nodup) :
    constructionValidA1K gen count (fun key => points.entries.get? key) hash input p cache =
      constructionValidA6K gen count hash input p cache := by
  unfold constructionValidA1K constructionValidA6K
  dsimp only
  cases h :
      (visitList hash (cacheSourceIdx (cacheIndexOf cache)) [] (candidateRoots input p)).1 with
  | error _ => rfl
  | ok reachable => simp only [crossRecordA1_eq exact unique, recordCrossValidA1_eq exact unique]

open FvapiSpec.StoreModel in
/-- The shipped checker at the exact overlay of a valid typed step's proposal (its state valid,
appending to `base`) = the K7 step checker over the root's committed indexes. -/
theorem constructionValidA1_eq {root : SealedRoot} {base state p : State} (gens : GenIndex)
    (rowExact : FvapiProof.Store.N6Index.RowExact root.rows base)
    (positions : FvapiProof.Store.A3Positions.PositionsExact root.positions base)
    (factsExact : FvapiProof.Store.A7Facts.FactsExact root.points.facts base)
    (pointsExact : PointsExact root.points base) (grown : Appends base p)
    (validState : (toState state).Valid) (validNext : (toState p).Valid)
    {command : Command} (shape : StepShape state command p)
    (one : (p.revisions.drop state.revisions.length).length ≤ 1)
    (hash : Hash) (facts : Facts) (data : CandidateData) (cache : ReadCache) :
    constructionValidA1 gens base (FvapiProof.Store.A3Agrees.overlayOf root base p) hash
        ⟨state, command, facts, data.address, data.observe⟩ p cache =
      constructionValidStep gens root.rows base hash
        ⟨state, command, facts, data.address, data.observe⟩ p cache := by
  have exact : PointsExact (FvapiProof.Store.A3Agrees.overlayOf root base p).points p :=
    pointsExact_extend pointsExact grown.origins grown.answers grown.entries grown.deliveries
  unfold constructionValidA1
  rw [constructionValidA1K_eq exact (FvapiProof.Store.K7Step.entries_nodup validNext)]
  exact FvapiProof.Store.A6Meaning.constructionValidA6_eq gens rowExact positions factsExact
    grown.revisions validState validNext shape one hash facts data cache

#print axioms constructionValidA1_eq

end FvapiProof.Store.A1Bind
