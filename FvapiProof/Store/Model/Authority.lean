import FvapiProof.Store.Model.Batch
import FvapiProof.Store.Model.GuardBridge

namespace FvapiProof.Store.Model.Authority

open FvapiSpec.Store Fvapi.Json

private def zeros (count : Nat) : String := String.ofList (List.replicate count '0')

private def blob : Value := .obj [("bytes", .int 0), ("sha256", .str (zeros 64))]

private def record (kind : String) : Value := .obj [
  ("bytes", .int 1), ("kind", .str kind), ("sha256", .str (zeros 64))]

private def receipt (time : Nat) : Value := .obj [
  ("at_ms", .int time), ("caller_id", .str "founder"), ("credential_id", .str "key"),
  ("entry", .obj [("id", .str "x"), ("revision", .int 1)]),
  ("event", .str "reference_issued"), ("offered", .arr [blob]), ("policy", blob),
  ("principal", .str "founder"), ("profile", record "verification-profile"),
  ("request", record "request-record"), ("scope", blob),
  ("terms", .str "provisional: internal evaluation only")]

private theorem receipt0Valid : PayloadAdmissible .deliveryReceipt (receipt 0) := by
  apply (FvapiProof.Store.Formats.payload_admissible Fvapi.Store.Kind.deliveryReceipt _).mp
  decide

private theorem receipt1Valid : PayloadAdmissible .deliveryReceipt (receipt 1) := by
  apply (FvapiProof.Store.Formats.payload_admissible Fvapi.Store.Kind.deliveryReceipt _).mp
  decide

private theorem receiptCaller (time : Nat) :
    Fvapi.Store.textAt (receipt time) "caller_id" = "founder" := rfl

private theorem founderToken : ScalarDenotes .token (.str "founder") := by
  exact (FvapiProof.Store.Formats.scalar_exact Fvapi.Store.Scalar.token (.str "founder")).mp
    (by decide)

private theorem receiptsDifferent : receipt 0 ≠ receipt 1 := by decide

/-- Outside State.Valid: C07's retained tuple exists; operation1 still roots delivery2. -/
private def base : State := {
  store := zeros 32
  founder := "founder"
  generation := 1
  counters := ⟨1, 0, 0, 0, 0⟩
  entries := [⟨⟨"x", 1⟩, .null⟩]
  deliveries := [(2, receipt 0)]
  authority := [⟨1, 1, "issue-reference", "founder", [.delivery 2]⟩] }

private def policy : OwnerPolicy where
  lookup := fun _ _ => False
  check := fun _ _ => False
  workflow := fun _ _ _ => False
  admission := fun _ _ => False
  issuance := fun _ _ _ => True
  semanticFailure := fun _ _ => False
  provision := fun _ _ => False

private theorem policyLaws : policy.Laws := by
  intro state old update impossible
  exact False.elim impossible

private theorem baseInvalid : ¬ base.Valid := by
  rintro ⟨_, _, _, causal, _⟩
  have bound := causal.2.2.2.2.2.2
    ⟨1, 1, "issue-reference", "founder", [.delivery 2]⟩ (by simp [base])
    (2, receipt 0) (by simp [base]) (by simp)
  have mismatch : (2 : Nat) = 1 := bound.1
  omega

private def after : State :=
  extend base "issue-reference" "founder" [] [] [] [] [] [] [receipt 1] []

private theorem accepted : Apply policy base (.issue "founder" (receipt 1)) ⟨0, []⟩ after
    (.ok .issued) := by
  apply Apply.accepted (ids := ⟨none, none, []⟩)
  · intro error failure
    cases failure with
    | invalid bad =>
      simp [commandWellFormed, commandStructure, receipt1Valid, receiptCaller, founderToken] at bad
    | binding bad =>
      exact False.elim (bad ⟨⟨⟨⟨"x", 1⟩, .null⟩, by simp [base], rfl⟩,
        fun two => absurd two (by decide)⟩)
    | basis bad => simp [basisInvalid] at bad
    | owner bad => simp [ownerAllowed, policy] at bad
    | entropy bad => cases bad <;> simp_all [needsRow, needsAnswer]
    | collision bad => cases bad <;> simp_all [needsRow, needsAnswer]
    | overflow allocations success overflow =>
      cases success
      simp [OverflowField, counterPairs, extend, base, maxNumber] at overflow
      obtain ⟨number, choices, tooLarge⟩ := overflow
      rcases choices with choice | choice | choice | choice | choice <;>
        obtain ⟨_, rfl⟩ := choice <;> omega
    | missingLookup equal _ _ => cases equal
    | missingCheck equal _ => cases equal
    | missingRow equal _ => cases equal
    | missingAdmissionRow equal _ _ => cases equal
    | rowCAS equal _ _ => cases equal
    | entryCAS equal _ => cases equal
    | admissionRowCAS equal _ _ _ => cases equal
    | duplicateEntry equal _ _ => cases equal
    | entryExhausted equal _ => cases equal
    | duplicateReceipt equal member =>
      cases equal
      simp [base, receiptsDifferent.symm] at member
    | intent equal _ _ => cases equal
  · exact Allocations.none rfl rfl
  · exact Success.issue

private theorem afterInvalid : ¬ after.Valid := by
  intro valid
  have distinct := valid.2.2.1.2.1
  simp [after, extend, base] at distinct

/-- The collision reproducer fails the repaired private-handle domain before a transition. -/
theorem deliveryCollisionOutsideDomain : policy.Laws ∧
    ¬ base.Valid ∧ Apply policy base (.issue "founder" (receipt 1)) ⟨0, []⟩ after (.ok .issued) ∧
      ¬ after.Valid := ⟨policyLaws, baseInvalid, accepted, afterInvalid⟩

private theorem baseNotCommitted : ¬ CommittedState base := fun committed => baseInvalid committed.1

private def published : State := { after with generation := 2 }

private theorem acceptedBatch : Batch policy base [(.issue "founder" (receipt 1), ⟨0, []⟩)]
    published [.ok .issued] := by
  exact Batch.publish (Serial.cons accepted Serial.nil) (by decide) (by decide)

private theorem publishedInvalid : ¬ published.Valid := by
  intro valid
  have distinct := valid.2.2.1.2.1
  simp [published, after, extend, base] at distinct

theorem batchCollisionOutsideDomain : ¬ CommittedState base ∧
    Batch policy base [(.issue "founder" (receipt 1), ⟨0, []⟩)] published [.ok .issued] ∧
      ¬ published.Valid := ⟨baseNotCommitted, acceptedBatch, publishedInvalid⟩

private def aligned : State := { base with
  entries := []
  deliveries := [(1, receipt 0)]
  authority := [⟨1, 1, "issue-reference", "founder", [.delivery 1]⟩] }

private def alignedAfter : State :=
  extend aligned "issue-reference" "founder" [] [] [] [] [] [] [receipt 1] []

private theorem alignedValid : aligned.Valid := by
  simp [State.Valid, OpenMissHistoryUnique, OpenMissUnique, AuthorityExact, CausalBindings,
    logicalRefs, allocatedIds, rowIds, answerIds,
    currentRows, counterPairs, aligned, base, receipt0Valid, receiptCaller, founderToken,
    Event.Valid,
    logicalFamily, Hex, zeros, lowerHex, maxNumber]
  decide

private theorem alignedAfterValid : alignedAfter.Valid := by
  simp [State.Valid, OpenMissHistoryUnique, OpenMissUnique, AuthorityExact, CausalBindings,
    logicalRefs, allocatedIds, rowIds, answerIds,
    currentRows, counterPairs, alignedAfter, extend, aligned, base, receipt0Valid, receipt1Valid,
    receiptCaller, founderToken, Event.Valid, logicalFamily, Hex, zeros, lowerHex, maxNumber]
  decide

theorem alignedDeliveryPositive : aligned.Valid ∧
    Success aligned ⟨0, []⟩ ⟨none, none, []⟩ (.issue "founder" (receipt 1)) alignedAfter .issued ∧
      alignedAfter.Valid := ⟨alignedValid, Success.issue, alignedAfterValid⟩

theorem genesisValid (store founder : String) (valid : Hex 32 store)
    (founderValid : ScalarDenotes .token (.str founder)) :
    ({ store, generation := 0, counters := {}, founder } : State).Valid := by
  simp [State.Valid, OpenMissHistoryUnique, OpenMissUnique, AuthorityExact, CausalBindings,
    logicalRefs, allocatedIds, rowIds, answerIds,
    currentRows, counterPairs, valid, founderValid, maxNumber]

theorem authorityOperationBound {state : State} {event : Event}
    (authority : AuthorityExact state) (member : event ∈ state.authority) :
    event.operation ≤ state.counters.operation := by
  rcases authority with ⟨ordinals, _, _, _, _, count, _⟩
  have ordinal : event.operation ∈ state.authority.map Event.operation :=
    List.mem_map.mpr ⟨event, member, rfl⟩
  rw [ordinals] at ordinal
  rcases List.mem_range'.mp ordinal with ⟨index, bound, equal⟩
  omega

theorem deliveryOperationBound {state : State} {receipt : Nat × Value}
    (valid : state.Valid) (member : receipt ∈ state.deliveries) :
    receipt.1 ≤ state.counters.operation := by
  rcases valid with ⟨_, _, authority, causal, _⟩
  have delivery : LogicalRef.delivery receipt.1 ∈ state.deliveries.map
      (fun item => LogicalRef.delivery item.1) := List.mem_map.mpr ⟨receipt, member, rfl⟩
  have logical : LogicalRef.delivery receipt.1 ∈ logicalRefs state := by
    simp only [logicalRefs, List.mem_append]
    grind
  have selected := authority.2.2.1.subset logical
  rcases List.mem_flatMap.mp selected with ⟨event, eventMember, rooted⟩
  have same := (causal.2.2.2.2.2.2 event eventMember receipt member rooted).1
  rw [same]
  exact authorityOperationBound authority eventMember

theorem freshDeliveryOperation {state : State} {receipt : Nat × Value}
    (valid : state.Valid) (member : receipt ∈ state.deliveries) :
    receipt.1 ≠ state.counters.operation + 1 := by
  have bound := deliveryOperationBound valid member
  omega

theorem deliveryRootFresh {state : State} (valid : state.Valid) :
    LogicalRef.delivery (state.counters.operation + 1) ∉ state.authority.flatMap Event.roots := by
  intro selected
  have logical := valid.2.2.1.2.2.1.symm.subset selected
  have fresh : ∀ receipt ∈ state.deliveries, receipt.1 ≠ state.counters.operation + 1 := by
    intro receipt member
    exact freshDeliveryOperation valid member
  simp only [logicalRefs, List.mem_append, List.mem_map] at logical
  grind

theorem admissionHasEntry {state : State} {receipt : EntryId × Value}
    (valid : state.Valid) (member : receipt ∈ state.admissions) :
    ∃ entry ∈ state.entries, entry.identity = receipt.1 := by
  have authority := valid.2.2.1
  have admission : LogicalRef.admission receipt.1 ∈
      state.admissions.map (fun item => LogicalRef.admission item.1) :=
    List.mem_map.mpr ⟨receipt, member, rfl⟩
  have logical : LogicalRef.admission receipt.1 ∈ logicalRefs state := by
    simp only [logicalRefs, List.mem_append]
    grind
  have selected := authority.2.2.1.subset logical
  rcases List.mem_flatMap.mp selected with ⟨event, eventMember, rooted⟩
  have paired := (valid.2.2.2.1.2.2.2.2.2.1 event eventMember receipt member rooted).2
  have entryLogical := authority.2.2.1.symm.subset
    (List.mem_flatMap.mpr ⟨event, eventMember, paired⟩)
  simp only [logicalRefs, List.mem_append, List.mem_map] at entryLogical
  grind

theorem freshAdmissionIdentity {state : State} {identity : EntryId}
    (valid : state.Valid) (absent : entryAt state identity = none)
    {receipt : EntryId × Value} (member : receipt ∈ state.admissions) : receipt.1 ≠ identity := by
  have noEntry : ∀ entry ∈ state.entries, entry.identity ≠ identity := by
    simpa only [entryAt, List.find?_eq_none, beq_iff_eq] using absent
  intro equal
  obtain ⟨entry, entryMember, same⟩ := admissionHasEntry valid member
  exact noEntry entry entryMember (same.trans equal)

theorem admissionRootFresh {state : State} {identity : EntryId}
    (valid : state.Valid) (absent : entryAt state identity = none) :
    LogicalRef.admission identity ∉ state.authority.flatMap Event.roots := by
  intro selected
  have logical := valid.2.2.1.2.2.1.symm.subset selected
  have fresh : ∀ receipt ∈ state.admissions, receipt.1 ≠ identity := by
    intro receipt member
    exact freshAdmissionIdentity valid absent member
  simp only [logicalRefs, List.mem_append, List.mem_map] at logical
  grind

end FvapiProof.Store.Model.Authority
