import FvapiProof.Store.Model.Authority

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

attribute [local cbv_eval] String.splitOnAux.eq_1

namespace FvapiProof.Store.Model.AdmissionAuthority

open FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

private def zeros (count : Nat) : String := String.ofList (List.replicate count '0')
private def rawBlob (bytes : Nat) : Value := .obj [
  ("bytes", .int bytes), ("sha256", .str (zeros 64))]
private def rawRecord (kind : String) : Value := .obj [
  ("bytes", .int 1), ("kind", .str kind), ("sha256", .str (zeros 64))]
private def identity (id : String) : Value := .obj [("id", .str id), ("revision", .int 1)]
private def subject : Value := .obj [("name", .str "subject")]
private def targets : Value := .arr [.obj [
  ("declaration", .str "X"), ("module", .str "M"), ("spec_id", .str "s"),
  ("statement_digest", .str ("d:" ++ zeros 64))]]
private def entryPayload (id : String) : Value := .obj [
  ("admission", rawRecord "admission-receipt"), ("admitted_ms", .int 0),
  ("archive", rawBlob 1), ("caller_id", .str "founder"), ("claim", .str "claim"),
  ("entry_kind", .str "theorem"), ("id", .str id), ("licence_spdx", .str "Apache-2.0"),
  ("revision", .int 1), ("subject", subject), ("targets", targets),
  ("terms", .str "provisional: internal evaluation only"), ("title", .str "Title"),
  ("toolchain", .str "lean"), ("unpacked_bytes", .int 1)]
private def receiptFor (id : String) : Value := .obj [
  ("at_ms", .int 0), ("binding", .obj [("archive", rawBlob 1), ("subject", subject),
    ("targets", targets), ("unpacked_bytes", .int 1)]), ("caller_id", .str "founder"),
  ("challenge", rawRecord "challenge"), ("entry", identity id),
  ("evidence", .obj [("blocks", .int 1), ("count", .int 1), ("level", .int 0),
    ("root", rawRecord "history-node")]), ("profile", rawRecord "verification-profile")]
private def content : Value := .obj [
  ("body", rawBlob 0), ("body_mode", .str "json"), ("caller_id", .str "founder"),
  ("captures", rawBlob 0), ("query", rawBlob 0), ("route", .str "admit")]
private def nativeContext : Fvapi.Store.Context :=
  ⟨⟨"founder", "founder", "key", ⟨⟨zeros 64⟩, 0⟩, ⟨⟨zeros 64⟩, 0⟩⟩, 0, content⟩
private def context : Context := toContext nativeContext
private def challenge : AnyRecordRef := ⟨.challenge, ⟨zeros 64⟩, 1⟩
private def entryA : Entry := ⟨⟨"a", 1⟩, entryPayload "a"⟩
private def entryB : Entry := ⟨⟨"b", 1⟩, entryPayload "b"⟩

private theorem entryAValid : PayloadAdmissible .entryRevision (entryPayload "a") := by
  exact (FvapiProof.Store.Formats.payload_admissible Fvapi.Store.Kind.entryRevision _).mp
    (by
      cbv
      simp_all
      all_goals cbv
      all_goals simp_all
      all_goals repeat' apply And.intro
      all_goals first | exact Int.NonNeg.mk _ | decide)
private theorem entryBValid : PayloadAdmissible .entryRevision (entryPayload "b") := by
  exact (FvapiProof.Store.Formats.payload_admissible Fvapi.Store.Kind.entryRevision _).mp
    (by
      cbv
      simp_all
      all_goals cbv
      all_goals simp_all
      all_goals repeat' apply And.intro
      all_goals first | exact Int.NonNeg.mk _ | decide)
private theorem receiptAValid : PayloadAdmissible .admissionReceipt (receiptFor "a") := by
  exact (FvapiProof.Store.Formats.payload_admissible Fvapi.Store.Kind.admissionReceipt _).mp
    (by
      cbv
      simp_all
      all_goals cbv
      all_goals simp_all
      all_goals repeat' apply And.intro
      all_goals first | exact Int.NonNeg.mk _ | decide)
private theorem receiptBValid : PayloadAdmissible .admissionReceipt (receiptFor "b") := by
  exact (FvapiProof.Store.Formats.payload_admissible Fvapi.Store.Kind.admissionReceipt _).mp
    (by
      cbv
      simp_all
      all_goals cbv
      all_goals simp_all
      all_goals repeat' apply And.intro
      all_goals first | exact Int.NonNeg.mk _ | decide)
private theorem contextValid : context.Valid "admit" :=
  (contextValidExact nativeContext "admit").mp (by decide)
private theorem challengeValid : challenge.Valid := by
  exact (recordValidExact ⟨.challenge, ⟨zeros 64⟩, 1⟩).mp (by decide)
private theorem founderToken : ScalarDenotes .token (.str "founder") :=
  (FvapiProof.Store.Formats.scalar_exact Fvapi.Store.Scalar.token _).mp (by decide)
private theorem entryAIdentity : entryIdValid entryA.identity := by
  exact (entryIdValidExact ⟨"a", 1⟩).mp (by decide)
private theorem entryBIdentity : entryIdValid entryB.identity := by
  exact (entryIdValidExact ⟨"b", 1⟩).mp (by decide)

private theorem entryCaller (id : String) :
    Fvapi.Store.textAt (entryPayload id) "caller_id" = "founder" := rfl
private theorem entryName (id : String) : Fvapi.Store.textAt (entryPayload id) "id" = id := rfl
private theorem entryRevision (id : String) :
    Fvapi.Store.numberAt (entryPayload id) "revision" = 1 := rfl
private theorem receiptCaller (id : String) :
    Fvapi.Store.textAt (receiptFor id) "caller_id" = "founder" := rfl
private theorem receiptEntry (id : String) :
    Fvapi.Store.field (receiptFor id) "entry" = identity id := rfl
private theorem contextCaller : context.actor.caller = "founder" := rfl

private def fixture (admissionId : String) : State := {
  store := zeros 32
  founder := "founder"
  generation := 2
  counters := ⟨2, 1, 0, 0, 1⟩
  entries := [entryA]
  audits := [⟨1, context, "admit", 200, "admitted"⟩]
  admissions := [(⟨admissionId, 1⟩, receiptFor admissionId)]
  descriptors := [challenge]
  authority := [⟨1, 1, "provision", "founder", [.descriptor challenge]⟩,
    ⟨2, 2, "admit", "founder", [.audit 1, .entry entryA.identity,
      .admission ⟨admissionId, 1⟩]⟩] }

private def base : State := fixture "b"
private def aligned : State := fixture "a"

private theorem baseInvalid : ¬ base.Valid := by
  intro valid
  have causal := valid.2.2.2.1
  have rooted := (causal.2.2.2.2.2.1
    ⟨2, 2, "admit", "founder", [.audit 1, .entry entryA.identity, .admission entryB.identity]⟩
    (by simp [base, fixture, entryB]) (entryB.identity, receiptFor "b")
    (by simp [base, fixture, entryB]) (by simp)).2
  simp [entryA, entryB] at rooted

private theorem alignedAuthority : AuthorityExact aligned := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro family member
    change family ∈ [0, 1, 2, 3, 4, 5, 6, 7] at member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro event member
    change event ∈ [_, _] at member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl
    all_goals
      refine ⟨by decide, founderToken, ?_⟩
      simp [logicalFamily]

private theorem alignedValid : aligned.Valid := by
  simp only [State.Valid, alignedAuthority, true_and]
  simp only [OpenMissHistoryUnique, OpenMissUnique]
  simp [CausalBindings, allocatedIds, rowIds, answerIds, currentRows, counterPairs,
    aligned, fixture, entryAValid, receiptAValid, contextValid, challengeValid, founderToken,
    entryA, entryCaller, entryName, entryRevision, receiptCaller, receiptEntry, contextCaller,
    identity, Hex, zeros, lowerHex, maxNumber, AuditAllowed,
    Context.CallerBound]
  repeat' apply And.intro
  all_goals first | exact entryAIdentity | decide

private def candidate : Admission := ⟨context, entryB, 0, receiptFor "b", none, none⟩
private def policy : OwnerPolicy where
  lookup := fun _ _ => False
  check := fun _ _ => False
  workflow := fun _ _ _ => False
  admission := fun _ _ => True
  issuance := fun _ _ _ => False
  semanticFailure := fun _ _ => False
  provision := fun _ _ => False
private theorem policyLaws : policy.Laws := by
  intro state old update impossible
  exact False.elim impossible

private theorem candidateWellFormed : commandWellFormed ⟨0, []⟩ (.admit candidate) := by
  exact ⟨contextValid, entryBIdentity, entryBValid, rfl, rfl, receiptBValid,
    by decide, by simp [candidate], by decide⟩

private theorem candidateStructure (prior : String) :
    commandStructure (fixture prior) ⟨0, []⟩ (.admit candidate) := by
  exact ⟨by decide, rfl, rfl, rfl, by simp [candidate]⟩

private theorem candidateBindings (prior : String) :
    callerBindings (fixture prior) (.admit candidate) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨challenge, by simp [fixture], rfl, rfl, rfl, ?_⟩
  refine ⟨⟨1, 1, "provision", "founder", [.descriptor challenge]⟩,
    by simp [fixture], rfl, by simp [fixture], by simp⟩

private def after (prior : String) : State :=
  extend (fixture prior) "admit" "founder"
    [auditFor (fixture prior) context "admit" 200 "admitted"] [] [] [entryB] []
    [(entryB.identity, receiptFor "b")] [] []

private theorem accepted (prior : String) :
    Apply policy (fixture prior) (.admit candidate) ⟨0, []⟩ (after prior)
      (.ok (.admitted entryB.identity none)) := by
  apply Apply.accepted (ids := ⟨none, none, []⟩)
  · intro error failure
    cases failure with
    | invalid bad =>
      rcases bad with malformed | structural
      · exact malformed candidateWellFormed
      · exact structural (candidateStructure prior)
    | binding bad => exact bad (candidateBindings prior)
    | basis bad => simp [basisInvalid] at bad
    | owner bad => simp [ownerAllowed, policy] at bad
    | entropy bad => cases bad <;> simp_all [needsRow, needsAnswer]
    | collision bad => cases bad <;> simp_all [needsRow, needsAnswer]
    | overflow allocations success overflow =>
      cases success
      rename_i rows joined
      have empty : rows = [] := by simpa [candidate] using joined
      subst rows
      simp [OverflowField, counterPairs, extend, fixture, maxNumber] at overflow
      obtain ⟨number, choices, tooLarge⟩ := overflow
      rcases choices with choice | choice | choice | choice | choice <;>
        obtain ⟨_, rfl⟩ := choice <;> omega
    | missingLookup equal _ _ => cases equal
    | missingCheck equal _ => cases equal
    | missingRow equal _ => cases equal
    | missingAdmissionRow equal row _ => cases equal; simp [candidate] at row
    | rowCAS equal _ _ => cases equal
    | entryCAS equal bad =>
      cases equal
      simp [candidate, latestEntryRevision, fixture, entryA, entryB, maxNumber] at bad
    | admissionRowCAS equal row _ _ => cases equal; simp [candidate] at row
    | duplicateEntry equal _ found =>
      cases equal
      have absent : entryAt (fixture prior) candidate.entry.identity = none := by
        simp [entryAt, fixture, candidate, entryA, entryB]
      rw [absent] at found
      cases found
    | entryExhausted equal exhausted => cases equal; simp [candidate, maxNumber] at exhausted
    | duplicateReceipt equal _ => cases equal
    | intent equal _ _ => cases equal
  · exact Allocations.none rfl rfl
  · exact Success.admit (Or.inl ⟨rfl, rfl⟩)

private theorem afterInvalid : ¬ (after "b").Valid := by
  intro valid
  have distinct := valid.2.2.1.2.1
  simp [after, extend, fixture, entryB] at distinct

/-- The old collision remains reproducible, but fails the repaired prestate domain. -/
theorem admissionCollisionOutsideDomain : policy.Laws ∧ ¬ base.Valid ∧
    Apply policy base (.admit candidate) ⟨0, []⟩ (after "b")
      (.ok (.admitted entryB.identity none)) ∧ ¬ (after "b").Valid :=
  ⟨policyLaws, baseInvalid, accepted "b", afterInvalid⟩

private theorem alignedAfterAuthority : AuthorityExact (after "a") := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro family member
    change family ∈ [0, 1, 2, 3, 4, 5, 6, 7] at member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro event member
    change event ∈ [_, _, _] at member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals
      refine ⟨by decide, founderToken, ?_⟩
      simp [logicalFamily]

private theorem alignedAfterValid : (after "a").Valid := by
  simp only [State.Valid, alignedAfterAuthority, true_and]
  simp only [OpenMissHistoryUnique, OpenMissUnique]
  simp [CausalBindings, allocatedIds, rowIds, answerIds, currentRows, counterPairs,
    after, extend, fixture, entryAValid, entryBValid, receiptAValid, receiptBValid,
    contextValid, challengeValid, founderToken, entryA, entryB, auditFor,
    entryCaller, entryName, entryRevision, receiptCaller, receiptEntry, contextCaller,
    identity, Hex, zeros, lowerHex, maxNumber, AuditAllowed,
    Context.CallerBound]
  repeat' apply And.intro
  all_goals first | exact entryAIdentity | exact entryBIdentity | decide

private def published (prior : String) : State :=
  { after prior with generation := (fixture prior).generation + 1 }

private theorem acceptedBatch (prior : String) :
    Batch policy (fixture prior) [(.admit candidate, ⟨0, []⟩)] (published prior)
      [.ok (.admitted entryB.identity none)] :=
  Batch.publish (Serial.cons (accepted prior) Serial.nil)
    (by simp [fixture, after, extend]) (by simp [fixture, maxNumber])

private theorem publishedInvalid : ¬ (published "b").Valid := by
  intro valid
  have distinct := valid.2.2.1.2.1
  simp [published, after, extend, fixture, entryB] at distinct

theorem batchCollisionOutsideDomain : ¬ CommittedState base ∧
    Batch policy base [(.admit candidate, ⟨0, []⟩)] (published "b")
      [.ok (.admitted entryB.identity none)] ∧ ¬ (published "b").Valid :=
  ⟨fun committed => baseInvalid committed.1, acceptedBatch "b", publishedInvalid⟩

theorem alignedAdmissionPositive : CommittedState aligned ∧
    Apply policy aligned (.admit candidate) ⟨0, []⟩ (after "a")
      (.ok (.admitted entryB.identity none)) ∧ (after "a").Valid ∧
    Batch policy aligned [(.admit candidate, ⟨0, []⟩)] (published "a")
      [.ok (.admitted entryB.identity none)] ∧ CommittedState (published "a") := by
  have publishedValid : (published "a").Valid := validGeneration alignedAfterValid 3 (by decide)
  exact ⟨⟨alignedValid, by decide⟩, accepted "a", alignedAfterValid, acceptedBatch "a",
    publishedValid, by decide⟩

end FvapiProof.Store.Model.AdmissionAuthority
