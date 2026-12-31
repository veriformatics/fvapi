import FvapiProof.Check.Look
import FvapiProof.Serve.Context

/-! What a check puts on record (contract `docs/contracts/U10-check.md` F1): its commands have their
form + stand for what the reviewed text says of them, over the root that they are made for. -/
namespace FvapiProof.Check

open Fvapi.Check
open Fvapi.Json (Value)
open Fvapi.Store (SealedRoot)
open FvapiSpec.Check FvapiSpec.Store FvapiSpec.StoreServe
open FvapiSpec.Store.Formats (Convert.hash Convert.kind HashShape)
open FvapiSpec.StoreModel (toBytes toEntry toEntryId toState)
open FvapiProof.Lookup (at_name entry_back)
open FvapiProof.Lookup.Forms (object_denotes with_field without_field)
open FvapiProof.Lookup.Record (Based basis_denotes number_denotes entry_denotes ref_denotes)

variable {hash : Fvapi.Store.Hash} {ask : Ask} {state : Fvapi.Store.State}

theorem text_is (value : Value) : Fvapi.Json.print value = text value := by
  refine ByteArray.ext (Array.toList_inj.mp ?_)
  exact FvapiProof.Json.print_exact value

theorem proper_context (shape : HashShape hash) (proper : Proper hash ask) :
    Denotes contextSchema ask.context ∧ FvapiSpec.Json.Valid ask.context := by
  obtain ⟨_, _, _, _, fine, time, few, small, record⟩ := proper.record
  exact Serve.records_proper shape fine Serve.named_check Serve.named_bytes few small
    (Nat.le_trans proper.input (by decide)) time record

/-! ## A refusal -/

/-- What a root can lack. -/
def Lacks (why : Fvapi.Wire.Failure) : Prop :=
  why = .missingEntry ∨ why = .noChecker ∨ why = .checkerBindingMismatch

theorem meets_lacks {state : State} {why : Fvapi.Wire.Failure}
    (meets : Meets state ask (.error why)) : Lacks why := by
  cases meets with
  | noEntry => exact .inl rfl
  | noChecker => exact .inr (.inl rfl)
  | noRevision | otherChecker => exact .inr (.inr rfl)

/-- A refusal's command, member by member. -/
def refusalCommand (ask : Ask) (why : Fvapi.Wire.Failure) (state : Fvapi.Store.State) : Value :=
  .object [("type", .str "semantic-failure"), ("context", ask.context), ("route", .str "check"),
    ("status", .int (FvapiSpec.Check.refusal why).1),
    ("outcome", .str (FvapiSpec.Check.refusal why).2),
    ("basis", .object [("store_id", .str state.store), ("generation", .int state.generation),
      ("operation", .int state.counters.operation),
      ("catalog_revision", .int state.counters.catalog),
      ("decision_operation", .int state.counters.operation)])]

theorem refusal_is {why : Fvapi.Wire.Failure} (lacks : Lacks why) :
    Fvapi.Check.refusal ask why state = refusalCommand ask why state := by
  rcases lacks with rfl | rfl | rfl <;> rfl

/-- What is told with it. -/
theorem refusal_told {why : Fvapi.Wire.Failure} (lacks : Lacks why) : ∃ detail : String,
    detail.utf8ByteSize ≤ 4096 ∧
    Fvapi.Serve.refusal .check why = ((FvapiSpec.Check.refusal why).1,
      .obj [("detail", .str detail), ("error", .str (FvapiSpec.Check.refusal why).2)]) := by
  rcases lacks with rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩

theorem refusal_type {why : Fvapi.Wire.Failure} :
    textAt (refusalCommand ask why state) "type" = "semantic-failure" := by
  simp only [textAt, refusalCommand, at_name]
  rfl

theorem refusal_stands (context : Denotes contextSchema ask.context) (based : Based state)
    {why : Fvapi.Wire.Failure} (lacks : Lacks why) :
    Stands hash ask (toState state) (Fvapi.Check.refusal ask why state) none fun content =>
      .semanticFailure (refused ask (toState state) why content) := by
  rw [refusal_is lacks]
  have basis : Denotes basisSchema (.object [("store_id", .str state.store),
      ("generation", .int state.generation), ("operation", .int state.counters.operation),
      ("catalog_revision", .int state.counters.catalog),
      ("decision_operation", .int state.counters.operation)]) :=
    object_denotes ["store_id", "generation", "operation", "catalog_revision",
        "decision_operation"]
      ["store_id", "generation", "operation", "decision_operation", "catalog_revision"] rfl rfl
      (by decide) (by decide) <|
      with_field ((at_name _ _).trans rfl) based.store <|
      with_field ((at_name _ _).trans rfl) (number_denotes based.generation) <|
      with_field ((at_name _ _).trans rfl) (number_denotes based.operation) <|
      with_field ((at_name _ _).trans rfl) (number_denotes based.operation) <|
      with_field ((at_name _ _).trans rfl) (number_denotes based.catalog) trivial
  refine ⟨⟨_, by rw [commandSchema, refusal_type]; rfl, ?_⟩,
    fun load address content loaded _ => ?_⟩
  · let names := ["type", "context", "route", "status", "outcome", "basis"]
    exact object_denotes names names rfl rfl (by decide) (by decide) <|
      with_field ((at_name _ _).trans rfl)
        (show "semantic-failure" = "semantic-failure" from rfl) <|
      with_field ((at_name _ _).trans rfl) context <|
      with_field ((at_name _ _).trans rfl) (Lookup.Record.route_named (by decide)) <|
      with_field ((at_name _ _).trans rfl) (number_denotes (by
        rcases lacks with rfl | rfl | rfl <;> decide)) <|
      with_field ((at_name _ _).trans rfl) (Lookup.Record.outcome_named (by
        rcases lacks with rfl | rfl | rfl <;> decide)) <|
      with_field ((at_name _ _).trans rfl) basis trivial
  · have at_ {name : String} {value : Value} (is : _ = some value) :
        member (refusalCommand ask why state) name = some value := (at_name _ _).trans is
    have basis_ : basisAt (toState state) (refusalCommand ask why state) = own (toState state) := by
      unfold basisAt
      rw [at_ rfl]
      simp only [textAt, numberAt, at_name]
      rfl
    have context_ : field (refusalCommand ask why state) "context" = ask.context := by
      rw [field, at_ rfl]
      rfl
    unfold commandAt
    rw [refusal_type]
    simp only [contextAt, context_, loaded, basis_, textAt, numberAt,
      at_ (name := "route") rfl, at_ (name := "status") rfl, at_ (name := "outcome") rfl]
    rfl

/-! ## An answer -/

/-- How a verdict is known, as it goes on record. -/
def proven (hash : Fvapi.Store.Hash) : Known → Value
  | .certificate sha256 => .object [("status", .str "kernel_certificate"),
      ("certificate", FvapiSpec.Serve.blob hash (named sha256))]
  | .compiled => .object [("status", .str "compiled_evaluation")]
  | .failed => .object [("status", .str "failed")]

/-- An answer's command, but for the root + the receipt. -/
def heard (hash : Fvapi.Store.Hash) (ask : Ask) (entry : Entry) (made : Made) :
    List (String × Value) := [
  ("type", .str "check-answer"), ("context", ask.context),
  ("entry", entryValue entry.identity), ("spec_id", .str ask.spec),
  ("input", FvapiSpec.Serve.blob hash ask.input),
  ("output", .object [("format", .str "fvapi.check-output.v1"), ("version", .int 1),
    ("blob", FvapiSpec.Serve.blob hash (text made.output))]),
  ("verdict", .str (FvapiSpec.Client.word made.verdict)),
  ("coverage", field (checker entry) "coverage"), ("verification", proven hash made.known)]

/-- An answer's command, member by member. -/
def answerCommand (hash : Fvapi.Store.Hash) (ask : Ask) (entry : Entry) (made : Made)
    (issuance : Value) (state : Fvapi.Store.State) : Value :=
  .object (heard hash ask entry made ++ [("issuance", issuance),
    ("basis", .object [("store_id", .str state.store), ("generation", .int state.generation),
      ("operation", .int state.counters.operation),
      ("catalog_revision", .int state.counters.catalog)]),
    ("expected_catalog_revision", .int state.counters.catalog)])

theorem draft_eq {root : SealedRoot} {entry : Fvapi.Store.Entry} {made : Made} :
    Fvapi.Check.draft hash root ask entry made = (do
      let receipt ← Fvapi.Lookup.receipt hash root entry
        (.object (heard hash ask (toEntry entry) made))
        ((certificate made.known).map (FvapiSpec.Serve.blob hash))
      return {
        sources := ask.sources ++ .blob (text made.output) ::
          (certificate made.known).map .blob ++ [.record .deliveryReceipt receipt]
        members := heard hash ask (toEntry entry) made ++ [("issuance",
          refValue ⟨.deliveryReceipt, ⟨(hash receipt).hex⟩, receipt.size⟩)] }) := by
  obtain ⟨verdict, output, known⟩ := made
  unfold Fvapi.Check.draft
  simp only [text_is, ← FvapiProof.Store.Formats.field_equal, certificateRecord]
  cases known <;> cases verdict <;> rfl

theorem draft_is {root : SealedRoot} {entry : Fvapi.Store.Entry} {made : Made} {draft : Draft}
    (ran : Fvapi.Check.draft hash root ask entry made = .ok draft) : ∃ receipt,
    Fvapi.Lookup.receipt hash root entry (.object (heard hash ask (toEntry entry) made))
      ((certificate made.known).map (FvapiSpec.Serve.blob hash)) = .ok receipt ∧
    draft.sources = ask.sources ++ .blob (text made.output) ::
      (certificate made.known).map .blob ++ [.record .deliveryReceipt receipt] ∧
    ∀ state, draft.over state = answerCommand hash ask (toEntry entry) made
      (refValue ⟨.deliveryReceipt, ⟨(hash receipt).hex⟩, receipt.size⟩) state := by
  rw [draft_eq] at ran
  obtain ⟨receipt, wrote, is⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  cases is
  exact ⟨receipt, wrote, rfl, fun _ => rfl⟩

/-- The word for what came of it, as the request's record has it. -/
def outcomeOf (made : Made) : String :=
  if made.known = .failed then "verification_failed" else FvapiSpec.Client.word made.verdict

/-- What the request's record is made of. -/
structure Says (hash : Fvapi.Store.Hash) (ask : Ask) (made : Made) (command : Value) : Prop where
  type : member command "type" = some (.str "check-answer")
  context : member command "context" = some ask.context
  verdict : member command "verdict" = some (.str (FvapiSpec.Client.word made.verdict))
  verification : member command "verification" = some (proven hash made.known)

theorem owed_is {made : Made} {command : Value} (says : Says hash ask made command) :
    owedAudit command = some (FvapiSpec.Json.canonical (makeEnvelope .requestRecord
      (Lookup.Record.audited ask.context "check" (outcomeOf made)))) := by
  rw [Lookup.Record.owed_check (by simp only [textAt, says.type])]
  simp only [field, says.context, says.verification, textAt, says.verdict, Option.getD_some]
  obtain ⟨verdict, output, known⟩ := made
  cases known <;> simp only [proven, at_name, outcomeOf] <;> rfl

theorem heard_says {entry : Entry} {made : Made} :
    Says hash ask made (.object (heard hash ask entry made)) := by
  constructor <;> exact (at_name _ _).trans rfl

theorem answer_says {entry : Entry} {made : Made} {issuance : Value} :
    Says hash ask made (answerCommand hash ask entry made issuance state) := by
  constructor <;> exact (at_name _ _).trans rfl

/-- The checker of an entry of the store says how much it covers. -/
theorem covers {entry : Entry} (held : PayloadAdmissible .entryRevision entry.payload)
    (there : (member entry.payload "checker").isSome) :
    Denotes (enumeration ["full", "partial"]) (field (checker entry) "coverage") := by
  obtain ⟨own, found⟩ := Option.isSome_iff_exists.mp there
  have good := FvapiProof.Store.SnapshotLocal.field_denotes held.1
    (List.mem_of_getElem? (i := 8) rfl) found
  have is : checker entry = own := by rw [checker, field, found, Option.getD_some]
  rw [is]
  exact (Lookup.Record.has good (List.mem_of_getElem? (i := 2) rfl)).2

theorem answer_stands (shape : HashShape hash) (proper : Proper hash ask) (based : Based state)
    {entry : Entry} (id : entryIdValid entry.identity)
    (held : PayloadAdmissible .entryRevision entry.payload)
    (there : (member entry.payload "checker").isSome) {made : Made}
    (small : (text made.output).size ≤ 65536)
    (name : ∀ sha256, made.known = .certificate sha256 → (named sha256).size ≤ maxNumber)
    {issuance : AnyRecordRef} (kind : issuance.kind = .deliveryReceipt) (valid : issuance.Valid)
    {offered : Value} :
    Stands hash ask (toState state) (answerCommand hash ask entry made (refValue issuance) state)
      (some offered) fun content =>
        .check (recorded hash ask (toState state) entry made content offered) := by
  have at_ {name : String} {value : Value} (is : _ = some value) :
      member (answerCommand hash ask entry made (refValue issuance) state) name = some value :=
    (at_name _ _).trans is
  have type_ : textAt (answerCommand hash ask entry made (refValue issuance) state) "type" =
      "check-answer" := by simp only [textAt, answer_says.type]
  have input := Serve.blob_good shape (Nat.le_trans proper.input (by decide))
  have output := Serve.blob_good shape (Nat.le_trans small (by decide))
  refine ⟨⟨_, by rw [commandSchema, type_]; rfl, ?_⟩, fun load address content loaded given => ?_⟩
  · have typed : Denotes typedBlobSchema (.object [("format", .str "fvapi.check-output.v1"),
        ("version", .int 1), ("blob", FvapiSpec.Serve.blob hash (text made.output))]) :=
      object_denotes ["format", "version", "blob"] ["format", "version", "blob"] rfl rfl
        (by decide) (by decide) <|
        with_field ((at_name _ _).trans rfl)
          ((FvapiProof.Store.Formats.scalar_exact .label _).mp (by decide)) <|
        with_field ((at_name _ _).trans rfl)
          ((FvapiProof.Store.Formats.scalar_exact .positive _).mp (by decide)) <|
        with_field ((at_name _ _).trans rfl) output trivial
    have verdict : Denotes (enumeration ["accept", "reject"])
        (.str (FvapiSpec.Client.word made.verdict)) := by
      cases made.verdict
      · exact .inl rfl
      · exact .inr (.inl rfl)
    have verification : Denotes verificationSchema (proven hash made.known) := by
      cases is : made.known with
      | certificate sha256 =>
        exact .inl (object_denotes ["status", "certificate"] ["status", "certificate"] rfl rfl
          (by decide) (by decide) <|
          with_field ((at_name _ _).trans rfl)
            (show "kernel_certificate" = "kernel_certificate" from rfl) <|
          with_field ((at_name _ _).trans rfl) (Serve.blob_good shape (name _ is)) trivial)
      | compiled =>
        exact .inr (.inl (object_denotes ["status"] ["status"] rfl rfl (by decide) (by decide) <|
          with_field (schema := enumeration ["compiled_evaluation", "failed"])
            ((at_name _ _).trans rfl) (.inl rfl) trivial))
      | failed =>
        exact .inr (.inl (object_denotes ["status"] ["status"] rfl rfl (by decide) (by decide) <|
          with_field (schema := enumeration ["compiled_evaluation", "failed"])
            ((at_name _ _).trans rfl) (.inr (.inl rfl)) trivial))
    exact object_denotes ["type", "context", "entry", "spec_id", "input", "output", "verdict",
        "coverage", "verification", "issuance", "basis", "expected_catalog_revision"]
      ["type", "context", "entry", "spec_id", "input", "output", "verdict", "coverage",
        "verification", "basis", "expected_catalog_revision", "issuance"] rfl rfl (by decide)
      (by decide) <|
      with_field (at_ rfl) (show "check-answer" = "check-answer" from rfl) <|
      with_field (at_ rfl) (proper_context shape proper).1 <|
      with_field (at_ rfl) (entry_denotes id) <|
      with_field (at_ rfl) proper.spec <|
      with_field (at_ rfl) input <|
      with_field (at_ rfl) typed <|
      with_field (at_ rfl) verdict <|
      with_field (at_ rfl) (covers held there) <|
      with_field (at_ rfl) verification <|
      with_field (at_ rfl) (basis_denotes based) <|
      with_field (at_ rfl) (number_denotes based.catalog) <|
      with_field (at_ rfl) (ref_denotes kind valid) trivial
  · have output_ : field (answerCommand hash ask entry made (refValue issuance) state) "output" =
        .object [("format", .str "fvapi.check-output.v1"), ("version", .int 1),
          ("blob", FvapiSpec.Serve.blob hash (text made.output))] := by
      rw [field, at_ rfl]
      rfl
    have blob_ (bytes : ByteArray) : blobAt (FvapiSpec.Serve.blob hash bytes) = ref hash bytes := by
      simp only [blobAt, FvapiSpec.Serve.blob, blobValue, textAt, numberAt,
        FvapiProof.Lookup.Forms.at_json]
      rfl
    have verification_ : verificationAt (proven hash made.known) =
        verification hash made.known := by
      cases made.known <;>
        simp only [verificationAt, proven, textAt, field, at_name, verification, ← blob_] <;> rfl
    have basis_ : basisAt (toState state)
        (answerCommand hash ask entry made (refValue issuance) state) = own (toState state) := by
      unfold basisAt
      rw [at_ rfl]
      simp only [textAt, numberAt, at_name]
      rfl
    have verdict_ : (textAt (answerCommand hash ask entry made (refValue issuance) state)
        "verdict" == "accept") = decide (made.verdict = .accept) := by
      simp only [textAt, answer_says.verdict]
      cases made.verdict <;> rfl
    have context_ : field (answerCommand hash ask entry made (refValue issuance) state) "context" =
        ask.context := by rw [field, answer_says.context]; rfl
    have given := given offered rfl
    have format_ : textAt (.object [("format", .str "fvapi.check-output.v1"), ("version", .int 1),
        ("blob", FvapiSpec.Serve.blob hash (text made.output))]) "format" =
          "fvapi.check-output.v1" := by
      simp only [textAt, at_name]
      rfl
    have version_ : numberAt (.object [("format", .str "fvapi.check-output.v1"),
        ("version", .int 1), ("blob", FvapiSpec.Serve.blob hash (text made.output))]) "version" =
          1 := by
      simp only [numberAt, at_name]
      rfl
    have output_blob : field (.object [("format", .str "fvapi.check-output.v1"),
        ("version", .int 1), ("blob", FvapiSpec.Serve.blob hash (text made.output))]) "blob" =
          FvapiSpec.Serve.blob hash (text made.output) := by
      rw [field, at_name]
      rfl
    have at_field {name : String} {value : Value} (is : _ = some value) :
        field (answerCommand hash ask entry made (refValue issuance) state) name = value :=
      congrArg (·.getD .null) (at_ is)
    have entry_ : entryFromValue (entryValue entry.identity) = entry.identity := by
      simp only [entryFromValue, entryValue, textAt, numberAt, FvapiProof.Lookup.Forms.at_json]
      rfl
    have full_ : (textAt (answerCommand hash ask entry made (refValue issuance) state) "coverage" ==
        "full") = decide (textAt (checker entry) "coverage" = "full") := by
      have same : textAt (answerCommand hash ask entry made (refValue issuance) state) "coverage" =
          textAt (checker entry) "coverage" := by
        simp only [textAt, at_ (name := "coverage") rfl, field]
        cases member (checker entry) "coverage" <;> rfl
      rw [same]
      rfl
    have catalog_ : numberAt (answerCommand hash ask entry made (refValue issuance) state)
        "expected_catalog_revision" = state.counters.catalog := by
      simp only [numberAt, at_ (name := "expected_catalog_revision") rfl]
      rfl
    have spec_ : textAt (answerCommand hash ask entry made (refValue issuance) state) "spec_id" =
        ask.spec := by simp only [textAt, at_ (name := "spec_id") rfl]
    unfold commandAt
    rw [type_]
    dsimp only
    rw [output_, format_, version_, verdict_, given, full_, catalog_, spec_,
      ite_eq_right (by simp)]
    simp only [contextAt, context_, loaded, basis_, output_blob, blob_, entry_,
      at_field (name := "input") rfl, at_field (name := "entry") rfl,
      at_field (name := "verification") rfl, verification_]
    rfl

/-- What comes with it: the record of what it offers, by the name that the command calls it. -/
theorem answer_offers {limits : Limits} {r : RecordRef .generation} {root : SealedRoot}
    (rep : Representation (Convert.hash hash) limits (toState root.state)
      (FvapiSpec.StoreModel.toAddress root.data.address) (Formats.Convert.world root.data.world) r)
    (shape : HashShape hash) (proper : Proper hash ask) {entry : Fvapi.Store.Entry}
    (inside : toEntry entry ∈ (toState root.state).entries) {made : Made}
    (name : ∀ sha256, made.known = .certificate sha256 → (named sha256).size ≤ maxNumber)
    {receipt : ByteArray} (wrote : Fvapi.Lookup.receipt hash root entry
      (.object (heard hash ask (toEntry entry) made))
      ((certificate made.known).map (FvapiSpec.Serve.blob hash)) = .ok receipt) :
    (AnyRecordRef.mk .deliveryReceipt ⟨(hash receipt).hex⟩ receipt.size).Valid ∧
      ∃ offered, ∀ state, FvapiSpec.Lookup.Offers (Convert.hash hash) ask.context
        ((certificate made.known).map (FvapiSpec.Serve.blob hash)) (toState root.state)
        (toEntry entry) offered (answerCommand hash ask (toEntry entry) made
          (refValue ⟨.deliveryReceipt, ⟨(hash receipt).hex⟩, receipt.size⟩) state)
        (toBytes receipt) := by
  have context := proper_context shape proper
  have own : ∀ value ∈ (certificate made.known).map (FvapiSpec.Serve.blob hash),
      ∃ sha256, made.known = .certificate sha256 ∧
        value = FvapiSpec.Serve.blob hash (named sha256) := by
    intro value there
    cases is : made.known with
    | certificate sha256 =>
      rw [is] at there
      exact ⟨sha256, rfl, List.mem_singleton.mp there⟩
    | compiled | failed =>
      rw [is] at there
      cases there
  obtain ⟨-, valid, audit, admission, owes, among, written⟩ := Lookup.Record.receipt_offers rep
    shape context.1 (Lookup.Forms.fits_valid.mpr context.2) inside
    (by rw [field, heard_says.context]; rfl) (owed_is heard_says)
    (Lookup.Record.route_named (by decide)) (Lookup.Record.outcome_named (by
      have is : outcomeOf made = "accept" ∨ outcomeOf made = "reject" ∨
          outcomeOf made = "verification_failed" := by
        obtain ⟨verdict, output, known⟩ := made
        cases known <;> cases verdict <;> simp [outcomeOf, FvapiSpec.Client.word]
      rcases is with is | is | is <;> rw [is] <;> decide))
    (by
      rw [List.length_map]
      cases made.known <;> simp [certificate])
    (fun value there => by
      obtain ⟨sha256, is, rfl⟩ := own value there
      exact Serve.blob_good shape (name _ is))
    (fun value there => by
      obtain ⟨sha256, is, rfl⟩ := own value there
      exact Serve.blob_fits shape (name _ is)) wrote
  refine ⟨valid, _, fun state => ⟨audit, admission, ?_, among, rfl, written, ?_⟩⟩
  · rw [← owes, owed_is heard_says, owed_is answer_says]
  · rw [field, show member (answerCommand hash ask (toEntry entry) made _ state) "issuance" =
      some _ from (at_name _ _).trans rfl, Option.getD_some,
      show (toBytes receipt).length = receipt.size from (FvapiProof.Bytes.size_toList receipt).symm]
    rfl

end FvapiProof.Check
