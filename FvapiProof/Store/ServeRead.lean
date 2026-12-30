import FvapiProof.Store.StartupSound
import FvapiProof.Store.SurfaceDecision
import FvapiProof.Store.Texts
import FvapiProof.Store.Model.GuardBridge
import FvapiProof.Store.Model.BasisBridge
import FvapiSpec.StoreServe
import FvapiRef.Store.DevRuntime

/-! How a command is read (contract `docs/contracts/U4B-native.md` § 4, O7; V04a, E-A80): what the
engine's decoder makes of a submitted value = the command that the reviewed text says it stands for.
-/

open private Fvapi.Store.DevRuntime.commandParser from FvapiRef.Store.DevRuntime
open private Fvapi.Store.DevCommand.load Fvapi.Store.DevCommand.context
  Fvapi.Store.DevCommand.record Fvapi.Store.DevCommand.placed Fvapi.Store.DevCommand.resolved
  Fvapi.Store.DevCommand.attempt Fvapi.Store.DevCommand.optionalAttempt
  Fvapi.Store.DevCommand.expectedAudit Fvapi.Store.DevCommand.verification
  Fvapi.Store.DevCommand.invalid Fvapi.Store.DevCommand.binding from Fvapi.Store.DevCommand

namespace FvapiProof.Store.ServeRead

open Fvapi.Json (Value)
open FvapiSpec.StoreServe FvapiSpec.StoreModel FvapiSpec.Store.Formats
open Fvapi.Store.DevCommand (DecodeError)
open FvapiProof.Store.Model (decisionError latestRowExact)
open FvapiProof.Store.Formats (kind_of_name text_equal number_equal member_equal field_equal
  schema_exact
  kind_back encode_record_exact audit_value_exact read_object_outcome record_roundtrip_prod)

/-- The objects that the engine holds, as the reviewed text sees them. -/
def observed (observe : Fvapi.Store.ObjectKey → Fvapi.Store.SourceRead) :
    FvapiSpec.Store.ObjectObservations :=
  fun key => Convert.source (observe (Convert.keyBack key))

/-- Why nothing was read; a malformed frame has no reason of its own. -/
def reason : DecodeError → FvapiSpec.Store.DecisionError
  | .usage => .semantic .invalid
  | .decision error => decisionError error

/-- `theirs` is what `ours` stands for, unless that is a malformed frame. -/
def Same {α β : Type} (turn : α → β) (ours : Except DecodeError α)
    (theirs : Except FvapiSpec.Store.DecisionError β) : Prop :=
  ours = .error .usage ∨ theirs = (ours.mapError reason).map turn

theorem Same.bind {α β γ δ : Type} {turn : α → β} {last : γ → δ} {ours : Except DecodeError α}
    {theirs : Except FvapiSpec.Store.DecisionError β} {next : α → Except DecodeError γ}
    {then_ : β → Except FvapiSpec.Store.DecisionError δ} (first : Same turn ours theirs)
    (rest : ∀ value, ours = .ok value → Same last (next value) (then_ (turn value))) :
    Same last (ours >>= next) (theirs >>= then_) := by
  rcases first with usage | same
  · exact .inl (by rw [usage]; rfl)
  · subst same
    cases ours with
    | error error => exact .inr rfl
    | ok value => exact rest value rfl

theorem Same.pure {α β : Type} (turn : α → β) (value : α) :
    Same turn (.ok value) (.ok (turn value)) :=
  .inr rfl

theorem Same.wrap {α β : Type} {turn : α → β} {ours : Except DecodeError α}
    {theirs : Except FvapiSpec.Store.DecisionError (Option β)}
    (same : Same (fun value => some (turn value)) ours theirs) :
    Same (Option.map turn) (ours.map some) theirs := by
  rcases same with usage | same
  · exact .inl (by rw [usage]; rfl)
  · subst same
    cases ours <;> exact .inr rfl

/-! ## A record that a command names -/

def loaded (hash : FvapiSpec.Store.Hash) (objects : FvapiSpec.Store.ObjectObservations)
    (kind : FvapiSpec.Store.Kind) (reference : Value) :
    Except FvapiSpec.Store.DecisionError Value :=
  let reference := FvapiSpec.Store.ObjectRef.record (recordAt kind reference)
  match Convert.read hash reference (objects (FvapiSpec.Store.objectKey reference)) with
  | .ok (.record _ payload) => .ok payload
  | .ok (.blob _) => .error (.object (.corrupt .graph))
  | .error error => .error (.object error)

theorem loaded_loads (hash : FvapiSpec.Store.Hash) (objects : FvapiSpec.Store.ObjectObservations)
    (kind : FvapiSpec.Store.Kind) (reference : Value) :
    Loads hash objects kind reference (loaded hash objects kind reference) := by
  have read := read_object_outcome hash (.record (recordAt kind reference))
    (objects (FvapiSpec.Store.objectKey (.record (recordAt kind reference))))
  refine ⟨_, read, ?_⟩
  unfold loaded
  dsimp only
  generalize objects (FvapiSpec.Store.objectKey (.record (recordAt kind reference))) = source
    at read
  generalize Convert.read hash (.record (recordAt kind reference)) source = found at read
  cases found with
  | error error => rfl
  | ok value =>
    cases value with
    | record k payload => rfl
    | blob bytes =>
      generalize outcome : (Except.ok (FvapiSpec.Store.ObjectValue.blob bytes) :
        Except FvapiSpec.Store.ReadError FvapiSpec.Store.ObjectValue) = result at read
      cases read <;> first
        | contradiction
        | (simp only [Except.map] at outcome; split at outcome <;> cases outcome)

theorem record_same (kind : Fvapi.Store.Kind) (value : Value) :
    recordAt (Convert.kind kind) value =
      Convert.record (Fvapi.Store.DevCommand.record kind value) := by
  simp only [recordAt, Fvapi.Store.DevCommand.record, Convert.record, Convert.digest, text_equal,
    number_equal]

theorem load_same (hash : Fvapi.Store.Hash) (data : Fvapi.Store.CandidateData)
    (kind : Fvapi.Store.Kind) (value : Value) (own : Option String) :
    Same id (Fvapi.Store.DevCommand.load data kind value hash own)
      (loaded (Convert.hash hash) (observed data.observe) (Convert.kind kind) value) := by
  right
  unfold loaded Fvapi.Store.DevCommand.load
  dsimp only
  have there : Convert.read (Convert.hash hash) (.record (recordAt (Convert.kind kind) value))
      (observed data.observe
        (FvapiSpec.Store.objectKey (.record (recordAt (Convert.kind kind) value)))) =
      ((Fvapi.Store.readObject hash (.record (Fvapi.Store.DevCommand.record kind value))
        (data.observe (Fvapi.Store.objectKey
          (.record (Fvapi.Store.DevCommand.record kind value))))).mapError Convert.error).map
        Convert.value := by
    rw [record_same]
    unfold Convert.read observed
    simp only [Convert.objectBack, record_roundtrip_prod,
      FvapiProof.Store.Formats.hash_roundtrip_prod, FvapiProof.Store.Formats.source_roundtrip_prod]
    rfl
  rw [there]
  cases Fvapi.Store.readObject hash (.record (Fvapi.Store.DevCommand.record kind value))
      (data.observe (Fvapi.Store.objectKey
        (.record (Fvapi.Store.DevCommand.record kind value)))) with
  | error error => rfl
  | ok found =>
    cases found with
    | record k payload =>
      simp only [FvapiProof.Store.Texts.mapTexts_eq]
      rfl
    | blob bytes => rfl

/-! ## The parts of a command -/

theorem actor_same (value : Value) :
    actorAt value = toActor (Fvapi.Store.DevCommand.actor value) := by
  simp only [actorAt, blobAt, Fvapi.Store.DevCommand.actor, Fvapi.Store.DevCommand.blob, toActor,
    toBlobRef, toDigest, text_equal, number_equal, field_equal]

theorem context_same (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State)
    (data : Fvapi.Store.CandidateData) (value : Value) :
    Same toContext
      (Fvapi.Store.DevCommand.context state data (Fvapi.Store.field value "context") hash)
      (contextAt (loaded (Convert.hash hash) (observed data.observe)) value) := by
  unfold Fvapi.Store.DevCommand.context contextAt
  simp only [FvapiProof.Store.Texts.shareActor_eq, FvapiProof.Store.Texts.heldActor_eq, field_equal]
  refine Same.bind (load_same hash data .requestContent _ _) fun payload _ => ?_
  rw [number_equal, actor_same]
  exact Same.pure toContext _

theorem basis_same (state : Fvapi.Store.State) (value : Value) :
    basisAt (toState state) value = toBasis (Fvapi.Store.DevCommand.placed state value) := by
  have boundary : FvapiSpec.Store.prefixGeneration (toState state) state.counters.operation =
      Fvapi.Store.prefixGeneration state state.counters.operation := by
    rw [← FvapiProof.Store.Model.prefixGenerationFrom, stateRoundTrip]
  unfold basisAt Fvapi.Store.DevCommand.placed
  simp only [member_equal]
  cases Fvapi.Store.member value "basis" with
  | none =>
    simp only [toBasis]
    rw [← boundary]
    rfl
  | some supplied =>
    simp only [text_equal, number_equal, Fvapi.Store.DevCommand.basis]
    by_cases given : Fvapi.Store.present supplied "decision_operation"
    · rw [ite_eq_left (show (Fvapi.Store.member supplied "decision_operation").isSome = true from
        given), ite_eq_left given]
      rfl
    · rw [ite_eq_right (show ¬ (Fvapi.Store.member supplied "decision_operation").isSome = true from
        given), ite_eq_right given]
      rfl

theorem verification_same (value : Value) :
    Same toCheckVerification (Fvapi.Store.DevCommand.verification value)
      (.ok (verificationAt value)) := by
  unfold Fvapi.Store.DevCommand.verification
  cases found : Fvapi.Store.DevCommand.verificationOf value with
  | none => exact .inl rfl
  | some verified =>
    have there : verificationAt value = toCheckVerification verified := by
      unfold Fvapi.Store.DevCommand.verificationOf at found
      unfold verificationAt
      simp only [text_equal]
      split at found <;> simp only [Option.some.injEq, reduceCtorEq] at found <;> subst found
      · simp [*, toCheckVerification, blobAt, Fvapi.Store.DevCommand.blob, toBlobRef, toDigest,
          text_equal, number_equal, field_equal]
      · simp [*, toCheckVerification]
      · simp [*, toCheckVerification]
    rw [there]
    exact Same.pure toCheckVerification verified

theorem attempt_from (payload : Value) :
    attemptFrom payload = (Fvapi.Store.DevCommand.attemptOf payload).map toAttempt := by
  unfold attemptFrom Fvapi.Store.DevCommand.attemptOf Fvapi.Store.DevCommand.attemptState
  simp only [text_equal, number_equal, member_equal, Fvapi.Store.DevCommand.optionalNumber]
  generalize Fvapi.Store.textAt payload "state" = state
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i one two three four
    have absent : ([.active, .released, .expired, .closed] :
        List FvapiSpec.Store.AttemptState).find?
          (fun state' => FvapiSpec.Store.attemptStateName state' == state) = none := by
      simp only [List.find?_cons, FvapiSpec.Store.attemptStateName, List.find?_nil,
        beq_eq_false_iff_ne.mpr (Ne.symm one), beq_eq_false_iff_ne.mpr (Ne.symm two),
        beq_eq_false_iff_ne.mpr (Ne.symm three), beq_eq_false_iff_ne.mpr (Ne.symm four)]
    rw [absent]
    rfl

theorem attempt_same (hash : Fvapi.Store.Hash) (data : Fvapi.Store.CandidateData) (caller : String)
    (row : Option String) (value : Value) :
    Same (Option.map toAttempt) (Fvapi.Store.DevCommand.optionalAttempt data caller row value hash)
      (attemptAt (loaded (Convert.hash hash) (observed data.observe)) caller row value) := by
  unfold Fvapi.Store.DevCommand.optionalAttempt attemptAt
  rw [member_equal]
  cases Fvapi.Store.member value "attempt" with
  | none => exact Same.pure (Option.map toAttempt) none
  | some reference =>
    refine Same.wrap ?_
    unfold Fvapi.Store.DevCommand.attempt
    refine Same.bind (load_same hash data .rowAttempt reference none) fun payload _ => ?_
    simp only [id, text_equal]
    split
    · exact .inr rfl
    · rw [attempt_from]
      cases Fvapi.Store.DevCommand.attemptOf payload <;> exact .inr rfl

theorem record_inj {left right : Fvapi.Store.AnyRecordRef} :
    Convert.record left = Convert.record right ↔ left = right :=
  ⟨fun same => by simpa only [record_roundtrip_prod] using congrArg Convert.recordBack same,
    congrArg _⟩

theorem audit_same (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State)
    (context : Fvapi.Store.Context) (value : Value) :
    updateAudit (Convert.hash hash) (toState state) (toContext context) value =
      Convert.record (Fvapi.Store.DevCommand.expectedAudit state context
        (Fvapi.Store.field (Fvapi.Store.field value "context") "content")
        (Fvapi.Store.textAt value "action") hash) := by
  unfold updateAudit Fvapi.Store.DevCommand.expectedAudit
  simp only [field_equal, text_equal]
  have payload := audit_value_exact
    (Fvapi.Store.DevCommand.record .requestContent
      (Fvapi.Store.field (Fvapi.Store.field value "context") "content"))
    (Fvapi.Store.auditFor state context (Fvapi.Store.textAt value "action") 200 "row_updated")
  have audit : FvapiSpec.Store.auditFor (toState state) (toContext context)
      (Fvapi.Store.textAt value "action") 200 "row_updated" =
      toAudit (Fvapi.Store.auditFor state context (Fvapi.Store.textAt value "action") 200
        "row_updated") := rfl
  have content := record_same .requestContent
    (Fvapi.Store.field (Fvapi.Store.field value "context") "content")
  have encoded := encode_record_exact .requestRecord (Fvapi.Store.auditValue
    (Fvapi.Store.DevCommand.record .requestContent
      (Fvapi.Store.field (Fvapi.Store.field value "context") "content"))
    (Fvapi.Store.auditFor state context (Fvapi.Store.textAt value "action") 200 "row_updated"))
  simp only [Convert.kind] at content encoded
  rw [content, audit, payload, ← encoded]
  simp only [Convert.record, Convert.kind, Convert.hash, bytesRoundTrip]
  rfl

theorem resolved_same (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State)
    (data : Fvapi.Store.CandidateData) (context : Fvapi.Store.Context) (value : Value) :
    Same (Option.map toResolved)
      (Fvapi.Store.DevCommand.resolved state data context value hash (Fvapi.Store.latestRow state))
      (resolvedAt (Convert.hash hash) (toAddress data.address) (toState state) (toContext context)
        value) := by
  have held : (FvapiSpec.Store.latestRow (toState state) (toContext context).actor.caller
      (FvapiSpec.Store.textAt value "row")).bind FvapiSpec.Store.Row.resolved =
      ((Fvapi.Store.latestRow state context.actor.caller
        (Fvapi.Store.textAt value "row")).bind Fvapi.Store.Row.resolved).map toResolved := by
    rw [text_equal]
    change (FvapiSpec.Store.latestRow (toState state) context.actor.caller _).bind _ = _
    rw [← latestRowExact]
    cases Fvapi.Store.latestRow state context.actor.caller (Fvapi.Store.textAt value "row") <;> rfl
  unfold Fvapi.Store.DevCommand.resolved resolvedAt
  rw [held, member_equal]
  cases Fvapi.Store.member value "resolved" with
  | none => exact .inr rfl
  | some given =>
    cases (Fvapi.Store.latestRow state context.actor.caller
        (Fvapi.Store.textAt value "row")).bind Fvapi.Store.Row.resolved with
    | some retained =>
      have there : (FvapiSpec.Store.textAt given "statement" = (toResolved retained).statement ∧
          recordAt .requestRecord (FvapiSpec.Store.field given "request") =
            toAddress data.address (.audit (toResolved retained).request)) ↔
          (Fvapi.Store.textAt given "statement" = retained.statement ∧
            Fvapi.Store.DevCommand.record .requestRecord (Fvapi.Store.field given "request") =
              data.address (.audit retained.request)) := by
        rw [text_equal, field_equal]
        refine and_congr Iff.rfl ?_
        have reference := record_same .requestRecord (Fvapi.Store.field given "request")
        simp only [Convert.kind] at reference
        rw [reference]
        simp only [toAddress, FvapiProof.Store.Formats.model_record]
        exact record_inj
      simp only [Option.map_some, there]
      split <;> exact .inr rfl
    | none =>
      have there : (recordAt .requestRecord (FvapiSpec.Store.field given "request") =
          updateAudit (Convert.hash hash) (toState state) (toContext context) value) ↔
          (Fvapi.Store.DevCommand.record .requestRecord (Fvapi.Store.field given "request") =
            Fvapi.Store.DevCommand.expectedAudit state context
              (Fvapi.Store.field (Fvapi.Store.field value "context") "content")
              (Fvapi.Store.textAt value "action") hash) := by
        rw [field_equal, audit_same]
        have reference := record_same .requestRecord (Fvapi.Store.field given "request")
        simp only [Convert.kind] at reference
        rw [reference]
        exact record_inj
      simp only [Option.map_none, there, text_equal]
      split <;> exact .inr rfl

/-! ## A whole command -/

theorem word_same (value : Value) (name : String) :
    wordAt value name = Fvapi.Store.DevCommand.optionalString value name := by
  unfold wordAt Fvapi.Store.DevCommand.optionalString
  rw [member_equal]

theorem keys_same (value : Value) :
    FvapiSpec.Store.keysFromValue value = toKeys (Fvapi.Store.DevCommand.keys value) := by
  simp only [FvapiSpec.Store.keysFromValue, Fvapi.Store.DevCommand.keys, toKeys,
    Fvapi.Store.DevCommand.optionalString, member_equal]

theorem entry_same (value : Value) :
    FvapiSpec.Store.entryFromValue value = toEntryId (Fvapi.Store.DevCommand.entry value) := by
  simp only [FvapiSpec.Store.entryFromValue, Fvapi.Store.DevCommand.entry, toEntryId, text_equal,
    number_equal]

theorem blob_same (value : Value) :
    blobAt value = toBlobRef (Fvapi.Store.DevCommand.blob value) := by
  simp only [blobAt, Fvapi.Store.DevCommand.blob, toBlobRef, toDigest, text_equal, number_equal]

theorem row_state_same {name : String} {state : Fvapi.Store.RowState}
    (named : Fvapi.Store.DevCommand.rowState name = some state) :
    rowStateAt name = toRowState state := by
  unfold Fvapi.Store.DevCommand.rowState at named
  split at named <;> cases named <;> rfl

theorem schema_same (value : Value) : commandSchema value =
    (Fvapi.Store.DevCommand.schema (Fvapi.Store.textAt value "type")).map Convert.schema := by
  unfold commandSchema
  rw [text_equal]
  generalize Fvapi.Store.textAt value "type" = tag
  unfold Fvapi.Store.DevCommand.schema
  split
  iterate 10 rfl
  · have none : commandFields tag = none := by
      unfold commandFields
      split <;> first
        | rfl
        | (exfalso; simp_all)
    rw [none]
    rfl

theorem decode_same {hash : Fvapi.Store.Hash} {state : Fvapi.Store.State}
    {data : Fvapi.Store.CandidateData} {value : Value} {shape : Fvapi.Store.Schema}
    (known : Fvapi.Store.DevCommand.schema (Fvapi.Store.textAt value "type") = some shape)
    (carried : Fvapi.Store.DevCommand.transportShape shape value = true)
    (denotes : Fvapi.Store.Denotes shape value) :
    Same toCommand (Fvapi.Store.DevCommand.decode state data value hash)
      (commandAt (Convert.hash hash) (loaded (Convert.hash hash) (observed data.observe))
        (toAddress data.address) (toState state) value) := by
  unfold Fvapi.Store.DevCommand.decode commandAt
  simp only [known, carried, denotes, not_true_eq_false, ↓reduceIte, text_equal, number_equal,
    field_equal, member_equal, word_same, keys_same, entry_same, blob_same, basis_same]
  generalize Fvapi.Store.textAt value "type" = tag at known ⊢
  unfold Fvapi.Store.DevCommand.schema at known
  split at known <;> cases known
  · exact Same.bind (context_same hash state data value) fun _ _ => .inr rfl
  · refine Same.bind (context_same hash state data value) fun _ _ => ?_
    rw [ite_eq_left rfl]
    exact Same.bind (load_same hash data .deliveryReceipt _ _) fun _ _ => .inr rfl
  · refine Same.bind (context_same hash state data value) fun _ _ => ?_
    rw [ite_eq_right (by decide)]
    exact .inr rfl
  · have output : (¬ Fvapi.Store.TypedFormat (Fvapi.Store.field value "output")
        "fvapi.check-output.v1") ↔
        (Fvapi.Store.textAt (Fvapi.Store.field value "output") "format" ≠ "fvapi.check-output.v1" ∨
          Fvapi.Store.numberAt (Fvapi.Store.field value "output") "version" ≠ 1) := by
      unfold Fvapi.Store.TypedFormat
      exact Decidable.not_and_iff_or_not
    by_cases formed : ¬ Fvapi.Store.TypedFormat (Fvapi.Store.field value "output")
        "fvapi.check-output.v1"
    · rw [ite_eq_left formed, ite_eq_left (output.mp formed)]
      exact .inr rfl
    · rw [ite_eq_right formed, ite_eq_right (fun bad => formed (output.mpr bad))]
      refine Same.bind (context_same hash state data value) fun _ _ => ?_
      refine Same.bind (load_same hash data .deliveryReceipt _ _) fun _ _ => ?_
      rcases verification_same (Fvapi.Store.field value "verification") with usage | same
      · exact .inl (by rw [usage]; rfl)
      · cases verified : Fvapi.Store.DevCommand.verification
            (Fvapi.Store.field value "verification") with
        | error error =>
          rw [verified] at same
          cases same
        | ok found =>
          rw [verified] at same
          rw [Except.ok.inj same]
          exact .inr rfl
  · refine Same.bind (context_same hash state data value) fun context _ => ?_
    cases named : Fvapi.Store.DevCommand.rowState (Fvapi.Store.textAt value "state") with
    | none => exact .inl rfl
    | some status =>
      rw [row_state_same named]
      refine Same.bind (resolved_same hash state data context value) fun _ _ => ?_
      refine Same.bind (attempt_same hash data _ _ value) fun _ _ => ?_
      right
      cases Fvapi.Store.member value "entry" <;> rfl
  · refine Same.bind (context_same hash state data value) fun context _ => ?_
    refine Same.bind (load_same hash data .entryRevision _ _) fun _ _ => ?_
    refine Same.bind (load_same hash data .admissionReceipt _ _) fun _ _ => ?_
    refine Same.bind (attempt_same hash data _ _ value) fun _ _ => .inr rfl
  · exact Same.bind (load_same hash data .deliveryReceipt _ _) fun _ _ => .inr rfl
  · exact Same.bind (context_same hash state data value) fun _ _ => .inr rfl
  · rw [← kind_of_name]
    cases Fvapi.Store.kindOfName (Fvapi.Store.textAt (Fvapi.Store.field value "record") "kind") with
    | none => exact .inl rfl
    | some kind =>
      right
      rw [Option.map_some, Option.getD_some, record_same]
      rfl
  · exact .inr rfl

/-- A command that the engine read, or the error that it answers with, as the reviewed text has it.
-/
def readOf (result : Except Fvapi.Store.DecisionError Fvapi.Store.Command) :
    Except FvapiSpec.Store.DecisionError FvapiSpec.Store.Command :=
  (result.mapError decisionError).map toCommand

/-- A value that the engine has read has a command's form, or not; the command is what the reviewed
text reads. -/
theorem parser_cases {hash : Fvapi.Store.Hash} {state : Fvapi.Store.State}
    {data : Fvapi.Store.CandidateData} {value : Value}
    {result : Except Fvapi.Store.DecisionError Fvapi.Store.Command}
    (parsed : Fvapi.Store.DevRuntime.commandParser hash state data value = .ok result) :
    ∃ schema, commandSchema value = some schema ∧
      ((¬ FvapiSpec.Store.Denotes schema value ∧ result = .error (.semantic .invalid)) ∨
        (FvapiSpec.Store.Denotes schema value ∧
          commandAt (Convert.hash hash) (loaded (Convert.hash hash) (observed data.observe))
            (toAddress data.address) (toState state) value = readOf result)) := by
  have told : (Fvapi.Store.DevCommand.decode state data value hash).mapError reason =
      result.mapError decisionError ∧
      Fvapi.Store.DevCommand.decode state data value hash ≠ .error .usage ∧
      ∀ error, Fvapi.Store.DevCommand.decode state data value hash = .error (.decision error) →
        result = .error error := by
    unfold Fvapi.Store.DevRuntime.commandParser at parsed
    split at parsed <;> cases parsed <;> rename_i decoded <;> rw [decoded]
    · exact ⟨rfl, nofun, nofun⟩
    · refine ⟨rfl, nofun, fun error is => ?_⟩
      cases is
      rfl
  obtain ⟨told, kept, wrong⟩ := told
  cases known : Fvapi.Store.DevCommand.schema (Fvapi.Store.textAt value "type") with
  | none =>
    refine absurd ?_ kept
    unfold Fvapi.Store.DevCommand.decode
    simp only [known]
    rfl
  | some shape =>
    refine ⟨Convert.schema shape, by rw [schema_same, known, Option.map_some], ?_⟩
    by_cases carried : Fvapi.Store.DevCommand.transportShape shape value = true
    · by_cases denotes : Fvapi.Store.Denotes shape value
      · rcases decode_same (hash := hash) (state := state) (data := data) known carried denotes with
          usage | same
        · exact absurd usage kept
        · refine .inr ⟨(schema_exact shape value).mp denotes, ?_⟩
          unfold readOf
          rw [← told, ← same]
      · refine .inl ⟨fun good => denotes ((schema_exact shape value).mpr good), wrong _ ?_⟩
        unfold Fvapi.Store.DevCommand.decode
        simp only [known, carried, denotes, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        rfl
    · refine absurd ?_ kept
      unfold Fvapi.Store.DevCommand.decode
      simp only [known, carried, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      rfl

end FvapiProof.Store.ServeRead
