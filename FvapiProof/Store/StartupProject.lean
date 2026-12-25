import FvapiProof.Store.SurfacePrivate
import FvapiProof.Store.Formats.Meaning
import FvapiProof.Json.Access
import Fvapi.Store.Startup

open private Fvapi.Store.Startup.record Fvapi.Store.Startup.contextOf Fvapi.Store.Startup.graph
  Fvapi.Store.Startup.required Fvapi.Store.Startup.witness Fvapi.Store.Startup.historyValues
  Fvapi.Store.Startup.appendedAttempt Fvapi.Store.Startup.attemptAt from Fvapi.Store.Startup

/-! S3 canonical-witness completeness, production side: the startup witness's record projections
recover the stored typed values (production types; spec facts arrive via the Meaning bridges). -/
namespace FvapiProof.Store.StartupProject

open Fvapi.Store Fvapi.Json

/-- A key lookup on a code-built object = the first such member of the unsorted list (the key
sort is stable). -/
theorem member_object (ms : List (String × Value)) (k : String) :
    member (Value.object ms) k = (ms.find? (fun kv => kv.1 == k)).map Prod.snd := by
  obtain ⟨sorted, equal, _, _, stable⟩ := FvapiProof.Json.object_law ms
  rw [equal]
  simp only [member]
  rw [← List.head?_filter, ← List.head?_filter, stable]

theorem record_ref {world : World} {ref : AnyRecordRef} {payload : Value} {kind : Kind}
    (sameKind : ref.kind = kind) (present : world.records ref = some payload) :
    Fvapi.Store.Startup.record world (refValue ref) kind = .ok (ref, payload) := by
  unfold Fvapi.Store.Startup.record
  rw [FvapiProof.Store.Formats.object_ref_value]
  simp [sameKind, present, Fvapi.Store.Startup.required, bind, Except.bind, pure, Except.pure]

theorem actor_audit (content : AnyRecordRef) (audit : Audit) :
    DevCommand.actor (auditValue content audit) = audit.context.actor := by
  rcases audit with ⟨ordinal, ⟨⟨caller, principal, credential, ⟨⟨scope⟩, scopeBytes⟩,
    ⟨⟨policy⟩, policyBytes⟩⟩, received, contentValue⟩, route, status, outcome⟩
  simp [DevCommand.actor, auditValue, blobValue, DevCommand.blob, textAt, numberAt, field,
    jsonObject, member_object]

theorem received_audit (content : AnyRecordRef) (audit : Audit) :
    numberAt (auditValue content audit) "received_ms" = audit.context.received := by
  simp [auditValue, numberAt, jsonObject, member_object]

/-- The stored request record + its content record give back the audit's exact context. -/
theorem contextOf_audit {world : World} {effect : Value} {auditRef content : AnyRecordRef}
    {audit : Audit} (request : field effect "request" = refValue auditRef)
    (auditKind : auditRef.kind = .requestRecord)
    (stored : world.records auditRef = some (auditValue content audit))
    (contentKind : content.kind = .requestContent)
    (contentStored : world.records content = some audit.context.content) :
    Fvapi.Store.Startup.contextOf world effect = .ok audit.context := by
  unfold Fvapi.Store.Startup.contextOf
  rw [request, record_ref auditKind stored]
  simp only [bind, Except.bind]
  rw [FvapiProof.Store.Formats.audit_content_field, record_ref contentKind contentStored]
  simp only [actor_audit, received_audit, pure, Except.pure]

/-! Per-tag witness computations: stored payload facts for the event's roots ⇒ `witness` returns
the canonical command + facts (the reviewed canonical lemmas then accept it). -/

theorem witness_replay {world : World} {state : State} {effect : Value}
    {auditRef content : AnyRecordRef} {audit : Audit} {origin : Origin} {intent : Intent}
    (command : textAt effect "command" = "request-replay")
    (caller : textAt effect "caller_id" = audit.context.actor.caller)
    (request : field effect "request" = refValue auditRef)
    (auditKind : auditRef.kind = .requestRecord)
    (stored : world.records auditRef = some (auditValue content audit))
    (contentKind : content.kind = .requestContent)
    (contentStored : world.records content = some audit.context.content)
    (found : state.origins.find? (fun o => o.caller == audit.context.actor.caller &&
      o.kind == .request && o.idempotency.isSome) = some origin)
    (intentAt : origin.intent = some intent) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.request audit.context intent origin.idempotency, ⟨audit.context.received, []⟩) := by
  unfold Fvapi.Store.Startup.witness
  rw [command, caller]
  simp only [contextOf_audit request auditKind stored contentKind contentStored, found,
    intentAt, Fvapi.Store.Startup.required, bind, Except.bind, pure, Except.pure]

theorem witness_provision {world : World} {state : State} {effect : Value} {ref : AnyRecordRef}
    (command : textAt effect "command" = "provision")
    (descriptor : field effect "descriptor" = refValue ref) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.provision (textAt effect "caller_id") ref, ⟨0, []⟩) := by
  unfold Fvapi.Store.Startup.witness
  rw [command]
  simp only [descriptor, FvapiProof.Store.Formats.object_ref_value, pure, Except.pure]

theorem witness_issue {world : World} {state : State} {effect : Value} {ref : AnyRecordRef}
    {receipt : Value} (command : textAt effect "command" = "issue-reference")
    (stored : field effect "receipt" = refValue ref) (kind : ref.kind = .deliveryReceipt)
    (present : world.records ref = some receipt) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.issue (textAt effect "caller_id") receipt, ⟨0, []⟩) := by
  unfold Fvapi.Store.Startup.witness
  rw [command]
  simp only [stored, record_ref kind present, bind, Except.bind, pure, Except.pure]

theorem witness_failure {world : World} {state : State} {effect : Value}
    {auditRef content : AnyRecordRef} {audit : Audit}
    (command : textAt effect "command" = "semantic-failure")
    (request : field effect "request" = refValue auditRef)
    (auditKind : auditRef.kind = .requestRecord)
    (stored : world.records auditRef = some (auditValue content audit))
    (contentKind : content.kind = .requestContent)
    (contentStored : world.records content = some audit.context.content) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.semanticFailure ⟨audit.context, audit.route, audit.status, audit.outcome,
        ⟨state.store, prefixGeneration state state.counters.operation, state.counters.operation,
          state.counters.operation, state.counters.catalog⟩⟩, ⟨audit.context.received, []⟩) := by
  unfold Fvapi.Store.Startup.witness
  rw [command]
  have route : textAt (auditValue content audit) "route" = audit.route := by
    simp [auditValue, textAt, jsonObject, member_object]
  have status : numberAt (auditValue content audit) "status" = audit.status := by
    simp [auditValue, numberAt, jsonObject, member_object]
  have outcome : textAt (auditValue content audit) "outcome" = audit.outcome := by
    simp [auditValue, textAt, jsonObject, member_object]
  simp only [contextOf_audit request auditKind stored contentKind contentStored, request,
    record_ref auditKind stored, route, status, outcome, bind, Except.bind, pure, Except.pure]

theorem optional_string_some {name : String} {value : String} {rest : List (String × Value)}
    (fixed : List (String × Value)) (absent : fixed.all (fun kv => kv.1 != name) = true) :
    DevCommand.optionalString (Value.object (fixed ++ (name, Value.str value) :: rest)) name =
      some value := by
  simp only [DevCommand.optionalString, member_object, List.find?_append]
  rw [List.find?_eq_none.mpr (by simpa using absent)]
  simp [Value.asStr?]

/-- request-created: origin + row records give back the intent, key + allocation facts. -/
theorem witness_created {world : World} {state : State} {effect : Value} {address : AddressMap}
    {auditRef content originRef rowRef : AnyRecordRef} {audit : Audit} {origin : Origin}
    {intent : Intent} {head : Value} {row : Row}
    (command : textAt effect "command" = "request-created")
    (request : field effect "request" = refValue auditRef)
    (auditKind : auditRef.kind = .requestRecord)
    (stored : world.records auditRef = some (auditValue content audit))
    (contentKind : content.kind = .requestContent)
    (contentStored : world.records content = some audit.context.content)
    (originField : field effect "origin" = refValue originRef)
    (originKind : originRef.kind = .rowOrigin)
    (originStored : world.records originRef = some (originValue address origin))
    (rowField : field effect "row" = refValue rowRef) (rowKind : rowRef.kind = .rowRevision)
    (rowStored : world.records rowRef = some (rowValue address head row))
    (intentAt : origin.intent = some intent) (keys : origin.keys = ⟨none, intent.artifact, none⟩) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.request audit.context intent origin.idempotency,
        ⟨row.updated, [.candidate origin.id]⟩) := by
  unfold Fvapi.Store.Startup.witness
  rw [command]
  have statement : textAt (originValue address origin) "statement" = intent.statement := by
    simp [originValue, intentAt, optionalValue, textAt, jsonObject, member_object]
  have artifact : DevCommand.optionalString (field (originValue address origin) "keys")
      "artifact_sha256" = intent.artifact := by
    cases h : intent.artifact <;>
      simp [originValue, keysValue, keys, h, optionalValue, field, jsonObject, member_object,
        DevCommand.optionalString, Value.asStr?]
  have note : DevCommand.optionalString (originValue address origin) "note" = intent.note := by
    cases h : intent.note <;> cases k : origin.idempotency <;>
      simp [originValue, intentAt, h, k, optionalValue, jsonObject, member_object,
        DevCommand.optionalString, Value.asStr?]
  have key : DevCommand.optionalString (originValue address origin) "idempotency_key" =
      origin.idempotency := by
    cases h : intent.note <;> cases k : origin.idempotency <;>
      simp [originValue, intentAt, h, k, optionalValue, jsonObject, member_object,
        DevCommand.optionalString, Value.asStr?]
  have id : textAt (originValue address origin) "id" = origin.id := by
    simp [originValue, textAt, jsonObject, member_object]
  have updated : numberAt (rowValue address head row) "updated_ms" = row.updated := by
    simp [rowValue, numberAt, jsonObject, member_object]
  simp only [contextOf_audit request auditKind stored contentKind contentStored, originField,
    record_ref originKind originStored, rowField, record_ref rowKind rowStored, statement,
    artifact, note, key, id, updated, bind, Except.bind, pure, Except.pure]

theorem entry_roundtrip (e : EntryId) : DevCommand.entry (entryValue e) = e := by
  simp [DevCommand.entry, entryValue, textAt, numberAt, jsonObject, member_object]

theorem basis_roundtrip (b : Basis) : DevCommand.basis (basisValue b) = b := by
  simp [DevCommand.basis, basisValue, textAt, numberAt, jsonObject, member_object]

theorem basis_catalog (b : Basis) : numberAt (basisValue b) "catalog_revision" = b.catalog := by
  simp [basisValue, numberAt, jsonObject, member_object]

theorem keys_roundtrip (k : Keys) : DevCommand.keys (keysValue k) = k := by
  rcases k with ⟨spec, artifact, digest⟩
  cases spec <;> cases artifact <;> cases digest <;>
    simp [DevCommand.keys, keysValue, DevCommand.optionalString, optionalValue, jsonObject,
      member_object, Value.asStr?]

theorem answer_fields (address : AddressMap) (answer : Answer) :
    field (answerValue address answer) "result" = answerResultValue answer.result ∧
    field (answerValue address answer) "basis" = basisValue answer.basis ∧
    numberAt (answerValue address answer) "at_ms" = answer.atMs ∧
    textAt (answerValue address answer) "id" = answer.id := by
  simp [answerValue, field, numberAt, textAt, jsonObject, member_object]

theorem lookup_fields (keys : Keys) (entry : Option EntryId) :
    field (answerResultValue (.lookup keys entry)) "keys" = keysValue keys ∧
    ∀ e ∈ entry, field (answerResultValue (.lookup keys entry)) "entry" = entryValue e := by
  cases entry <;> simp [answerResultValue, field, optionalValue, jsonObject, member_object]

/-- The lookup tags' shared stored facts: context audit + the answer record. -/
structure LookupStored (world : World) (effect : Value) (address : AddressMap) (audit : Audit)
    (answer : Answer) : Prop where
  request : ∃ auditRef content, field effect "request" = refValue auditRef ∧
    auditRef.kind = .requestRecord ∧ world.records auditRef = some (auditValue content audit) ∧
    content.kind = .requestContent ∧ world.records content = some audit.context.content
  answer : ∃ answerRef, field effect "answer" = refValue answerRef ∧ answerRef.kind = .answer ∧
    world.records answerRef = some (answerValue address answer)

theorem LookupStored.context {world : World} {effect : Value} {address : AddressMap}
    {audit : Audit} {answer : Answer} (stored : LookupStored world effect address audit answer) :
    Fvapi.Store.Startup.contextOf world effect = .ok audit.context := by
  obtain ⟨_, _, request, auditKind, auditStored, contentKind, contentStored⟩ := stored.request
  exact contextOf_audit request auditKind auditStored contentKind contentStored

theorem LookupStored.record {world : World} {effect : Value} {address : AddressMap}
    {audit : Audit} {answer : Answer} (stored : LookupStored world effect address audit answer) :
    ∃ answerRef, Fvapi.Store.Startup.record world (field effect "answer") .answer =
      .ok (answerRef, answerValue address answer) := by
  obtain ⟨answerRef, answerField, answerKind, answerStored⟩ := stored.answer
  exact ⟨answerRef, by rw [answerField, record_ref answerKind answerStored]⟩

theorem witness_hit {world : World} {state : State} {effect : Value} {address : AddressMap}
    {audit : Audit} {answer : Answer} {keys : Keys} {entry : EntryId} {receiptRef : AnyRecordRef}
    {receipt : Value} (command : textAt effect "command" = "lookup-hit")
    (stored : LookupStored world effect address audit answer)
    (result : answer.result = .lookup keys (some entry))
    (receiptField : field effect "receipt" = refValue receiptRef)
    (receiptKind : receiptRef.kind = .deliveryReceipt)
    (receiptStored : world.records receiptRef = some receipt) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.lookup ⟨audit.context, keys, answer.basis, answer.basis.catalog, some entry,
        some receipt⟩, ⟨answer.atMs, [.candidate answer.id]⟩) := by
  obtain ⟨answerRef, recorded⟩ := stored.record
  obtain ⟨resultField, basisField, atField, idField⟩ := answer_fields address answer
  obtain ⟨keysField, entryField⟩ := lookup_fields keys (some entry)
  unfold Fvapi.Store.Startup.witness
  rw [command]
  simp only [stored.context, recorded, resultField, basisField, atField, idField, result,
    keysField, entryField entry rfl, receiptField, record_ref receiptKind receiptStored,
    keys_roundtrip, basis_roundtrip, basis_catalog, entry_roundtrip, bind, Except.bind, pure,
    Except.pure]
  simp

theorem witness_miss_new {world : World} {state : State} {effect : Value} {address : AddressMap}
    {audit : Audit} {answer : Answer} {keys : Keys} {rowRef : AnyRecordRef} {head : Value}
    {row : Row} (command : textAt effect "command" = "lookup-miss-new")
    (stored : LookupStored world effect address audit answer)
    (result : answer.result = .lookup keys none)
    (rowField : field effect "row" = refValue rowRef) (rowKind : rowRef.kind = .rowRevision)
    (rowStored : world.records rowRef = some (rowValue address head row)) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.lookup ⟨audit.context, keys, answer.basis, answer.basis.catalog, none, none⟩,
        ⟨answer.atMs, [.candidate row.id, .candidate answer.id]⟩) := by
  obtain ⟨answerRef, recorded⟩ := stored.record
  obtain ⟨resultField, basisField, atField, idField⟩ := answer_fields address answer
  obtain ⟨keysField, _⟩ := lookup_fields keys none
  have rowId : textAt (rowValue address head row) "id" = row.id := by
    simp [rowValue, textAt, jsonObject, member_object]
  unfold Fvapi.Store.Startup.witness
  rw [command]
  simp only [stored.context, recorded, resultField, basisField, atField, idField, result,
    keysField, rowField, record_ref rowKind rowStored, rowId, keys_roundtrip, basis_roundtrip,
    basis_catalog, bind, Except.bind, pure, Except.pure]
  simp

theorem witness_miss_coalesce {world : World} {state : State} {effect : Value}
    {address : AddressMap} {audit : Audit} {answer : Answer} {keys : Keys}
    (command : textAt effect "command" = "lookup-miss-coalesce")
    (stored : LookupStored world effect address audit answer)
    (result : answer.result = .lookup keys none) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.lookup ⟨audit.context, keys, answer.basis, answer.basis.catalog, none, none⟩,
        ⟨answer.atMs, [.candidate answer.id]⟩) := by
  obtain ⟨answerRef, recorded⟩ := stored.record
  obtain ⟨resultField, basisField, atField, idField⟩ := answer_fields address answer
  obtain ⟨keysField, _⟩ := lookup_fields keys none
  unfold Fvapi.Store.Startup.witness
  rw [command]
  simp only [stored.context, recorded, resultField, basisField, atField, idField, result,
    keysField, keys_roundtrip, basis_roundtrip, basis_catalog, bind, Except.bind, pure,
    Except.pure]
  simp

theorem blob_roundtrip (b : BlobRef) : DevCommand.blob (blobValue b) = b := by
  rcases b with ⟨⟨hex⟩, bytes⟩
  simp [DevCommand.blob, blobValue, textAt, numberAt, jsonObject, member_object]

theorem verification_roundtrip (v : CheckVerification) :
    DevCommand.verificationOf (verificationValue v) = some v := by
  cases v <;> simp [DevCommand.verificationOf, verificationValue, textAt, field, jsonObject,
    member_object, blob_roundtrip]

theorem check_fields (entry : EntryId) (spec : String) (input output : BlobRef)
    (accept full : Bool) (verification : CheckVerification) :
    let result := answerResultValue (.check entry spec input output accept full verification)
    field result "entry" = entryValue entry ∧ textAt result "spec_id" = spec ∧
    field result "input" = blobValue input ∧
    field (field result "output") "blob" = blobValue output ∧
    (textAt result "verdict" == "accept") = accept ∧ (textAt result "coverage" == "full") = full ∧
    field result "verification" = verificationValue verification := by
  cases accept <;> cases full <;>
    simp [answerResultValue, field, textAt, jsonObject, member_object]

theorem witness_check {world : World} {state : State} {effect : Value} {address : AddressMap}
    {audit : Audit} {answer : Answer} {entry : EntryId} {spec : String} {input output : BlobRef}
    {accept full : Bool} {verification : CheckVerification} {receiptRef : AnyRecordRef}
    {receipt : Value} (command : textAt effect "command" = "check-answer")
    (stored : LookupStored world effect address audit answer)
    (result : answer.result = .check entry spec input output accept full verification)
    (receiptField : field effect "receipt" = refValue receiptRef)
    (receiptKind : receiptRef.kind = .deliveryReceipt)
    (receiptStored : world.records receiptRef = some receipt) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.check ⟨audit.context, answer.basis, answer.basis.catalog, entry, spec, input, output,
        accept, full, verification, receipt⟩, ⟨answer.atMs, [.candidate answer.id]⟩) := by
  obtain ⟨answerRef, recorded⟩ := stored.record
  obtain ⟨resultField, basisField, atField, idField⟩ := answer_fields address answer
  obtain ⟨entryField, specField, inputField, outputField, verdict, coverage, verificationField⟩ :=
    check_fields entry spec input output accept full verification
  unfold Fvapi.Store.Startup.witness
  rw [command]
  simp only [stored.context, recorded, resultField, basisField, atField, idField, result,
    receiptField, record_ref receiptKind receiptStored, entryField, specField, inputField,
    outputField, verdict, coverage, verificationField, verification_roundtrip, blob_roundtrip,
    entry_roundtrip, basis_roundtrip, basis_catalog, bind, Except.bind, pure, Except.pure]

/-- The authority extractor returns exactly the checked history's items whenever the full
`historyItems?` check succeeds (it makes the same head/root/directory steps, minus checks). -/
theorem historyValues_of_items {state : State} {world : World} {head : Value} {stream : Stream}
    {items : List Value} (checked : historyItems? state world head stream = some items) :
    Fvapi.Store.Startup.historyValues world head stream = .ok items := by
  unfold historyItems? historyHead? at checked
  unfold Fvapi.Store.Startup.historyValues
  by_cases headLocal : HeadLocal head
  case neg => simp [headLocal] at checked
  by_cases empty : numberAt head "count" = 0
  · simp only [headLocal, empty, not_true_eq_false, ↓reduceIte] at checked ⊢
    simp at checked
    simp [checked, pure, Except.pure]
  · rcases root : historyRef? (field head "root") with _ | ref
    · simp [headLocal, empty, root] at checked
    rcases found : directoryAt? 6 world stream ref with _ | directory
    · simp [headLocal, empty, root, found] at checked
    have flattened : directory.flatten.flatMap (blockItems world) = items := by
      simp only [headLocal, empty, not_true_eq_false, ↓reduceIte, root, found, Option.bind, bind]
        at checked
      split at checked
      all_goals simp_all
      obtain ⟨-, rfl⟩ := ‹_ ∧ _›
      simpa using checked
    simp [headLocal, empty, found, flattened, Fvapi.Store.Startup.required, bind, Except.bind,
      pure, Except.pure]

theorem row_state_roundtrip (state : RowState) :
    DevCommand.rowState (rowStateName state) = some state := by
  cases state <;> rfl

theorem row_fields (address : AddressMap) (head : Value) (row : Row) :
    textAt (rowValue address head row) "id" = row.id ∧
    textAt (rowValue address head row) "state" = rowStateName row.state ∧
    numberAt (rowValue address head row) "updated_ms" = row.updated ∧
    (member (rowValue address head row) "resolved").map (fun supplied =>
        textAt supplied "statement") = row.resolved.map Resolved.statement ∧
    (member (rowValue address head row) "entry").map DevCommand.entry = row.entry ∧
    DevCommand.optionalString (rowValue address head row) "reason" = row.reason := by
  rcases row with ⟨caller, id, revision, origin, state, count, resolved, attempts, entry, reason,
    seq, updated⟩
  cases resolved <;> cases entry <;> cases reason <;>
    simp [rowValue, optionalValue, textAt, numberAt, jsonObject, member_object,
      DevCommand.optionalString, Value.asStr?, entry_roundtrip]

/-- row-update: the stored new row + audit give back the update; the resolution is retained,
absent, or the first supplied one at this command's audit ordinal. -/
theorem witness_update {world : World} {state : State} {effect : Value} {address : AddressMap}
    {auditRef content rowRef : AnyRecordRef} {audit : Audit} {head : Value} {row old : Row}
    {attemptRef : Option Value} {attempt : Option Attempt}
    (command : textAt effect "command" = "row-update")
    (caller : textAt effect "caller_id" = audit.context.actor.caller)
    (request : field effect "request" = refValue auditRef)
    (auditKind : auditRef.kind = .requestRecord)
    (stored : world.records auditRef = some (auditValue content audit))
    (contentKind : content.kind = .requestContent)
    (contentStored : world.records content = some audit.context.content)
    (rowField : field effect "row" = refValue rowRef) (rowKind : rowRef.kind = .rowRevision)
    (rowStored : world.records rowRef = some (rowValue address head row))
    (latest : latestRow state audit.context.actor.caller row.id = some old)
    (appended : Fvapi.Store.Startup.appendedAttempt world old (rowValue address head row) =
      .ok attemptRef)
    (attempted : Fvapi.Store.Startup.attemptAt world attemptRef = .ok attempt) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.update ⟨audit.context, old.id, old.revision, audit.route, row.state,
        (match old.resolved with
         | some retained => some retained
         | none => row.resolved.map fun r => ⟨r.statement, state.counters.request + 1⟩),
        row.entry, row.reason, attempt⟩, ⟨row.updated, []⟩) := by
  obtain ⟨idField, stateField, updatedField, resolvedField, entryField, reasonField⟩ :=
    row_fields address head row
  have route : textAt (auditValue content audit) "route" = audit.route := by
    simp [auditValue, textAt, jsonObject, member_object]
  unfold Fvapi.Store.Startup.witness
  rw [command, caller]
  simp only [contextOf_audit request auditKind stored contentKind contentStored, rowField,
    record_ref rowKind rowStored, idField, latest, Fvapi.Store.Startup.required, appended,
    attempted, request, record_ref auditKind stored, route, stateField, row_state_roundtrip,
    entryField, reasonField, updatedField, bind, Except.bind, pure, Except.pure]
  congr 3
  cases old.resolved with
  | some retained => rfl
  | none =>
    have := congrArg (Option.map (fun statement : String =>
      (⟨statement, state.counters.request + 1⟩ : Resolved))) resolvedField
    simpa [Option.map_map, Function.comp_def] using this

/-- admit's shared stored facts: context audit, entry revision + admission receipt records. -/
structure AdmitStored (world : World) (effect : Value) (audit : Audit) (payload receipt : Value) :
    Prop where
  request : ∃ auditRef content, field effect "request" = refValue auditRef ∧
    auditRef.kind = .requestRecord ∧ world.records auditRef = some (auditValue content audit) ∧
    content.kind = .requestContent ∧ world.records content = some audit.context.content
  entry : ∃ entryRef, field effect "entry" = refValue entryRef ∧ entryRef.kind = .entryRevision ∧
    world.records entryRef = some payload
  receipt : ∃ receiptRef, field effect "receipt" = refValue receiptRef ∧
    receiptRef.kind = .admissionReceipt ∧ world.records receiptRef = some receipt

theorem witness_admit_rowless {world : World} {state : State} {effect : Value} {audit : Audit}
    {payload receipt : Value} (command : textAt effect "command" = "admit")
    (stored : AdmitStored world effect audit payload receipt)
    (rowless : member effect "row" = none) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.admit ⟨audit.context, ⟨⟨textAt payload "id", numberAt payload "revision"⟩, payload⟩,
        latestEntryRevision state (textAt payload "id"), receipt, none, none⟩,
        ⟨numberAt payload "admitted_ms", []⟩) := by
  obtain ⟨_, _, request, auditKind, auditStored, contentKind, contentStored⟩ := stored.request
  obtain ⟨entryRef, entryField, entryKind, entryStored⟩ := stored.entry
  obtain ⟨receiptRef, receiptField, receiptKind, receiptStored⟩ := stored.receipt
  unfold Fvapi.Store.Startup.witness
  rw [command]
  simp only [contextOf_audit request auditKind auditStored contentKind contentStored, entryField,
    record_ref entryKind entryStored, receiptField, record_ref receiptKind receiptStored, rowless,
    bind, Except.bind, pure, Except.pure]

theorem witness_admit_row {world : World} {state : State} {effect : Value} {audit : Audit}
    {payload receipt rowPayload : Value} {rowRef : AnyRecordRef} {old : Row}
    {attemptRef : Option Value} {attempt : Option Attempt}
    (command : textAt effect "command" = "admit")
    (stored : AdmitStored world effect audit payload receipt)
    (rowMember : member effect "row" = some (refValue rowRef))
    (rowKind : rowRef.kind = .rowRevision) (rowStored : world.records rowRef = some rowPayload)
    (latest : latestRow state (textAt effect "caller_id") (textAt rowPayload "id") = some old)
    (appended : Fvapi.Store.Startup.appendedAttempt world old rowPayload = .ok attemptRef)
    (attempted : Fvapi.Store.Startup.attemptAt world attemptRef = .ok attempt) :
    Fvapi.Store.Startup.witness state world effect =
      .ok (.admit ⟨audit.context, ⟨⟨textAt payload "id", numberAt payload "revision"⟩, payload⟩,
        latestEntryRevision state (textAt payload "id"), receipt, some (old.id, old.revision),
        attempt⟩, ⟨numberAt payload "admitted_ms", []⟩) := by
  obtain ⟨_, _, request, auditKind, auditStored, contentKind, contentStored⟩ := stored.request
  obtain ⟨entryRef, entryField, entryKind, entryStored⟩ := stored.entry
  obtain ⟨receiptRef, receiptField, receiptKind, receiptStored⟩ := stored.receipt
  unfold Fvapi.Store.Startup.witness
  rw [command]
  simp only [contextOf_audit request auditKind auditStored contentKind contentStored, entryField,
    record_ref entryKind entryStored, receiptField, record_ref receiptKind receiptStored,
    rowMember, record_ref rowKind rowStored, latest, Fvapi.Store.Startup.required, appended,
    attempted, bind, Except.bind, pure, Except.pure]

end FvapiProof.Store.StartupProject
