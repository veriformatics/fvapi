import FvapiProof.Lookup.Forms
import FvapiProof.Lookup.Ranked
import FvapiProof.StoreNative.ReadRoot
import FvapiProof.Store.ServeForm

/-! What a plan puts on record (`Fvapi.Lookup.plan`; contract `docs/contracts/U5-lookup.md` L4, L6,
L9): its command has its form, what comes with a hit's = the record of its offer. -/
namespace FvapiProof.Lookup.Record

open Fvapi.Json (Value)
open FvapiSpec.Store FvapiSpec.StoreServe FvapiSpec.Lookup FvapiSpec.Store.Formats
open FvapiSpec.StoreModel (toBytes toKeys toEntry toEntryId toState)
open FvapiProof.Lookup.Forms

/-! ## Fields of a record -/

theorem has {fields : List Field} {value : Value} (shape : Denotes (.record fields) value)
    {name : String} {schema : Schema} (included : (name, true, schema) ∈ fields) :
    member value name = some (field value name) ∧ Denotes schema (field value name) := by
  obtain ⟨child, found, good⟩ := FvapiProof.Store.SnapshotLocal.required_present shape included
  have is : field value name = child := by simp only [field, found, Option.getD_some]
  rw [is]
  exact ⟨found, good⟩

theorem text_back {value : Value} {name text : String} (is : field value name = .str text) :
    textAt value name = text := by
  unfold field at is
  unfold textAt
  cases found : member value name with
  | none => rw [found] at is; cases is
  | some child => rw [found, Option.getD_some] at is; rw [is]

theorem number_back {value : Value} {name : String} {n : Int} (is : field value name = .int n) :
    numberAt value name = n.toNat := by
  unfold field at is
  unfold numberAt
  cases found : member value name with
  | none => rw [found] at is; cases is
  | some child => rw [found, Option.getD_some] at is; rw [is]

theorem token_text {value : Value} (good : Denotes (atom .token) value) : ∃ text,
    value = .str text ∧ Between 1 128 text := by
  cases value with
  | str text => exact ⟨text, rfl, good.1⟩
  | null | bool _ | int _ | arr _ | obj _ => cases good

theorem number_value {value : Value} (good : Denotes (atom .number) value) : ∃ n : Nat,
    value = .int n ∧ n ≤ maxNumber := by
  cases value with
  | int n =>
    obtain ⟨low, high⟩ := good
    exact ⟨n.toNat, by rw [Int.toNat_of_nonneg low], by omega⟩
  | null | bool _ | str _ | arr _ | obj _ => cases good

theorem positive_value {value : Value} (good : Denotes (atom .positive) value) : ∃ n : Nat,
    value = .int n ∧ 1 ≤ n ∧ n ≤ maxNumber := by
  cases value with
  | int n =>
    obtain ⟨low, high⟩ := good
    exact ⟨n.toNat, by rw [Int.toNat_of_nonneg (by omega)], by omega, by omega⟩
  | null | bool _ | str _ | arr _ | obj _ => cases good

theorem hash_text {value : Value} (good : Denotes (atom .sha256) value) : ∃ text,
    value = .str text ∧ Hex 64 text := by
  cases value with
  | str text => exact ⟨text, rfl, good⟩
  | null | bool _ | int _ | arr _ | obj _ => cases good

theorem number_denotes {n : Nat} (small : n ≤ maxNumber) : Denotes (atom .number) (.int n) :=
  ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr small⟩

theorem positive_denotes {n : Nat} (some' : 1 ≤ n) (small : n ≤ maxNumber) :
    Denotes (atom .positive) (.int n) := ⟨by omega, Int.ofNat_le.mpr small⟩

/-! ## References -/

theorem blob_valid {value : Value} (shape : Denotes blobSchema value) : (blobAt value).Valid := by
  obtain ⟨text, isText, hex⟩ := hash_text (has shape (List.mem_of_getElem? (i := 0) rfl)).2
  obtain ⟨n, isNumber, small⟩ := number_value (has shape (List.mem_of_getElem? (i := 1) rfl)).2
  exact ⟨by rw [blobAt, text_back isText]; exact hex,
    by rw [blobAt, number_back isNumber]; exact small⟩

theorem blob_denotes {reference : BlobRef} (valid : reference.Valid) :
    Denotes blobSchema (blobValue reference) := by
  let names := ["sha256", "bytes"]
  exact object_denotes names names rfl rfl (by decide) (by decide) <|
    with_field ((at_name _ _).trans rfl) valid.1 <|
    with_field ((at_name _ _).trans rfl) (number_denotes valid.2) trivial

theorem ref_valid {kind : Kind} {value : Value} (shape : Denotes (refSchema kind) value) :
    (recordAt kind value).Valid := by
  obtain ⟨text, isText, hex⟩ := hash_text (has shape (List.mem_of_getElem? (i := 1) rfl)).2
  obtain ⟨n, isNumber, some', small⟩ :=
    positive_value (has shape (List.mem_of_getElem? (i := 2) rfl)).2
  exact ⟨by rw [recordAt, text_back isText]; exact hex,
    by rw [recordAt, number_back isNumber]; exact some',
    by rw [recordAt, number_back isNumber]; exact small⟩

theorem ref_denotes {kind : Kind} {reference : AnyRecordRef} (is : reference.kind = kind)
    (valid : reference.Valid) : Denotes (refSchema kind) (refValue reference) := by
  subst is
  let names := ["kind", "sha256", "bytes"]
  exact object_denotes names names rfl rfl (by decide) (by decide) <|
    with_field ((at_name _ _).trans rfl) (show kindName _ = kindName _ from rfl) <|
    with_field ((at_name _ _).trans rfl) valid.1 <|
    with_field ((at_name _ _).trans rfl) (positive_denotes valid.2.1 valid.2.2) trivial

theorem entry_denotes {identity : EntryId} (valid : entryIdValid identity) :
    Denotes entrySchema (entryValue identity) := by
  let names := ["id", "revision"]
  exact object_denotes names names rfl rfl (by decide) (by decide) <|
    with_field ((at_name _ _).trans rfl) valid.1 <|
    with_field ((at_name _ _).trans rfl) (positive_denotes valid.2.1 valid.2.2) trivial

theorem ref_fits {d : Nat} {reference : AnyRecordRef} (valid : reference.Valid) :
    Fits (d + 1) (refValue reference) := by
  refine object_fits ["kind", "sha256", "bytes"] rfl (by decide) (by decide) fun given inside => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl
  · exact fits_str (by cases reference.kind <;> decide)
  · exact fits_str (by rw [valid.1.1]; decide)
  · exact fits_int valid.2.2

theorem entry_fits {d : Nat} {identity : EntryId} (valid : entryIdValid identity) :
    Fits (d + 1) (entryValue identity) := by
  refine object_fits ["id", "revision"] rfl (by decide) (by decide) fun given inside => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact fits_str (Nat.le_trans valid.1.1.2 (by decide))
  · exact fits_int valid.2.2

/-! ## Who asks -/

/-- What a command's context says (V04a). -/
structure Sent (context : Value) : Prop where
  caller : Denotes (atom .token) (field (field context "actor") "caller_id")
  principal : Denotes (atom .token) (field (field context "actor") "principal")
  credential : Denotes (atom .token) (field (field context "actor") "credential_id")
  scope : Denotes blobSchema (field (field context "actor") "scope")
  policy : Denotes blobSchema (field (field context "actor") "policy")
  received : Denotes (atom .number) (field context "received_ms")
  content : Denotes (refSchema .requestContent) (field context "content")

theorem sent {context : Value} (shape : Denotes contextSchema context) : Sent context := by
  have actor := (has shape (List.mem_of_getElem? (i := 0) rfl)).2
  exact ⟨(has actor (List.mem_of_getElem? (i := 0) rfl)).2,
    (has actor (List.mem_of_getElem? (i := 1) rfl)).2,
    (has actor (List.mem_of_getElem? (i := 2) rfl)).2,
    (has actor (List.mem_of_getElem? (i := 3) rfl)).2,
    (has actor (List.mem_of_getElem? (i := 4) rfl)).2,
    (has shape (List.mem_of_getElem? (i := 1) rfl)).2,
    (has shape (List.mem_of_getElem? (i := 2) rfl)).2⟩

theorem token_kept {value : Value} {name : String}
    (good : Denotes (atom .token) (field value name)) :
    Denotes (atom .token) (.str (textAt value name)) := by
  obtain ⟨text, is, -⟩ := token_text good
  rw [text_back is, ← is]
  exact good

theorem number_kept {value : Value} {name : String}
    (good : Denotes (atom .number) (field value name)) : numberAt value name ≤ maxNumber := by
  obtain ⟨n, is, small⟩ := number_value good
  rw [number_back is]
  exact small

/-! ## The audit that a hit or a check owes -/

/-- What it says of the request. -/
def audited (context : Value) (route outcome : String) : Value :=
  auditValue (recordAt .requestContent (field context "content"))
    ⟨0, ⟨actorAt (field context "actor"), numberAt context "received_ms", .null⟩, route, 200,
      outcome⟩

theorem owed {command : Value} (hit : textAt command "type" = "lookup-hit") :
    owedAudit command = some (FvapiSpec.Json.canonical
      (makeEnvelope .requestRecord (audited (field command "context") "lookup" "hit"))) := by
  unfold owedAudit
  rw [hit]
  rfl

theorem owed_check {command : Value} (check : textAt command "type" = "check-answer") :
    owedAudit command = some (FvapiSpec.Json.canonical (makeEnvelope .requestRecord
      (audited (field command "context") "check"
        (if textAt (field command "verification") "status" = "failed" then "verification_failed"
          else textAt command "verdict")))) := by
  unfold owedAudit
  rw [check]
  rfl

theorem route_named {route : String} (known : route ∈ Fvapi.Store.routeNames) :
    Denotes (enumeration routeNames) (.str route) :=
  (FvapiProof.Store.Formats.schema_exact (Fvapi.Store.enumeration Fvapi.Store.routeNames) _).mp
    (by revert route; decide)

theorem outcome_named {outcome : String} (known : outcome ∈ Fvapi.Store.outcomeNames) :
    Denotes (enumeration outcomeNames) (.str outcome) :=
  (FvapiProof.Store.Formats.schema_exact (Fvapi.Store.enumeration Fvapi.Store.outcomeNames) _).mp
    (by revert outcome; decide)

theorem audited_denotes {context : Value} (sent : Sent context) {route_ outcome_ : String}
    (route : Denotes (enumeration routeNames) (.str route_))
    (outcome : Denotes (enumeration outcomeNames) (.str outcome_)) :
    Denotes auditPayload (audited context route_ outcome_) := by
  let names := ["caller_id", "principal", "credential_id", "scope", "policy", "route",
    "received_ms", "status", "outcome", "retention", "content"]
  have retention : Denotes (enumeration ["retained", "content_free"]) (.str "retained") :=
    .inl rfl
  exact object_denotes names names rfl rfl (by decide) (by decide) <|
    with_field ((at_name _ _).trans rfl) (token_kept sent.caller) <|
    with_field ((at_name _ _).trans rfl) (token_kept sent.principal) <|
    with_field ((at_name _ _).trans rfl) (token_kept sent.credential) <|
    with_field ((at_name _ _).trans rfl) (blob_denotes (blob_valid sent.scope)) <|
    with_field ((at_name _ _).trans rfl) (blob_denotes (blob_valid sent.policy)) <|
    with_field ((at_name _ _).trans rfl) route <|
    with_field ((at_name _ _).trans rfl) (number_denotes (number_kept sent.received)) <|
    with_field ((at_name _ _).trans rfl) (number_denotes (n := 200) (by decide)) <|
    with_field ((at_name _ _).trans rfl) outcome <|
    with_field ((at_name _ _).trans rfl) retention <|
    with_field ((at_name _ _).trans rfl) (ref_denotes (kind := .requestContent) rfl
      (ref_valid sent.content)) trivial

/-! ## The offer -/

theorem scalars {fields : List Field} (all : ∀ field ∈ fields, field.2.2 matches .scalar _) :
    ∀ field ∈ fields, ∃ kind, field.2.2 = .scalar kind := by
  intro field inside
  have is := all field inside
  cases schema : field.2.2 with
  | scalar kind => exact ⟨kind, rfl⟩
  | array _ _ _ | record _ | union _ | object => rw [schema] at is; cases is

theorem blob_flat {d : Nat} {value : Value} (shape : Denotes blobSchema value)
    (fits : Fits d value) : Fits 1 value :=
  scalars_flat (fields := [required "sha256" (atom .sha256), required "bytes" (atom .number)])
    (fun field inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl <;> exact ⟨_, rfl⟩) shape fits

variable {context admission : Value} {entry : Entry} {reference : AnyRecordRef} {more : List Value}

theorem offer_admissible (sent : Sent context) (named : entryIdValid entry.identity)
    (held : PayloadAdmissible .entryRevision entry.payload)
    (taken : PayloadAdmissible .admissionReceipt admission)
    (kind : reference.kind = .requestRecord) (valid : reference.Valid) (few : more.length ≤ 1)
    (blobs : ∀ value ∈ more, Denotes blobSchema value) :
    PayloadAdmissible .deliveryReceipt (offer context entry admission reference more) := by
  have archive := (has held.1 (List.mem_of_getElem? (i := 12) rfl)).2
  have terms := (has held.1 (List.mem_of_getElem? (i := 11) rfl)).2
  have profile := (has taken.1 (List.mem_of_getElem? (i := 4) rfl)).2
  refine ⟨object_denotes ["event", "request", "entry", "offered", "terms", "profile", "caller_id",
      "principal", "credential_id", "scope", "policy", "at_ms"]
    ["caller_id", "event", "request", "answer", "entry", "offered", "terms", "profile",
      "principal", "credential_id", "scope", "policy", "at_ms"] rfl rfl (by decide) (by decide) ?_,
    trivial⟩
  exact with_field ((at_name _ _).trans rfl) sent.caller <|
    with_field ((at_name _ _).trans rfl) (show "reference_issued" = "reference_issued" from rfl) <|
    with_field ((at_name _ _).trans rfl) (ref_denotes kind valid) <|
    without_field ((at_name _ _).trans rfl) <|
    with_field ((at_name _ _).trans rfl) (entry_denotes named) <|
    with_field (schema := .array 1 2 blobSchema) ((at_name _ _).trans rfl)
      ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ few, fun value inside =>
        (List.mem_cons.mp inside).elim (· ▸ archive) (blobs value)⟩ <|
    with_field ((at_name _ _).trans rfl) terms <|
    with_field ((at_name _ _).trans rfl) profile <|
    with_field ((at_name _ _).trans rfl) sent.principal <|
    with_field ((at_name _ _).trans rfl) sent.credential <|
    with_field ((at_name _ _).trans rfl) sent.scope <|
    with_field ((at_name _ _).trans rfl) sent.policy <|
    with_field ((at_name _ _).trans rfl) sent.received trivial

theorem offer_fits (sent : Sent context) (asked : Fits 32 context)
    (named : entryIdValid entry.identity)
    (held : PayloadAdmissible .entryRevision entry.payload) (payload : Fits 31 entry.payload)
    (receipt : Fits 31 admission) (valid : reference.Valid) (small : ∀ value ∈ more, Fits 1 value) :
    Fits 31 (offer context entry admission reference more) := by
  have archive := (has held.1 (List.mem_of_getElem? (i := 12) rfl)).2
  have actor := field_fits "actor" asked
  obtain ⟨n, received, little⟩ := number_value sent.received
  refine object_fits ["event", "request", "entry", "offered", "terms", "profile", "caller_id",
    "principal", "credential_id", "scope", "policy", "at_ms"] rfl (by decide) (by decide)
    fun given inside => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fits_str (by decide)
  · exact ref_fits valid
  · exact entry_fits named
  · exact (list_fits (d := 1) fun value inside => (List.mem_cons.mp inside).elim
      (· ▸ blob_flat archive (field_fits "archive" payload)) (small value)).wider (by decide)
  · exact field_fits "terms" payload
  · exact field_fits "profile" receipt
  · exact field_fits "caller_id" actor
  · exact field_fits "principal" actor
  · exact field_fits "credential_id" actor
  · exact field_fits "scope" actor
  · exact field_fits "policy" actor
  · show Fits 30 (field context "received_ms")
    rw [received]
    exact fits_int little

/-! ## The command -/

theorem maybe_field {name : String} {schema : Schema} {rest : List Field} {value : Value}
    {child : Option Value} (is : member value name = child)
    (good : ∀ value ∈ child, Denotes schema value) (after : FieldsDenote rest value) :
    FieldsDenote ((name, false, schema) :: rest) value := by
  cases child with
  | none => exact without_field is after
  | some child => exact with_field is (good child rfl) after

private theorem one_name {α : Type} (name : String) (f : α → Value) (given : Option α) :
    ((Fvapi.Store.optionalValue name f given).map Prod.fst).Sublist [name] := by
  cases given with
  | none => exact List.nil_sublist _
  | some _ => exact List.Sublist.refl _

theorem keys_denotes {keys : Fvapi.Store.Keys} (valid : (toKeys keys).Valid) :
    Denotes keysSchema (Fvapi.Store.keysValue keys) := by
  obtain ⟨spec, artifact, statement⟩ := keys
  obtain ⟨specs, artifacts, statements⟩ := valid
  let names := ["spec_id", "artifact_sha256", "statement_digest"]
  have few : ((Fvapi.Store.optionalValue "spec_id" Value.str spec ++
      Fvapi.Store.optionalValue "artifact_sha256" Value.str artifact ++
      Fvapi.Store.optionalValue "statement_digest" Value.str statement).map Prod.fst).Sublist
        names := by
    simp only [List.map_append]
    exact ((one_name _ _ _).append (one_name _ _ _)).append (one_name _ _ _)
  have texts : ∀ {kind : Scalar} {given : Option String}, (∀ text ∈ given,
      ScalarDenotes kind (.str text)) → ∀ value ∈ given.map Value.str,
        Denotes (atom kind) value := by
    intro kind given all value inside
    obtain ⟨text, there, rfl⟩ := Option.map_eq_some_iff.mp inside
    exact all text there
  refine object_denotes _ names rfl rfl (few.nodup (by decide)) few.subset ?_
  exact maybe_field (child := spec.map Value.str) ((at_name _ _).trans (by
      cases spec <;> cases artifact <;> cases statement <;> rfl)) (texts specs) <|
    maybe_field (child := artifact.map Value.str) ((at_name _ _).trans (by
      cases spec <;> cases artifact <;> cases statement <;> rfl))
      (texts (kind := .sha256) artifacts) <|
    maybe_field (child := statement.map Value.str) ((at_name _ _).trans (by
      cases spec <;> cases artifact <;> cases statement <;> rfl)) (texts statements) trivial

variable {ask : Fvapi.Lookup.Ask} {state : Fvapi.Store.State}

/-- The numbers of the state that a command is made over. -/
structure Based (state : Fvapi.Store.State) : Prop where
  store : Hex 32 state.store
  generation : state.generation ≤ maxNumber
  operation : state.counters.operation ≤ maxNumber
  catalog : state.counters.catalog ≤ maxNumber

theorem based (valid : (toState state).Valid) : Based state :=
  have counts := valid.2.2.2.2.1
  ⟨valid.1, valid.2.1,
    counts ("operation", state.counters.operation) (List.mem_of_getElem? (i := 0) rfl),
    counts ("catalog", state.counters.catalog) (List.mem_of_getElem? (i := 4) rfl)⟩

/-- A plan's keys, + the state that it is made over. -/
structure Placed (ask : Fvapi.Lookup.Ask) (state : Fvapi.Store.State) : Prop
    extends Based state where
  context : Denotes contextSchema ask.context
  keys : (toKeys ask.keys).Valid

theorem placed (proper : Proper ask) (valid : (toState state).Valid) : Placed ask state :=
  ⟨based valid, proper.context.1, proper.keys⟩

theorem basis_denotes (based : Based state) : Denotes sentBasisSchema (.object
    [("store_id", .str state.store), ("generation", .int state.generation),
      ("operation", .int state.counters.operation),
      ("catalog_revision", .int state.counters.catalog)]) :=
  object_denotes ["store_id", "generation", "operation", "catalog_revision"]
    ["store_id", "generation", "operation", "decision_operation", "catalog_revision"] rfl rfl
    (by decide) (by decide) <|
    with_field ((at_name _ _).trans rfl) based.store <|
    with_field ((at_name _ _).trans rfl) (number_denotes based.generation) <|
    with_field ((at_name _ _).trans rfl) (number_denotes based.operation) <|
    without_field ((at_name _ _).trans rfl) <|
    with_field ((at_name _ _).trans rfl) (number_denotes based.catalog) trivial

theorem miss_formed (placed : Placed ask state) : ∃ schema,
    commandSchema (missCommand ask state) = some schema ∧
      Denotes schema (missCommand ask state) := by
  refine ⟨_, by rw [commandSchema, miss_type]; rfl, ?_⟩
  let names := ["type", "context", "keys", "basis", "expected_catalog_revision"]
  exact object_denotes names names rfl rfl (by decide) (by decide) <|
    with_field ((at_name _ _).trans rfl) (show "lookup-miss" = "lookup-miss" from rfl) <|
    with_field ((at_name _ _).trans rfl) placed.context <|
    with_field ((at_name _ _).trans rfl) (keys_denotes placed.keys) <|
    with_field ((at_name _ _).trans rfl) (basis_denotes placed.toBased) <|
    with_field ((at_name _ _).trans rfl) (number_denotes placed.catalog) trivial

theorem hit_formed (placed : Placed ask state) {first : Fvapi.Store.EntryId}
    (named : entryIdValid (toEntryId first)) {reference : AnyRecordRef}
    (kind : reference.kind = .deliveryReceipt) (valid : reference.Valid) : ∃ schema,
      commandSchema (hitCommand ask state first (refValue reference)) = some schema ∧
        Denotes schema (hitCommand ask state first (refValue reference)) := by
  refine ⟨_, by rw [commandSchema, hit_type]; rfl, ?_⟩
  exact object_denotes ["issuance", "type", "entry", "context", "keys", "basis",
      "expected_catalog_revision"]
    ["type", "context", "keys", "basis", "expected_catalog_revision", "entry", "issuance"] rfl rfl
    (by decide) (by decide) <|
    with_field ((at_name _ _).trans rfl) (show "lookup-hit" = "lookup-hit" from rfl) <|
    with_field ((at_name _ _).trans rfl) placed.context <|
    with_field ((at_name _ _).trans rfl) (keys_denotes placed.keys) <|
    with_field ((at_name _ _).trans rfl) (basis_denotes placed.toBased) <|
    with_field ((at_name _ _).trans rfl) (number_denotes placed.catalog) <|
    with_field ((at_name _ _).trans rfl) (entry_denotes named) <|
    with_field ((at_name _ _).trans rfl) (ref_denotes kind valid) trivial

/-! ## What the store holds of an entry -/

theorem once_same {α β : Type} {f : α → β} : ∀ {all : List α}, (all.map f).Nodup →
    ∀ {a b : α}, a ∈ all → b ∈ all → f a = f b → a = b
  | [], _, _, _, one, _, _ => nomatch one
  | head :: rest, once, a, b, one, two, same => by
    simp only [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp one with rfl | first
    · rcases List.mem_cons.mp two with rfl | second
      · rfl
      · exact absurd (same ▸ List.mem_map_of_mem second) once.1
    · rcases List.mem_cons.mp two with rfl | second
      · exact absurd (List.mem_map.mpr ⟨a, first, same⟩) once.1
      · exact once_same once.2 first second same

section Kept

open FvapiProof.Store.SnapshotCollections (entry_logical logical_stored)

variable {hash : Hash} {limits : Limits} {S : State} {A : AddressMap} {W : World}
  {r : RecordRef .generation}

/-- An object of the state, as it is stored. -/
theorem kept (rep : Representation hash limits S A W r) {logical : LogicalRef}
    (inside : logical ∈ logicalRefs S) : ∃ payload, Meaning S A W logical (A logical) payload ∧
      PayloadAdmissible (A logical).kind payload ∧ Fits 31 payload := by
  obtain ⟨payload, means⟩ := rep.2.2.2.2.2.1 logical
    (FvapiProof.Store.StartupCongruence.logical_root rep.2.1.1 inside)
  obtain ⟨-, bytes, -, -, -, other, found, envelope, generic, -, is, admissible⟩ :=
    logical_stored rep inside
  obtain rfl : other = payload := Option.some.inj (found.symm.trans means.2.1)
  exact ⟨other, means, admissible, is ▸ field_fits "payload" (fits_valid.mpr generic.2.1)⟩

/-- An entry has a name + a payload of its form, + it was admitted. -/
theorem entry_kept (rep : Representation hash limits S A W r) {entry : Entry}
    (inside : entry ∈ S.entries) : entryIdValid entry.identity ∧
      PayloadAdmissible .entryRevision entry.payload ∧ Fits 31 entry.payload ∧
      ∃ admission, (entry.identity, admission) ∈ S.admissions ∧
        W.records (A (.admission entry.identity)) = some admission ∧
        Stored hash W (.record (A (.admission entry.identity))) ∧
        PayloadAdmissible .admissionReceipt admission ∧ Fits 31 admission := by
  have valid := rep.2.1.1
  have formed := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 entry inside
  have payload : Fits 31 entry.payload := by
    obtain ⟨payload, means, -, fits⟩ := kept rep (entry_logical inside)
    obtain ⟨-, -, -, other, among, named, is, -⟩ := means
    rw [← once_same valid.2.2.2.2.2.2.2.2.1 among inside named, ← is]
    exact fits
  obtain ⟨receipt, taken⟩ :=
    FvapiProof.Store.StartupCongruence.replay_admitted rep.2.2.1 entry inside
  have logical : LogicalRef.admission entry.identity ∈ logicalRefs S := by
    simp only [logicalRefs, List.mem_append, List.mem_map]
    exact .inl (.inl (.inr ⟨_, taken, rfl⟩))
  obtain ⟨admission, means, admissible, fits⟩ := kept rep logical
  obtain ⟨-, found, kind, held⟩ := means
  exact ⟨formed.1, formed.2.1, payload, admission, held, found, logical_stored rep logical,
    kind ▸ admissible, fits⟩

end Kept

/-! ## The record of a hit's offer -/

open FvapiSpec.StoreModel (toAddress toLogicalRef)

variable {hash : Fvapi.Store.Hash} {root : Fvapi.Store.SealedRoot} {limits : Limits}
  {r : RecordRef .generation}

/-- A record of the store is read where its admission is. -/
theorem admission_read {entry : Fvapi.Store.Entry} {admission : Value}
    (found : (Convert.world root.data.world).records
      (toAddress root.data.address (.admission (toEntryId entry.identity))) = some admission)
    (stored : Stored (Convert.hash hash) (Convert.world root.data.world)
      (.record (toAddress root.data.address (.admission (toEntryId entry.identity)))))
    {snapshot : Value}
    (read : Fvapi.Store.logicalSnapshot root (.admission entry.identity) hash = .ok snapshot) :
    Fvapi.Store.field snapshot "payload" = admission := by
  have named : toAddress root.data.address (.admission (toEntryId entry.identity)) =
      Convert.record (root.data.address (.admission entry.identity)) := by
    show toAddress root.data.address (toLogicalRef (.admission entry.identity)) = _
    simp only [toAddress, FvapiSpec.StoreModel.logicalRefRoundTrip,
      FvapiProof.Store.Formats.model_record]
  rw [named] at found stored
  obtain ⟨payload, held, reads⟩ := FvapiProof.Store.Snapshot.recordSnapshotStored _ root.data
    (root.data.address (.admission entry.identity)) stored
  rw [FvapiProof.Store.Formats.hash_roundtrip_prod] at reads
  obtain rfl := Except.ok.inj (reads.symm.trans read)
  obtain rfl := Option.some.inj (held.symm.trans found)
  rw [← FvapiProof.Store.Formats.field_equal]
  simp only [field, at_json]
  rfl

/-- What comes with a command that owes an audit = the record of its offer, named by its bytes. -/
theorem receipt_offers (rep : Representation (Convert.hash hash) limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) r) (shape : HashShape hash)
    {context : Value} (shaped : Denotes contextSchema context) (asked : Fits 32 context)
    {entry : Fvapi.Store.Entry} (inside : toEntry entry ∈ (toState root.state).entries)
    {command : Value} {route outcome : String} (contexted : field command "context" = context)
    (owes : owedAudit command = some (FvapiSpec.Json.canonical
      (makeEnvelope .requestRecord (audited context route outcome))))
    (route_ : Denotes (enumeration routeNames) (.str route))
    (outcome_ : Denotes (enumeration outcomeNames) (.str outcome)) {more : List Value}
    (few : more.length ≤ 1) (blobs : ∀ value ∈ more, Denotes blobSchema value)
    (small : ∀ value ∈ more, Fits 1 value) {bytes : Fvapi.Store.Bytes}
    (wrote : Fvapi.Lookup.receipt hash root entry command more = .ok bytes) :
    entryIdValid (toEntryId entry.identity) ∧
    (Convert.record ⟨.deliveryReceipt, hash bytes, bytes.size⟩).Valid ∧
    ∃ audit admission, owedAudit command = some audit ∧
      (toEntryId entry.identity, admission) ∈ (toState root.state).admissions ∧
      RecordEncoding .deliveryReceipt (offer context (toEntry entry) admission
        ⟨.requestRecord, Convert.hash hash audit, audit.length⟩ more) (toBytes bytes) := by
  obtain ⟨named, held, payload, admission, among, found, stored, taken, fits⟩ :=
    entry_kept rep inside
  have asks := sent shaped
  have sized : ∀ {bytes : Fvapi.Store.Bytes} {kind : Kind} {payload : Value},
      toBytes bytes = FvapiSpec.Json.canonical (makeEnvelope kind payload) →
      Denotes (payloadSchema kind) payload →
      FvapiProof.Store.Formats.generationSchema (envelopeSchema (payloadSchema kind)) = true →
      recordBound kind ≤ maxNumber →
      ∀ kind, AnyRecordRef.Valid ⟨kind, Convert.digest (hash bytes), bytes.size⟩ := by
    intro bytes kind payload is good allowed small _
    obtain ⟨some', little⟩ := encoded_size good allowed small
    rw [← is, toBytes, ← FvapiProof.Bytes.size_toList] at some' little
    exact ⟨shape bytes little, some', little⟩
  obtain ⟨audit, audits, is⟩ := Option.map_eq_some_iff.mp
    ((FvapiProof.Store.ServeForm.audit_owed command).symm.trans owes)
  have request := sized is (audited_denotes asks route_ outcome_) (by decide) (by decide)
    .requestRecord
  have admissible := offer_admissible asks named held taken rfl request few blobs
  have small := offer_fits asks asked named held payload fits request small
  unfold Fvapi.Lookup.receipt at wrote
  rw [audits] at wrote
  dsimp only at wrote
  obtain ⟨snapshot, read, wrote⟩ := FvapiProof.Store.TierB.bind_eq_ok wrote
  have written : Fvapi.Store.encodeRecord .deliveryReceipt (offer context (toEntry entry)
      admission ⟨.requestRecord, Convert.digest (hash audit), audit.size⟩ more) = bytes := by
    cases wrote
    rw [admission_read found stored read, ← FvapiProof.Store.Formats.field_equal _ "context",
      contexted]
    unfold offer
    simp only [FvapiProof.Store.Formats.field_equal]
    rw [← FvapiProof.Store.Formats.ref_value_exact]
    rfl
  have text := FvapiProof.Store.Formats.encode_record_exact .deliveryReceipt
    (offer context (toEntry entry) admission
      ⟨.requestRecord, Convert.digest (hash audit), audit.size⟩ more)
  rw [written] at text
  refine ⟨named, sized text admissible.1 (by decide) (by decide) _, toBytes audit, admission,
    by rw [owes, is], among, ?_⟩
  rw [show (toBytes audit).length = audit.size from (FvapiProof.Bytes.size_toList audit).symm]
  exact text ▸ record_encoded admissible trivial small

/-- What comes with a hit's command. -/
theorem offered (rep : Representation (Convert.hash hash) limits (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world) r) (shape : HashShape hash)
    (proper : Proper ask) {entry : Fvapi.Store.Entry}
    (inside : toEntry entry ∈ (toState root.state).entries) {bytes : Fvapi.Store.Bytes}
    (wrote : Fvapi.Lookup.receipt hash root entry
      (commandOf ask root.state (hitOf entry.identity)) = .ok bytes) :
    entryIdValid (toEntryId entry.identity) ∧
    (Convert.record ⟨.deliveryReceipt, hash bytes, bytes.size⟩).Valid ∧
    ∃ offered, Offers (Convert.hash hash) ask.context [] (toState root.state) (toEntry entry)
      offered (hitCommand ask root.state entry.identity
        (Fvapi.Store.refValue ⟨.deliveryReceipt, hash bytes, bytes.size⟩)) (toBytes bytes) := by
  have context : field (commandOf ask root.state (hitOf entry.identity)) "context" =
      ask.context := by
    unfold commandOf hitOf
    rw [field, at_name]
    rfl
  have owes := owed (command := commandOf ask root.state (hitOf entry.identity))
    (by unfold commandOf hitOf; simp only [textAt, at_name]; rfl)
  rw [context] at owes
  obtain ⟨named, valid, audit, admission, same, among, written⟩ := receipt_offers rep shape
    proper.context.1 (fits_valid.mpr proper.context.2) inside context owes
    (route_named (by decide)) (outcome_named (by decide)) (Nat.zero_le _)
    (fun _ bad => by cases bad) (fun _ bad => by cases bad) wrote
  refine ⟨named, valid, _, audit, admission, ?_, among, rfl, written, ?_⟩
  · rw [← same, owes, owed (hit_type ..), field, (hit_common ..).context, Option.getD_some]
  · rw [field, hit_issuance, Option.getD_some, ← FvapiProof.Store.Formats.ref_value_exact,
      show (toBytes bytes).length = bytes.size from (FvapiProof.Bytes.size_toList bytes).symm]
    rfl

end FvapiProof.Lookup.Record
