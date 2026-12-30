import FvapiProof.Lookup.Settle
import FvapiProof.Store.ReadCell

/-! What a plan's command stands for at its turn (`FvapiSpec.StoreServe.commandAt`): the lookup of
its keys, its pick + the root it was made over, whatever state the turn comes to. -/
namespace FvapiProof.Lookup

open Fvapi.Json FvapiSpec.Store FvapiSpec.StoreServe FvapiSpec.Lookup
open FvapiSpec.StoreModel (toKeys toEntryId toState)
open FvapiProof.Store.ReadCell (object_member)

/-! ## A command's members -/

theorem at_name (fields : List (String × Value)) (name : String) :
    member (Value.object fields) name =
      (fields.find? fun field => field.1 == name).map Prod.snd := by
  rw [FvapiProof.Store.Formats.member_equal]
  exact object_member fields name

/-- What a plan writes into its command, whatever is particular to it. -/
structure Common (ask : Fvapi.Lookup.Ask) (state : Fvapi.Store.State) (command : Value) :
    Prop where
  context : member command "context" = some ask.context
  keys : member command "keys" = some (Fvapi.Store.keysValue ask.keys)
  basis : member command "basis" = some (.object [("store_id", .str state.store),
    ("generation", .int state.generation), ("operation", .int state.counters.operation),
    ("catalog_revision", .int state.counters.catalog)])
  expected : member command "expected_catalog_revision" = some (.int state.counters.catalog)

/-- A miss's command. -/
def missCommand (ask : Fvapi.Lookup.Ask) (state : Fvapi.Store.State) : Value :=
  commandOf ask state [("type", .str "lookup-miss")]

/-- A hit's, by its pick + the reference of its receipt. -/
def hitCommand (ask : Fvapi.Lookup.Ask) (state : Fvapi.Store.State) (first : Fvapi.Store.EntryId)
    (issuance : Value) : Value := commandOf ask state (("issuance", issuance) :: hitOf first)

variable (ask : Fvapi.Lookup.Ask) (state : Fvapi.Store.State) (first : Fvapi.Store.EntryId)
  (issuance : Value)

theorem miss_common : Common ask state (missCommand ask state) := by
  constructor <;> (unfold missCommand commandOf; rw [at_name]; rfl)

theorem hit_common : Common ask state (hitCommand ask state first issuance) := by
  constructor <;> (unfold hitCommand commandOf hitOf; rw [at_name]; rfl)

theorem miss_type : textAt (missCommand ask state) "type" = "lookup-miss" := by
  have at_ : member (missCommand ask state) "type" = some (.str "lookup-miss") := by
    unfold missCommand commandOf; rw [at_name]; rfl
  simp only [textAt, at_]

theorem hit_type : textAt (hitCommand ask state first issuance) "type" = "lookup-hit" := by
  have at_ : member (hitCommand ask state first issuance) "type" = some (.str "lookup-hit") := by
    unfold hitCommand commandOf hitOf; rw [at_name]; rfl
  simp only [textAt, at_]

theorem hit_entry : member (hitCommand ask state first issuance) "entry" =
    some (Fvapi.Store.entryValue first) := by
  unfold hitCommand commandOf hitOf; rw [at_name]; rfl

theorem hit_issuance : member (hitCommand ask state first issuance) "issuance" = some issuance := by
  unfold hitCommand commandOf hitOf; rw [at_name]; rfl

/-! ## Read back -/

theorem keys_back (keys : Fvapi.Store.Keys) :
    keysFromValue (Fvapi.Store.keysValue keys) = toKeys keys := by
  obtain ⟨spec, artifact, statement⟩ := keys
  unfold keysFromValue Fvapi.Store.keysValue
  simp only [show Fvapi.Store.jsonObject = Value.object from rfl, at_name]
  cases spec <;> cases artifact <;> cases statement <;> rfl

theorem entry_back (identity : Fvapi.Store.EntryId) :
    entryFromValue (Fvapi.Store.entryValue identity) = toEntryId identity := by
  unfold entryFromValue Fvapi.Store.entryValue
  simp only [show Fvapi.Store.jsonObject = Value.object from rfl, textAt, numberAt, at_name]
  rfl

variable {ask state} {hash : Hash} {load : Kind → Value → Except DecisionError Value}
  {address : AddressMap} {turn : State} {command : Value}

theorem basis_back (common : Common ask state command) : basisAt turn command =
    ⟨state.store, state.generation, state.counters.operation, turn.counters.operation,
      state.counters.catalog⟩ := by
  unfold basisAt
  simp only [common.basis, textAt, numberAt, at_name]
  rfl

theorem miss_at : commandAt hash load address turn (missCommand ask state) =
    (load .requestContent (field ask.context "content")).bind fun content =>
      .ok (.lookup (recorded ask (toState state) turn.counters.operation none content none)) := by
  have common := miss_common ask state
  unfold commandAt
  rw [miss_type]
  simp only [contextAt, field, common.context, common.keys, Option.getD_some, keys_back,
    basis_back common, numberAt, common.expected]
  cases load .requestContent _ <;> rfl

theorem hit_at : commandAt hash load address turn (hitCommand ask state first issuance) =
    (load .requestContent (field ask.context "content")).bind fun content =>
      (load .deliveryReceipt issuance).bind fun receipt =>
        .ok (.lookup (recorded ask (toState state) turn.counters.operation (some (toEntryId first))
          content (some receipt))) := by
  have common := hit_common ask state first issuance
  unfold commandAt
  rw [hit_type]
  simp only [contextAt, field, common.context, common.keys, Option.getD_some, keys_back,
    basis_back common, numberAt, common.expected, hit_entry, hit_issuance, entry_back]
  cases load .requestContent _ with
  | error => rfl
  | ok => cases load .deliveryReceipt issuance <;> rfl

/-- So a turn that takes it decides that lookup. -/
theorem miss_reads {objects : ObjectObservations} {taken : Command}
    (reads : Reads hash objects address turn (missCommand ask state) (.ok taken)) :
    ∃ content, taken = .lookup (recorded ask (toState state) turn.counters.operation none content
      none) := by
  generalize told : Except.ok taken = outcome at reads
  cases reads with
  | unlike => cases told
  | @read _ load _ _ _ =>
    rw [miss_at] at told
    cases loaded : load .requestContent (field ask.context "content") with
    | error => rw [loaded] at told; cases told
    | ok content => rw [loaded] at told; cases told; exact ⟨content, rfl⟩

theorem hit_reads {objects : ObjectObservations} {taken : Command}
    (reads : Reads hash objects address turn (hitCommand ask state first issuance) (.ok taken)) :
    ∃ content receipt, taken = .lookup (recorded ask (toState state) turn.counters.operation
      (some (toEntryId first)) content (some receipt)) := by
  generalize told : Except.ok taken = outcome at reads
  cases reads with
  | unlike => cases told
  | @read _ load _ _ _ =>
    rw [hit_at] at told
    cases loaded : load .requestContent (field ask.context "content") with
    | error => rw [loaded] at told; cases told
    | ok content =>
      rw [loaded] at told
      cases offered : load .deliveryReceipt issuance with
      | error => simp only [Except.bind, offered] at told; cases told
      | ok receipt =>
        simp only [Except.bind, offered] at told
        cases told
        exact ⟨content, receipt, rfl⟩

end FvapiProof.Lookup
