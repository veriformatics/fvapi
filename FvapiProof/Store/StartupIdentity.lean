import FvapiSpec.Store.Views
import FvapiSpec.Store.Payloads

/-! Spec-level identity facts for startup soundness: typed replay keeps store + founder, and the
generation payload names a Hex-32 store and a token founder (genesis validity). -/
namespace FvapiProof.Store.StartupIdentity

open FvapiSpec.Store Fvapi.Json

/-- Typed transitions keep the store identity + founder. -/
theorem success_identity {s : State} {facts : Facts} {ids : Selection} {c : Command} {next : State}
    {result : Result} (success : Success s facts ids c next result) :
    next.store = s.store ∧ next.founder = s.founder := by
  cases success <;> exact ⟨rfl, rfl⟩

theorem apply_identity {policy : OwnerPolicy} {s : State} {c : Command} {f : Facts} {next : State}
    {result : Except Error Result} (applied : Apply policy s c f next result) :
    next.store = s.store ∧ next.founder = s.founder := by
  cases applied with
  | rejected _ => exact ⟨rfl, rfl⟩
  | accepted _ _ success => exact success_identity success

theorem serial_identity {policy : OwnerPolicy} {s : State} {commands : List (Command × Facts)}
    {next : State} {results : List (Except Error Result)}
    (serial : Serial policy s commands next results) :
    next.store = s.store ∧ next.founder = s.founder := by
  induction serial with
  | nil => exact ⟨rfl, rfl⟩
  | cons applied _ ih =>
    obtain ⟨store, founder⟩ := apply_identity applied
    exact ⟨ih.1.trans store, ih.2.trans founder⟩

theorem batch_identity {policy : OwnerPolicy} {s : State} {commands : List (Command × Facts)}
    {next : State} {results : List (Except Error Result)}
    (batch : Batch policy s commands next results) :
    next.store = s.store ∧ next.founder = s.founder := by
  cases batch with
  | noEffects _ _ => exact ⟨rfl, rfl⟩
  | publish serial _ _ =>
    obtain ⟨store, founder⟩ := serial_identity serial
    exact ⟨store, founder⟩
  | exhausted _ _ _ => exact ⟨rfl, rfl⟩

theorem replay_identity {before : State} {events : List Event} {final : State}
    (replayed : ReplayFrom before events final) :
    final.store = before.store ∧ final.founder = before.founder := by
  induction replayed with
  | nil => exact ⟨rfl, rfl⟩
  | batch _ _ batched _ _ _ ih =>
    obtain ⟨store, founder⟩ := batch_identity batched
    exact ⟨ih.1.trans store, ih.2.trans founder⟩

theorem fields_required {fields : List Field} {v : Value} (valid : FieldsDenote fields v)
    {name : String} {schema : Schema} (found : (name, true, schema) ∈ fields) :
    ∃ child, member v name = some child ∧ Denotes schema child := by
  induction fields with
  | nil => simp at found
  | cons head rest ih =>
    rcases List.mem_cons.mp found with same | later
    · subst same
      simp only [FieldsDenote] at valid
      cases present : member v name with
      | none => simp [present] at valid
      | some child =>
        simp only [present] at valid
        exact ⟨child, rfl, valid.1⟩
    · exact ih valid.2 later

/-- The generation payload names a Hex-32 store and a token founder (genesis validity). -/
theorem generation_identity (generation : Value)
    (admissible : PayloadAdmissible .generation generation) :
    Hex 32 (textAt generation "store_id") ∧
      ScalarDenotes .token (.str (textAt generation "caller_id")) := by
  obtain ⟨denotes, _⟩ := admissible
  cases generation with
  | obj members =>
    have fields : FieldsDenote (("caller_id", true, .scalar .token) ::
        ("store_id", true, .scalar .id128) :: _) (.obj members) :=
      (show Denotes generationPayload (.obj members) from denotes).2.2
    obtain ⟨caller, callerAt, callerValid⟩ := fields_required fields (List.Mem.head _)
    obtain ⟨store, storeAt, storeValid⟩ := fields_required fields
      (List.Mem.tail _ (List.Mem.head _))
    cases caller <;> cases store <;> simp_all [Denotes, ScalarDenotes, textAt]
  | _ => simp [payloadSchema, generationPayload, payload, Denotes] at denotes


#print axioms replay_identity
#print axioms generation_identity

end FvapiProof.Store.StartupIdentity
