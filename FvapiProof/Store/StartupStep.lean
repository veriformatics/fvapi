import FvapiProof.Store.StartupBind
import FvapiProof.Store.StartupComplete
import FvapiProof.Store.Model.TransitionBridge
import FvapiProof.Store.Model.BindingBridge
import FvapiProof.Store.Model.BasisBridge

open private Fvapi.Store.Startup.witness Fvapi.Store.Startup.bindEffect
  Fvapi.Store.Startup.replayEvents Fvapi.Store.Startup.required Fvapi.Store.Startup.graph
  Fvapi.Store.Startup.entry Fvapi.Store.Startup.record Fvapi.Store.Startup.appendedAttempt
  Fvapi.Store.Startup.attemptAt Fvapi.Store.Startup.historyValues from Fvapi.Store.Startup
open private Fvapi.Store.req Fvapi.Store.opt from Fvapi.Store.Payloads

/-! S3 completeness, per stored event: the final state's stored facts (production `meaning` over
the final state at one address map) + the replay prefix ⇒ one `replayEvents` step re-derives the
event. Spec states drive the induction; production facts come from `fromState` of the final
state. -/
namespace FvapiProof.Store.StartupStep

open FvapiSpec.StoreModel

/-! Spec-level facts of a valid final state: per-family key uniqueness + stored key fields. -/
section Spec

open FvapiSpec.Store

theorem unique_pick {α β : Type} {xs : List α} {key : α → β} (nodup : (xs.map key).Nodup)
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (same : key x = key y) : x = y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hy', same.symm⟩) nodup.1
    · exact absurd (List.mem_map.mpr ⟨x, hx', same⟩) nodup.1
    · exact ih nodup.2 hx' hy'

/-- The named parts of `State.Valid` the replay step reads. -/
structure ValidParts (s : State) : Prop where
  authority : AuthorityExact s
  origins : (s.origins.map fun o => (o.caller, o.id)).Nodup
  answers : (s.answers.map fun a => (a.caller, a.id)).Nodup
  entries : (s.entries.map Entry.identity).Nodup
  audits : s.audits.map Audit.ordinal = List.range' 1 s.audits.length
  originValid : ∀ origin ∈ s.origins, origin.Valid
  entryKeys : ∀ e ∈ s.entries, textAt e.payload "id" = e.identity.id ∧
    numberAt e.payload "revision" = e.identity.revision
  admissionKeys : ∀ receipt ∈ s.admissions, field receipt.2 "entry" =
    .obj [("id", .str receipt.1.id), ("revision", .int receipt.1.revision)]
  answerIds : ∀ a ∈ s.answers, Hex 32 a.id

theorem valid_parts {s : State} (valid : s.Valid) : ValidParts s := by
  obtain ⟨_, _, authority, _, _, origins, answers, _, entries, _, audits, _, originClause, _, _,
    entryClause, admissionClause, _, _, _, answerClause, _, _, _⟩ := valid
  exact ⟨authority, origins, answers, entries, audits, fun o m => (originClause o m).1,
    fun e m => ⟨(entryClause e m).2.2.1, (entryClause e m).2.2.2.1⟩,
    fun r m => (admissionClause r m).2.2, fun a m => (answerClause a m).1⟩

theorem logical_refs_nodup {s : State} (parts : ValidParts s) : (logicalRefs s).Nodup :=
  parts.authority.2.2.1.nodup_iff.mpr parts.authority.2.1

theorem rows_unique {s : State} (parts : ValidParts s) :
    (s.revisions.map fun r => LogicalRef.row r.caller r.id r.revision).Nodup := by
  have nodup := logical_refs_nodup parts
  unfold logicalRefs at nodup
  simp only [List.append_assoc] at nodup
  exact ((List.nodup_append.mp ((List.nodup_append.mp
    ((List.nodup_append.mp nodup).2.1)).2.1)).1)

theorem admissions_unique {s : State} (parts : ValidParts s) :
    (s.admissions.map fun r => LogicalRef.admission r.1).Nodup := by
  have nodup := logical_refs_nodup parts
  unfold logicalRefs at nodup
  simp only [List.append_assoc] at nodup
  iterate 5 replace nodup := (List.nodup_append.mp nodup).2.1
  exact (List.nodup_append.mp nodup).1

theorem deliveries_unique {s : State} (parts : ValidParts s) :
    (s.deliveries.map fun r => LogicalRef.delivery r.1).Nodup := by
  have nodup := logical_refs_nodup parts
  unfold logicalRefs at nodup
  simp only [List.append_assoc] at nodup
  iterate 6 replace nodup := (List.nodup_append.mp nodup).2.1
  exact (List.nodup_append.mp nodup).1

theorem audits_unique {s : State} (parts : ValidParts s) : (s.audits.map Audit.ordinal).Nodup := by
  rw [parts.audits]
  exact List.nodup_range'

/-- Replay only appends: every list of a prefix state is a prefix of the final one. -/
def Grows (a b : State) : Prop :=
  a.audits <+: b.audits ∧ a.origins <+: b.origins ∧ a.revisions <+: b.revisions ∧
  a.entries <+: b.entries ∧ a.answers <+: b.answers ∧ a.admissions <+: b.admissions ∧
  a.deliveries <+: b.deliveries ∧ a.descriptors <+: b.descriptors ∧ a.authority <+: b.authority

theorem Grows.refl (a : State) : Grows a a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact List.prefix_refl _

theorem Grows.trans {a b c : State} (first : Grows a b) (second : Grows b c) : Grows a c :=
  ⟨first.1.trans second.1, first.2.1.trans second.2.1, first.2.2.1.trans second.2.2.1,
    first.2.2.2.1.trans second.2.2.2.1, first.2.2.2.2.1.trans second.2.2.2.2.1,
    first.2.2.2.2.2.1.trans second.2.2.2.2.2.1, first.2.2.2.2.2.2.1.trans second.2.2.2.2.2.2.1,
    first.2.2.2.2.2.2.2.1.trans second.2.2.2.2.2.2.2.1,
    first.2.2.2.2.2.2.2.2.trans second.2.2.2.2.2.2.2.2⟩

theorem grows_extend (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    Grows s (extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact List.prefix_append _ _

theorem grows_apply {policy : OwnerPolicy} {s : State} {c : Command} {f : Facts} {next : State}
    {r : Result} (applied : Apply policy s c f next (.ok r)) : Grows s next := by
  rcases FvapiProof.Store.StartupComplete.apply_shape applied with same | ⟨_, _, _, _, _, _, _, _,
    _, _, extended⟩
  · rw [same]
    exact Grows.refl s
  · rw [extended]
    exact grows_extend _ _ _ _ _ _ _ _ _ _ _

theorem grows_publish (s : State) (generation : Nat) :
    Grows s { s with generation := generation } := Grows.refl s

end Spec

/-! Production `meaning` read back as stored facts, one family each. -/
section Production

open Fvapi.Store Fvapi.Json

theorem logical_meaning {state : State} {address : AddressMap} {world : World}
    {logical : LogicalRef} (holds : logicalMeaning state address world logical = true) :
    ∃ payload, world.records (address logical) = some payload ∧
      meaning state address world logical (address logical) payload = true := by
  unfold logicalMeaning at holds
  dsimp only at holds
  split at holds
  · cases holds
  · rename_i payload found
    exact ⟨payload, found, holds⟩

theorem meaning_audit {state : State} {address : AddressMap} {world : World} {ordinal : Nat}
    {payload : Value} (found : world.records (address (.audit ordinal)) = some payload)
    (holds : meaning state address world (.audit ordinal) (address (.audit ordinal)) payload =
      true) :
    (address (.audit ordinal)).kind = .requestRecord ∧ ∃ audit ∈ state.audits,
      audit.ordinal = ordinal ∧ ∃ content, content.kind = .requestContent ∧
        world.records content = some audit.context.content ∧
        payload = auditValue content audit := by
  unfold meaning at holds
  simp only [found, and_self, not_true_eq_false, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, FvapiProof.Store.Hist.any_eq, List.any_eq_true,
    FvapiProof.Store.Hist.mem_toList] at holds
  obtain ⟨kindAt, audit, member, ordinalAt, check⟩ := holds
  refine ⟨kindAt, audit, member, ordinalAt, ?_⟩
  split at check
  · rename_i content _
    simp only [decide_eq_true_eq] at check
    exact ⟨content, check⟩
  · cases check

theorem meaning_origin {state : State} {address : AddressMap} {world : World}
    {caller id : String} {payload : Value}
    (found : world.records (address (.origin caller id)) = some payload)
    (holds : meaning state address world (.origin caller id) (address (.origin caller id))
      payload = true) :
    (address (.origin caller id)).kind = .rowOrigin ∧ ∃ origin ∈ state.origins,
      origin.caller = caller ∧ origin.id = id ∧ payload = originValue address origin := by
  unfold meaning at holds
  simp only [found, and_self, not_true_eq_false, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, FvapiProof.Store.Hist.any_eq, List.any_eq_true,
    FvapiProof.Store.Hist.mem_toList] at holds
  exact holds

theorem meaning_row {state : State} {address : AddressMap} {world : World}
    {caller id : String} {revision : Nat} {payload : Value}
    (found : world.records (address (.row caller id revision)) = some payload)
    (holds : meaning state address world (.row caller id revision)
      (address (.row caller id revision)) payload = true) :
    (address (.row caller id revision)).kind = .rowRevision ∧ ∃ row ∈ state.revisions,
      row.caller = caller ∧ row.id = id ∧ row.revision = revision ∧
      payload = rowValue address (field payload "attempts") row ∧
      ∃ items, historyItems? state world (field payload "attempts") (.attempts caller id) =
          some items ∧
        relatedLists (fun item event => recordCheck world item fun stored =>
          decide (stored = event)) items (row.attempts.map (attemptValue caller id)) = true := by
  unfold meaning at holds
  simp only [found, and_self, not_true_eq_false, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, FvapiProof.Store.Hist.any_eq, List.any_eq_true,
    FvapiProof.Store.Hist.mem_toList] at holds
  obtain ⟨kindAt, row, member, ⟨caller', id', revision', value⟩, check⟩ := holds
  refine ⟨kindAt, row, member, caller', id', revision', value, ?_⟩
  split at check
  · cases check
  · rename_i items itemsAt
    exact ⟨items, itemsAt, check⟩

theorem meaning_entry {state : State} {address : AddressMap} {world : World}
    {identity : EntryId} {payload : Value}
    (found : world.records (address (.entry identity)) = some payload)
    (holds : meaning state address world (.entry identity) (address (.entry identity)) payload =
      true) :
    (address (.entry identity)).kind = .entryRevision ∧ ∃ entry ∈ state.entries,
      entry.identity = identity ∧ payload = entry.payload ∧
      field payload "admission" = refValue (address (.admission identity)) := by
  unfold meaning at holds
  simp only [found, and_self, not_true_eq_false, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, FvapiProof.Store.Hist.any_eq, List.any_eq_true,
    FvapiProof.Store.Hist.mem_toList] at holds
  exact holds

theorem meaning_answer {state : State} {address : AddressMap} {world : World}
    {caller id : String} {payload : Value}
    (found : world.records (address (.answer caller id)) = some payload)
    (holds : meaning state address world (.answer caller id) (address (.answer caller id))
      payload = true) :
    (address (.answer caller id)).kind = .answer ∧ ∃ answer ∈ state.answers,
      answer.caller = caller ∧ answer.id = id ∧ payload = answerValue address answer := by
  unfold meaning at holds
  simp only [found, and_self, not_true_eq_false, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, FvapiProof.Store.Hist.any_eq, List.any_eq_true,
    FvapiProof.Store.Hist.mem_toList] at holds
  exact holds

theorem meaning_admission {state : State} {address : AddressMap} {world : World}
    {identity : EntryId} {payload : Value}
    (found : world.records (address (.admission identity)) = some payload)
    (holds : meaning state address world (.admission identity) (address (.admission identity))
      payload = true) :
    (address (.admission identity)).kind = .admissionReceipt ∧
      (identity, payload) ∈ state.admissions := by
  unfold meaning at holds
  simp only [found, and_self, not_true_eq_false, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, FvapiProof.Store.Hist.any_eq, List.any_eq_true,
    FvapiProof.Store.Hist.mem_toList] at holds
  obtain ⟨kindAt, item, member, first, second⟩ := holds
  refine ⟨kindAt, ?_⟩
  rw [← first, ← second]
  exact member

theorem meaning_delivery {state : State} {address : AddressMap} {world : World}
    {operation : Nat} {payload : Value}
    (found : world.records (address (.delivery operation)) = some payload)
    (holds : meaning state address world (.delivery operation) (address (.delivery operation))
      payload = true) :
    (address (.delivery operation)).kind = .deliveryReceipt ∧
      (operation, payload) ∈ state.deliveries := by
  unfold meaning at holds
  simp only [found, and_self, not_true_eq_false, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, FvapiProof.Store.Hist.any_eq, List.any_eq_true,
    FvapiProof.Store.Hist.mem_toList] at holds
  obtain ⟨kindAt, item, member, first, second⟩ := holds
  refine ⟨kindAt, ?_⟩
  rw [← first, ← second]
  exact member

theorem meaning_descriptor {state : State} {address : AddressMap} {world : World}
    {original : AnyRecordRef} {payload : Value}
    (found : world.records (address (.descriptor original)) = some payload)
    (holds : meaning state address world (.descriptor original)
      (address (.descriptor original)) payload = true) :
    address (.descriptor original) = original ∧ original ∈ state.descriptors := by
  unfold meaning at holds
  simp only [found, and_self, not_true_eq_false, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at holds
  obtain ⟨⟨same, member⟩, _⟩ := holds
  exact ⟨same, same ▸ member⟩

end Production

/-! One replay step: generic over the event tag, given its witness. -/
section Step

open Fvapi.Store Fvapi.Json
open FvapiProof.Store.StartupBind

/-- The final state's facts every replay step reads. -/
structure Final (s : FvapiSpec.Store.State) (world : World) (address : AddressMap) : Prop where
  parts : ValidParts s
  meanings : ∀ l ∈ (fromState s).authority.flatMap Event.roots,
    logicalMeaning (fromState s) address world l = true
  locals : ∀ ref payload, world.records ref = some payload → PayloadAdmissible ref.kind payload

/-- The stored event a replay step re-derives + the shape facts `bindEffect` reads. -/
structure StepEvent (before next : FvapiSpec.Store.State) (e : FvapiSpec.Store.Event) : Prop where
  extended : next.authority = before.authority ++ [e]
  operation : e.operation = before.counters.operation + 1
  counters : next.counters.operation = before.counters.operation + 1
  audits : ∀ k, FvapiSpec.Store.LogicalRef.audit k ∈ e.roots → k = before.counters.request + 1
  deliveries : ∀ op, FvapiSpec.Store.LogicalRef.delivery op ∈ e.roots → op = e.operation
  single : ∀ l ∈ e.roots, ∀ l' ∈ e.roots,
    FvapiSpec.Store.rootMember l = FvapiSpec.Store.rootMember l' → l = l'

theorem root_member_from (l : FvapiSpec.Store.LogicalRef) :
    rootMember (fromLogicalRef l) = FvapiSpec.Store.rootMember l := by
  cases l <;> rfl

theorem from_logical_injective {l l' : FvapiSpec.Store.LogicalRef}
    (same : fromLogicalRef l = fromLogicalRef l') : l = l' := by
  have := congrArg toLogicalRef same
  simpa only [logicalRefSpecRoundTrip] using this

theorem roots_from (events : List FvapiSpec.Store.Event) :
    (events.map fromEvent).flatMap Event.roots =
      (events.flatMap FvapiSpec.Store.Event.roots).map fromLogicalRef := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
    rfl


/-- `roots_from` for a bridged State: its authority history read through `toList`. -/
theorem roots_from_state (s : FvapiSpec.Store.State) :
    (fromState s).authority.flatMap Event.roots =
      (s.authority.flatMap FvapiSpec.Store.Event.roots).map fromLogicalRef := by
  rw [FvapiProof.Store.Hist.flatMap_eq,
    show (fromState s).authority.toList = s.authority.map fromEvent by simp [fromState]]
  exact roots_from s.authority
theorem entry_of_object (id : String) (revision : Nat) :
    Fvapi.Store.Startup.entry (.obj [("id", .str id), ("revision", .int revision)]) =
      ⟨id, revision⟩ := by
  simp [Fvapi.Store.Startup.entry, textAt, numberAt, member]

/-- The witness of a stored event re-derives it: an accepted typed command + valid facts. -/
def WitnessOk (world : World) (address : AddressMap) (before next : FvapiSpec.Store.State)
    (e : FvapiSpec.Store.Event) : Prop :=
  ∃ command facts, Fvapi.Store.Startup.witness (fromState before) world
      (eventValue address (fromEvent e)) = .ok (command, facts) ∧ (toFacts facts).Valid ∧
    ∃ r, FvapiSpec.Store.Apply FvapiSpec.Store.structuralPolicy before (toCommand command)
      (toFacts facts) next (.ok r)

theorem final_meaning {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {e : FvapiSpec.Store.Event} (member : e ∈ s.authority)
    {l : FvapiSpec.Store.LogicalRef} (root : l ∈ e.roots) :
    ∃ payload, world.records (address (fromLogicalRef l)) = some payload ∧
      meaning (fromState s) address world (fromLogicalRef l) (address (fromLogicalRef l))
        payload = true := by
  have finalRoot : fromLogicalRef l ∈ (fromState s).authority.flatMap Event.roots := by
    have : (fromState s).authority.toList = s.authority.map fromEvent := by simp [fromState]
    rw [FvapiProof.Store.Hist.flatMap_eq, this, roots_from]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, member, root⟩)
  exact logical_meaning (final.meanings _ finalRoot)

/-- A final-state root's stored facts, as `bindEffect` reads them at this step. -/
theorem root_stored {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {l : FvapiSpec.Store.LogicalRef} (root : l ∈ e.roots) :
    RootStored (fromState before) world address (fromEvent e).operation (fromLogicalRef l) := by
  obtain ⟨payload, found, holds⟩ := final_meaning final member root
  cases l with
  | audit k =>
    obtain ⟨kindAt, _⟩ := meaning_audit found holds
    exact ⟨event.audits k root, kindAt, payload, found⟩
  | origin caller id =>
    obtain ⟨kindAt, origin, _, callerAt, idAt, value⟩ := meaning_origin found holds
    refine ⟨kindAt, payload, found, ?_, ?_⟩ <;> rw [value] <;>
      simp [originValue, textAt, jsonObject, StartupProject.member_object, callerAt, idAt]
  | row caller id revision =>
    obtain ⟨kindAt, row, _, callerAt, idAt, revisionAt, value, _⟩ := meaning_row found holds
    refine ⟨kindAt, payload, found, ?_, ?_, ?_⟩ <;> rw [value] <;>
      simp [rowValue, textAt, numberAt, jsonObject, StartupProject.member_object, callerAt, idAt,
        revisionAt]
  | entry identity =>
    obtain ⟨kindAt, entry, entryMember, identityAt, value, _⟩ := meaning_entry found holds
    refine ⟨kindAt, payload, found, ?_⟩
    obtain ⟨original, originalMember, rfl⟩ :=
      List.mem_map.mp ((FvapiProof.Store.Hist.mem_ofList _ _).mp entryMember)
    obtain ⟨idAt, revisionAt⟩ := final.parts.entryKeys original originalMember
    rw [value, ← identityAt]
    simp only [FvapiProof.Store.Formats.text_equal, FvapiProof.Store.Formats.number_equal]
      at idAt revisionAt
    simp [Fvapi.Store.Startup.entry, fromEntry, fromEntryId, idAt, revisionAt]
  | answer caller id =>
    obtain ⟨kindAt, answer, _, callerAt, idAt, value⟩ := meaning_answer found holds
    refine ⟨kindAt, payload, found, ?_, ?_⟩ <;> rw [value] <;>
      simp [answerValue, textAt, jsonObject, StartupProject.member_object, callerAt, idAt]
  | admission identity =>
    obtain ⟨kindAt, stored⟩ := meaning_admission found holds
    refine ⟨kindAt, payload, found, ?_⟩
    obtain ⟨⟨original, receipt⟩, originalMember, same⟩ :=
      List.mem_map.mp ((FvapiProof.Store.Hist.mem_ofList _ _).mp stored)
    simp only [Prod.mk.injEq] at same
    obtain ⟨identityAt, rfl⟩ := same
    have keys := final.parts.admissionKeys _ originalMember
    simp only [FvapiProof.Store.Formats.field_equal] at keys
    rw [keys, entry_of_object, ← identityAt]
    rfl
  | delivery op =>
    obtain ⟨kindAt, _⟩ := meaning_delivery found holds
    exact ⟨kindAt, event.deliveries op root⟩
  | descriptor ref =>
    exact (meaning_descriptor found holds).1

/-- One stored event = one `replayEvents` step: bind its fresh roots, re-derive it from its witness
through the typed transition, and land on the reviewed after-state. -/
theorem replay_step {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (valid : before.Valid) (event : StepEvent before next e)
    (grows : Grows next s)
    (witnessed : WitnessOk world address before next e) {data : CandidateData}
    (bound : Bound data address ((fromState before).authority.flatMap Event.roots)) :
    ∃ data', (∀ rest, Fvapi.Store.Startup.replayEvents world (fromState before) data
        (eventValue address (fromEvent e) :: rest) =
        Fvapi.Store.Startup.replayEvents world (fromState next) data' rest) ∧
      Bound data' address ((fromState next).authority.flatMap Event.roots) ∧
      SamePhysical data data' := by
  -- the event sits after `before`'s events in the final authority, its roots fresh
  obtain ⟨tail, finalAuthority⟩ := grows.2.2.2.2.2.2.2.2
  rw [event.extended] at finalAuthority
  have member : e ∈ s.authority := by
    rw [← finalAuthority]
    simp
  have rootsNodup := final.parts.authority.2.1
  rw [← finalAuthority] at rootsNodup
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc] at rootsNodup
  have before_roots : (fromState before).authority.flatMap Event.roots =
      (before.authority.flatMap FvapiSpec.Store.Event.roots).map fromLogicalRef :=
    roots_from_state before
  have fresh : ∀ l ∈ (fromEvent e).roots,
      l ∉ (fromState before).authority.flatMap Event.roots := by
    intro l inside old
    rw [before_roots] at old
    obtain ⟨l', rootAt, rfl⟩ := List.mem_map.mp inside
    obtain ⟨l'', oldAt, same⟩ := List.mem_map.mp old
    rw [from_logical_injective same] at oldAt
    exact (List.nodup_append.mp rootsNodup).2.2 l' oldAt l' (List.mem_append_left _ rootAt) rfl
  have single : ∀ l ∈ (fromEvent e).roots, ∀ l' ∈ (fromEvent e).roots,
      rootMember l = rootMember l' → l = l' := by
    intro l inside l' inside' sameName
    obtain ⟨m, mAt, rfl⟩ := List.mem_map.mp inside
    obtain ⟨m', mAt', rfl⟩ := List.mem_map.mp inside'
    rw [root_member_from, root_member_from] at sameName
    rw [event.single m mAt m' mAt' sameName]
  have stored : ∀ l ∈ (fromEvent e).roots,
      RootStored (fromState before) world address (fromEvent e).operation l := by
    intro l inside
    obtain ⟨m, mAt, rfl⟩ := List.mem_map.mp inside
    exact root_stored final event member mAt
  obtain ⟨data', bindOk, bound', physical⟩ := bindEffect_bound bound fresh single stored
  -- the witness's typed step lands on `fromState next`
  obtain ⟨command, facts, witnessOk, factsValid, r, applied⟩ := witnessed
  have stateValid : (toState (fromState before)).Valid := by
    simpa only [stateSpecRoundTrip] using valid
  obtain ⟨production, typed, same⟩ :=
    FvapiProof.Store.StartupComplete.replayTyped_complete stateValid factsValid
      (by simpa only [stateSpecRoundTrip] using applied)
  have productionAt : production = fromState next := by
    have := congrArg fromState same
    rwa [stateRoundTrip] at this
  subst productionAt
  have nextRoots : (fromState next).authority.flatMap Event.roots =
      (fromState before).authority.flatMap Event.roots ++ (fromEvent e).roots := by
    have : (fromState next).authority.toList =
        (fromState before).authority.toList ++ [fromEvent e] := by
      simp only [fromState, FvapiProof.Store.Hist.toList_ofList]
      rw [event.extended, List.map_append]
      rfl
    rw [FvapiProof.Store.Hist.flatMap_eq, FvapiProof.Store.Hist.flatMap_eq, this,
      List.flatMap_append]
    simp
  refine ⟨data', ?_, by rw [nextRoots]; exact bound', physical⟩
  have step : (fromCounters next.counters).operation =
      (fromCounters before.counters).operation + 1 := event.counters
  have last : (fromState next).authority.toList.getLast? = some (fromEvent e) := by
    show (Fvapi.Store.Hist.ofList (next.authority.map fromEvent)).toList.getLast? =
      some (fromEvent e)
    rw [FvapiProof.Store.Hist.toList_ofList, event.extended, List.map_append]
    simp
  have encoded : eventValue data'.address (fromEvent e) = eventValue address (fromEvent e) :=
    event_value_bound bound' fun l inside => List.mem_append_right _ inside
  intro rest
  conv => lhs; unfold Fvapi.Store.Startup.replayEvents
  simp [bindOk, witnessOk, typed, step, last, encoded, bind, Except.bind,
    Fvapi.Store.Startup.required]

end Step

/-! Per-tag witnesses: the records a witness reads are the step's own objects (final-state
meaning + per-family key uniqueness), so it returns the reviewed canonical command. -/
section Witness

open Fvapi.Store Fvapi.Json
open FvapiProof.Store.StartupBind

theorem event_command (address : AddressMap) (e : Event) :
    textAt (eventValue address e) "command" = e.command := by
  simp [eventValue, jsonObject, StartupProject.member_object, textAt]

theorem event_caller (address : AddressMap) (e : Event) :
    textAt (eventValue address e) "caller_id" = e.caller := by
  simp [eventValue, jsonObject, StartupProject.member_object, textAt]

theorem event_root_member (address : AddressMap) {e : Event} {l : LogicalRef}
    (root : l ∈ e.roots) (single : ∀ l' ∈ e.roots, rootMember l' = rootMember l → l' = l) :
    member (eventValue address e) (rootMember l) = some (refValue (address l)) := by
  have named : rootNamed e (rootMember l) = some l := by
    unfold rootNamed
    cases search : e.roots.find? (fun l' => rootMember l' == rootMember l) with
    | none => exact absurd (List.find?_eq_none.mp search l root) (by simp)
    | some l' =>
      have same : rootMember l' = rootMember l := by simpa using List.find?_some search
      rw [single l' (List.mem_of_find?_eq_some search) same]
  have notHeader : rootMember l ≠ "operation" ∧ rootMember l ≠ "generation" ∧
      rootMember l ≠ "command" ∧ rootMember l ≠ "caller_id" := by
    cases l <;> simp [rootMember]
  rw [event_member address e _ notHeader.1 notHeader.2.1 notHeader.2.2.1 notHeader.2.2.2, named]
  rfl

theorem event_member_absent (address : AddressMap) {e : Event} {name : String}
    (absent : ∀ l ∈ e.roots, rootMember l ≠ name) (notOperation : name ≠ "operation")
    (notGeneration : name ≠ "generation") (notCommand : name ≠ "command")
    (notCaller : name ≠ "caller_id") : member (eventValue address e) name = none := by
  rw [event_member address e name notOperation notGeneration notCommand notCaller]
  have named : rootNamed e name = none := by
    unfold rootNamed
    rw [List.find?_eq_none]
    intro l inside
    simpa using absent l inside
  rw [named]
  rfl

theorem event_root_field (address : AddressMap) {e : Event} {l : LogicalRef}
    (root : l ∈ e.roots) (single : ∀ l' ∈ e.roots, rootMember l' = rootMember l → l' = l) :
    field (eventValue address e) (rootMember l) = refValue (address l) := by
  have named : rootNamed e (rootMember l) = some l := by
    unfold rootNamed
    cases search : e.roots.find? (fun l' => rootMember l' == rootMember l) with
    | none => exact absurd (List.find?_eq_none.mp search l root) (by simp)
    | some l' =>
      have same : rootMember l' = rootMember l := by simpa using List.find?_some search
      rw [single l' (List.mem_of_find?_eq_some search) same]
  have notHeader : rootMember l ≠ "operation" ∧ rootMember l ≠ "generation" ∧
      rootMember l ≠ "command" ∧ rootMember l ≠ "caller_id" := by
    cases l <;> simp [rootMember]
  simp [field, event_member address e _ notHeader.1 notHeader.2.1 notHeader.2.2.1
    notHeader.2.2.2, named]

theorem step_field {before next : FvapiSpec.Store.State} {e : FvapiSpec.Store.Event}
    (event : StepEvent before next e) (address : AddressMap) {l : FvapiSpec.Store.LogicalRef}
    (root : l ∈ e.roots) :
    field (eventValue address (fromEvent e)) (FvapiSpec.Store.rootMember l) =
      refValue (address (fromLogicalRef l)) := by
  rw [← root_member_from]
  refine event_root_field address (List.mem_map_of_mem root) ?_
  intro l' inside' sameName
  obtain ⟨m', mAt', rfl⟩ := List.mem_map.mp inside'
  rw [root_member_from, root_member_from] at sameName
  rw [event.single m' mAt' l root sameName]

theorem accepted_wellFormed {policy : FvapiSpec.Store.OwnerPolicy} {s : FvapiSpec.Store.State}
    {c : FvapiSpec.Store.Command} {f : FvapiSpec.Store.Facts} {next : FvapiSpec.Store.State}
    {r : FvapiSpec.Store.Result} (applied : FvapiSpec.Store.Apply policy s c f next (.ok r)) :
    FvapiSpec.Store.commandWellFormed f c := by
  cases applied with
  | accepted noFail _ _ =>
    exact Classical.byContradiction fun bad =>
      noFail _ (FvapiSpec.Store.Fails.invalid (Or.inl bad))

theorem stored_audit {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {e : FvapiSpec.Store.Event} (member : e ∈ s.authority)
    {a : FvapiSpec.Store.Audit} (root : FvapiSpec.Store.LogicalRef.audit a.ordinal ∈ e.roots)
    (auditIn : a ∈ s.audits) :
    (address (.audit a.ordinal)).kind = .requestRecord ∧ ∃ content,
      content.kind = .requestContent ∧ world.records content = some (fromAudit a).context.content ∧
      world.records (address (.audit a.ordinal)) = some (auditValue content (fromAudit a)) := by
  obtain ⟨payload, found, holds⟩ := final_meaning final member root
  obtain ⟨kindAt, audit, auditMember, ordinalAt, content, contentKind, contentStored, value⟩ :=
    meaning_audit found holds
  obtain ⟨original, originalMember, rfl⟩ :=
    List.mem_map.mp ((FvapiProof.Store.Hist.mem_ofList _ _).mp auditMember)
  have same : original = a :=
    unique_pick (audits_unique final.parts) originalMember auditIn ordinalAt
  subst same
  refine ⟨kindAt, content, contentKind, contentStored, ?_⟩
  rw [← value]
  exact found

theorem stored_origin {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {e : FvapiSpec.Store.Event} (member : e ∈ s.authority)
    {o : FvapiSpec.Store.Origin} (root : FvapiSpec.Store.LogicalRef.origin o.caller o.id ∈ e.roots)
    (originIn : o ∈ s.origins) :
    (address (.origin o.caller o.id)).kind = .rowOrigin ∧
      world.records (address (.origin o.caller o.id)) =
        some (originValue address (fromOrigin o)) := by
  obtain ⟨payload, found, holds⟩ := final_meaning final member root
  obtain ⟨kindAt, origin, originMember, callerAt, idAt, value⟩ := meaning_origin found holds
  obtain ⟨original, originalMember, rfl⟩ :=
    List.mem_map.mp ((FvapiProof.Store.Hist.mem_ofList _ _).mp originMember)
  have same : original = o := unique_pick final.parts.origins originalMember originIn
    (by simp only [Prod.mk.injEq]; exact ⟨callerAt, idAt⟩)
  subst same
  refine ⟨kindAt, ?_⟩
  rw [← value]
  exact found

theorem stored_answer {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {e : FvapiSpec.Store.Event} (member : e ∈ s.authority)
    {a : FvapiSpec.Store.Answer} (root : FvapiSpec.Store.LogicalRef.answer a.caller a.id ∈ e.roots)
    (answerIn : a ∈ s.answers) :
    (address (.answer a.caller a.id)).kind = .answer ∧
      world.records (address (.answer a.caller a.id)) =
        some (answerValue address (fromAnswer a)) := by
  obtain ⟨payload, found, holds⟩ := final_meaning final member root
  obtain ⟨kindAt, answer, answerMember, callerAt, idAt, value⟩ := meaning_answer found holds
  obtain ⟨original, originalMember, rfl⟩ :=
    List.mem_map.mp ((FvapiProof.Store.Hist.mem_ofList _ _).mp answerMember)
  have same : original = a := unique_pick final.parts.answers originalMember answerIn
    (by
      simp only [Prod.mk.injEq]
      exact ⟨by simpa [fromAnswer] using callerAt, by simpa [fromAnswer] using idAt⟩)
  subst same
  refine ⟨kindAt, ?_⟩
  rw [← value]
  exact found

theorem stored_delivery {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {e : FvapiSpec.Store.Event} (member : e ∈ s.authority)
    {op : Nat} {receipt : Value} (root : FvapiSpec.Store.LogicalRef.delivery op ∈ e.roots)
    (delivered : (op, receipt) ∈ s.deliveries) :
    (address (.delivery op)).kind = .deliveryReceipt ∧
      world.records (address (.delivery op)) = some receipt := by
  obtain ⟨payload, found, holds⟩ := final_meaning final member root
  obtain ⟨kindAt, stored⟩ := meaning_delivery found holds
  have same := unique_pick (deliveries_unique final.parts)
    ((FvapiProof.Store.Hist.mem_ofList _ _).mp stored) delivered rfl
  simp only [Prod.mk.injEq, true_and] at same
  refine ⟨kindAt, ?_⟩
  rw [← same]
  exact found

theorem stored_admission {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {e : FvapiSpec.Store.Event} (member : e ∈ s.authority)
    {identity : FvapiSpec.Store.EntryId} {receipt : Value}
    (root : FvapiSpec.Store.LogicalRef.admission identity ∈ e.roots)
    (admitted : (identity, receipt) ∈ s.admissions) :
    (address (.admission (fromEntryId identity))).kind = .admissionReceipt ∧
      world.records (address (.admission (fromEntryId identity))) = some receipt := by
  obtain ⟨payload, found, holds⟩ := final_meaning final member root
  obtain ⟨kindAt, stored⟩ := meaning_admission found holds
  obtain ⟨⟨original, value⟩, originalMember, same⟩ :=
    List.mem_map.mp ((FvapiProof.Store.Hist.mem_ofList _ _).mp stored)
  simp only [Prod.mk.injEq] at same
  obtain ⟨identityAt, rfl⟩ := same
  have identitySame : original = identity := by
    have := congrArg toEntryId identityAt
    simpa only [entryIdSpecRoundTrip] using this
  subst identitySame
  have unique := unique_pick (admissions_unique final.parts) originalMember admitted rfl
  simp only [Prod.mk.injEq, true_and] at unique
  refine ⟨kindAt, ?_⟩
  rw [← unique]
  exact found

theorem stored_entry {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {e : FvapiSpec.Store.Event} (member : e ∈ s.authority)
    {entry : FvapiSpec.Store.Entry}
    (root : FvapiSpec.Store.LogicalRef.entry entry.identity ∈ e.roots)
    (entryIn : entry ∈ s.entries) :
    (address (.entry (fromEntryId entry.identity))).kind = .entryRevision ∧
      world.records (address (.entry (fromEntryId entry.identity))) = some entry.payload := by
  obtain ⟨payload, found, holds⟩ := final_meaning final member root
  obtain ⟨kindAt, stored, storedMember, identityAt, value, _⟩ := meaning_entry found holds
  obtain ⟨original, originalMember, rfl⟩ :=
    List.mem_map.mp ((FvapiProof.Store.Hist.mem_ofList _ _).mp storedMember)
  have identitySame : original.identity = entry.identity := by
    have := congrArg toEntryId identityAt
    simpa only [fromEntry, entryIdSpecRoundTrip] using this
  have same : original = entry :=
    unique_pick final.parts.entries originalMember entryIn identitySame
  subst same
  refine ⟨kindAt, ?_⟩
  rw [value] at found
  exact found

theorem stored_row {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {e : FvapiSpec.Store.Event} (member : e ∈ s.authority)
    {row : FvapiSpec.Store.Row}
    (root : FvapiSpec.Store.LogicalRef.row row.caller row.id row.revision ∈ e.roots)
    (rowIn : row ∈ s.revisions) :
    (address (.row row.caller row.id row.revision)).kind = .rowRevision ∧ ∃ payload,
      world.records (address (.row row.caller row.id row.revision)) = some payload ∧
      payload = rowValue address (field payload "attempts") (fromRow row) ∧
      ∃ items, historyItems? (fromState s) world (field payload "attempts")
          (.attempts row.caller row.id) = some items ∧
        relatedLists (fun item event => recordCheck world item fun stored =>
          decide (stored = event)) items
          ((fromRow row).attempts.map (attemptValue row.caller row.id)) = true := by
  obtain ⟨payload, found, holds⟩ := final_meaning final member root
  obtain ⟨kindAt, stored, storedMember, callerAt, idAt, revisionAt, value, items, itemsAt,
    related⟩ := meaning_row found holds
  obtain ⟨original, originalMember, rfl⟩ :=
    List.mem_map.mp ((FvapiProof.Store.Hist.mem_ofList _ _).mp storedMember)
  have same : original = row := unique_pick (rows_unique final.parts) originalMember rowIn
    (by
      simp only [FvapiSpec.Store.LogicalRef.row.injEq]
      exact ⟨by simpa [fromRow] using callerAt, by simpa [fromRow] using idAt,
        by simpa [fromRow] using revisionAt⟩)
  subst same
  exact ⟨kindAt, payload, found, value, items, itemsAt, related⟩

theorem witness_provision_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {caller : String} {ref : FvapiSpec.Store.AnyRecordRef} {f : FvapiSpec.Store.Facts}
    {r : FvapiSpec.Store.Result}
    (applied : FvapiSpec.Store.Apply FvapiSpec.Store.structuralPolicy before
      (.provision caller ref) f next (.ok r))
    (command : e.command = "provision") (callerAt : e.caller = caller)
    (root : FvapiSpec.Store.LogicalRef.descriptor ref ∈ e.roots) :
    WitnessOk world address before next e := by
  obtain ⟨payload, found, holds⟩ := final_meaning final member root
  have addressAt : address (.descriptor (fromAnyRecordRef ref)) = fromAnyRecordRef ref :=
    (meaning_descriptor found holds).1
  have descriptorField : field (eventValue address (fromEvent e)) "descriptor" =
      refValue (address (.descriptor (fromAnyRecordRef ref))) := step_field event address root
  rw [addressAt] at descriptorField
  refine ⟨_, _, StartupProject.witness_provision (by rw [event_command]; exact command)
    descriptorField, ?_, r, ?_⟩
  · simp [toFacts, FvapiSpec.Store.Facts.Valid]
  · rw [event_caller]
    simp only [toCommand, toFacts, List.map_nil, anyRecordRefSpecRoundTrip]
    rw [show (fromEvent e).caller = caller from callerAt]
    exact FvapiProof.Store.StartupWitness.provisionCanonical applied

theorem witness_issue_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {caller : String} {receipt : Value} {f : FvapiSpec.Store.Facts} {r : FvapiSpec.Store.Result}
    (applied : FvapiSpec.Store.Apply FvapiSpec.Store.structuralPolicy before
      (.issue caller receipt) f next (.ok r))
    (command : e.command = "issue-reference") (callerAt : e.caller = caller)
    (root : FvapiSpec.Store.LogicalRef.delivery e.operation ∈ e.roots)
    (delivered : (e.operation, receipt) ∈ s.deliveries) :
    WitnessOk world address before next e := by
  obtain ⟨kindAt, stored⟩ := stored_delivery final member root delivered
  have receiptField : field (eventValue address (fromEvent e)) "receipt" =
      refValue (address (.delivery e.operation)) := step_field event address root
  refine ⟨_, _, StartupProject.witness_issue (by rw [event_command]; exact command) receiptField
    kindAt stored, ?_, r, ?_⟩
  · simp [toFacts, FvapiSpec.Store.Facts.Valid]
  · rw [event_caller]
    simp only [toCommand, toFacts, List.map_nil]
    rw [show (fromEvent e).caller = caller from callerAt]
    exact FvapiProof.Store.StartupWitness.issueCanonical applied

theorem witness_failure_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {failure : FvapiSpec.Store.SemanticFailure} {f : FvapiSpec.Store.Facts}
    {r : FvapiSpec.Store.Result}
    (applied : FvapiSpec.Store.Apply FvapiSpec.Store.structuralPolicy before
      (.semanticFailure failure) f next (.ok r))
    (command : e.command = "semantic-failure")
    (root : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before failure.context failure.route failure.status
      failure.outcome ∈ s.audits) :
    WitnessOk world address before next e := by
  obtain ⟨kindAt, content, contentKind, contentStored, stored⟩ :=
    stored_audit final member root auditIn
  have requestField : field (eventValue address (fromEvent e)) "request" =
      refValue (address (.audit (before.counters.request + 1))) := step_field event address root
  have basis := FvapiProof.Store.StartupWitness.failureBasis applied
  have wellFormed := accepted_wellFormed applied
  have canonical := FvapiProof.Store.StartupWitness.failureCanonical applied
  refine ⟨_, _, StartupProject.witness_failure (by rw [event_command]; exact command)
    requestField kindAt stored contentKind contentStored, ?_, r, ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_nil, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    exact wellFormed.1.2.1
  · obtain ⟨context, route, status, outcome, original⟩ := failure
    simp only at basis
    subst basis
    simp only [toCommand, toFacts, toSemanticFailure, toBasis, fromAudit,
      FvapiSpec.Store.auditFor, contextSpecRoundTrip, List.map_nil,
      FvapiProof.Store.Model.prefixGenerationFrom]
    exact canonical

theorem witness_replay_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    (valid : before.Valid) {ctx : FvapiSpec.Store.Context} {intent : FvapiSpec.Store.Intent}
    {key : String} {origin : FvapiSpec.Store.Origin} {f : FvapiSpec.Store.Facts}
    {r : FvapiSpec.Store.Result}
    (applied : FvapiSpec.Store.Apply FvapiSpec.Store.structuralPolicy before
      (.request ctx intent (some key)) f next (.ok r))
    (replayed : FvapiSpec.Store.idempotentOrigin before ctx.actor.caller key = some origin)
    (command : e.command = "request-replay") (callerAt : e.caller = ctx.actor.caller)
    (root : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before ctx "request" 202 "replay" ∈ s.audits) :
    WitnessOk world address before next e := by
  obtain ⟨kindAt, content, contentKind, contentStored, stored⟩ :=
    stored_audit final member root auditIn
  have requestField : field (eventValue address (fromEvent e)) "request" =
      refValue (address (.audit (before.counters.request + 1))) := step_field event address root
  obtain ⟨origin', intent', key', found, intentAt, keyAt, r', canonical⟩ :=
    FvapiProof.Store.StartupWitness.replayCanonical valid applied (by simp [replayed])
  have wellFormed := accepted_wellFormed applied
  have predicate : (fun o : FvapiSpec.Store.Origin => (fromOrigin o).caller == ctx.actor.caller &&
      (fromOrigin o).kind == .request && (fromOrigin o).idempotency.isSome) =
      (fun o => o.caller == ctx.actor.caller && o.kind == .request && o.idempotency.isSome) := by
    funext o
    cases kind : o.kind <;> (simp only [fromOrigin, kind, fromOriginKind]; try rfl)
  have foundP : (fromState before).origins.find? (fun o => o.caller == ctx.actor.caller &&
      o.kind == .request && o.idempotency.isSome) = some (fromOrigin origin') := by
    rw [FvapiProof.Store.Hist.find?_eq]
    show (Fvapi.Store.Hist.ofList (before.origins.map fromOrigin)).toList.find? _ = _
    rw [FvapiProof.Store.Hist.toList_ofList, List.find?_map]
    simp only [Function.comp_def]
    rw [predicate, found]
    rfl
  refine ⟨_, _, StartupProject.witness_replay (origin := fromOrigin origin')
    (intent := fromIntent intent') (by rw [event_command]; exact command)
    (by rw [event_caller]; exact callerAt) requestField kindAt stored contentKind contentStored
    foundP (by simp [fromOrigin, intentAt]), ?_, r', ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_nil, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    exact wellFormed.1.2.1
  · simp only [toCommand, toFacts, fromAudit, fromOrigin, keyAt, FvapiSpec.Store.auditFor,
      contextSpecRoundTrip, intentSpecRoundTrip, List.map_nil]
    exact canonical

theorem witness_created_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {ctx : FvapiSpec.Store.Context} {intent : FvapiSpec.Store.Intent} {key : Option String}
    {id : String} {f : FvapiSpec.Store.Facts} {r : FvapiSpec.Store.Result} (factsValid : f.Valid)
    (applied : FvapiSpec.Store.Apply FvapiSpec.Store.structuralPolicy before
      (.request ctx intent key) f next (.ok r))
    (unused : ∀ k ∈ key, FvapiSpec.Store.idempotentOrigin before ctx.actor.caller k = none)
    (origins : next.origins = before.origins ++
      [FvapiSpec.Store.newOrigin before ctx id .request (FvapiSpec.Store.intentKeys intent)
        (some intent) key])
    (command : e.command = "request-created")
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootOrigin : FvapiSpec.Store.LogicalRef.origin ctx.actor.caller id ∈ e.roots)
    (rootRow : FvapiSpec.Store.LogicalRef.row ctx.actor.caller id 1 ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before ctx "request" 202 "queued" ∈ s.audits)
    (originIn : FvapiSpec.Store.newOrigin before ctx id .request
      (FvapiSpec.Store.intentKeys intent) (some intent) key ∈ s.origins)
    (rowIn : FvapiSpec.Store.firstRow before (FvapiSpec.Store.newOrigin before ctx id .request
      (FvapiSpec.Store.intentKeys intent) (some intent) key) f.now ∈ s.revisions) :
    WitnessOk world address before next e := by
  obtain ⟨auditKind, content, contentKind, contentStored, auditStored⟩ :=
    stored_audit final member rootAudit auditIn
  obtain ⟨originKind, originStored⟩ := stored_origin final member rootOrigin originIn
  obtain ⟨rowKind, payload, rowFound, rowValueAt, _⟩ := stored_row final member rootRow rowIn
  rw [rowValueAt] at rowFound
  have requestField : field (eventValue address (fromEvent e)) "request" =
      refValue (address (.audit (before.counters.request + 1))) :=
    step_field event address rootAudit
  have originField : field (eventValue address (fromEvent e)) "origin" =
      refValue (address (.origin ctx.actor.caller id)) := step_field event address rootOrigin
  have rowField : field (eventValue address (fromEvent e)) "row" =
      refValue (address (.row ctx.actor.caller id 1)) := step_field event address rootRow
  have unkeyed : FvapiSpec.Store.requestReplay before ctx key = none := by
    cases key with
    | none => rfl
    | some k => exact unused k rfl
  obtain ⟨id', canonical, origin', row', nextOrigins, _, originId, _⟩ :=
    FvapiProof.Store.StartupWitness.createdCanonical applied unkeyed
  rw [origins] at nextOrigins
  have sameOrigin := (List.append_inj_right' nextOrigins rfl)
  simp only [List.cons.injEq, and_true] at sameOrigin
  have idSame : id' = id := by rw [← originId, ← sameOrigin]; rfl
  subst idSame
  have hex : FvapiSpec.Store.Hex 32 id' := (final.parts.originValid _ originIn).1
  refine ⟨_, _, StartupProject.witness_created (intent := fromIntent intent)
    (by rw [event_command]; exact command)
    requestField auditKind auditStored contentKind contentStored originField originKind
    originStored rowField rowKind rowFound (by simp [fromOrigin, FvapiSpec.Store.newOrigin])
    (by simp [fromOrigin, fromKeys, FvapiSpec.Store.intentKeys, fromIntent,
      FvapiSpec.Store.newOrigin]), ?_, r, ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_cons, List.map_nil,
      List.mem_singleton, forall_eq]
    exact ⟨factsValid.1, by simpa [toEntropy, fromRow, FvapiSpec.Store.firstRow,
      FvapiSpec.Store.newOrigin, fromOrigin] using hex⟩
  · simp only [toCommand, toFacts, toEntropy, fromAudit, fromOrigin, fromRow,
      FvapiSpec.Store.auditFor, FvapiSpec.Store.firstRow, FvapiSpec.Store.newOrigin,
      contextSpecRoundTrip, intentSpecRoundTrip, List.map_cons, List.map_nil]
    exact canonical

theorem allocation_row_none {s : FvapiSpec.Store.State} {c : FvapiSpec.Store.Command}
    {f : FvapiSpec.Store.Facts} {ids : FvapiSpec.Store.Selection}
    (noRow : FvapiSpec.Store.needsRow s c = false)
    (allocation : FvapiSpec.Store.Allocations s c f (.ok ids)) : ids.row = none := by
  cases allocation with
  | none => rfl
  | row needs => simp [noRow] at needs
  | answer => rfl
  | both needs => simp [noRow] at needs

theorem basis_catalog {s : FvapiSpec.Store.State} {c : FvapiSpec.Store.Command}
    {f : FvapiSpec.Store.Facts}
    (noFail : ∀ err, ¬ FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy s c f err) :
    ¬ FvapiSpec.Store.basisInvalid s c := fun bad => noFail _ (FvapiSpec.Store.Fails.basis bad)

theorem lookup_stored {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {ctx : FvapiSpec.Store.Context} {route : String} {status : Nat} {outcome : String}
    {answer : FvapiSpec.Store.Answer}
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootAnswer : FvapiSpec.Store.LogicalRef.answer answer.caller answer.id ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before ctx route status outcome ∈ s.audits)
    (answerIn : answer ∈ s.answers) :
    StartupProject.LookupStored world (eventValue address (fromEvent e)) address
      (fromAudit (FvapiSpec.Store.auditFor before ctx route status outcome))
      (fromAnswer answer) := by
  obtain ⟨auditKind, content, contentKind, contentStored, auditStored⟩ :=
    stored_audit final member rootAudit auditIn
  obtain ⟨answerKind, answerStored⟩ := stored_answer final member rootAnswer answerIn
  have requestField : field (eventValue address (fromEvent e)) "request" =
      refValue (address (.audit (before.counters.request + 1))) :=
    step_field event address rootAudit
  have answerField : field (eventValue address (fromEvent e)) "answer" =
      refValue (address (.answer answer.caller answer.id)) := step_field event address rootAnswer
  exact ⟨⟨_, content, requestField, auditKind, auditStored, contentKind, contentStored⟩,
    ⟨_, answerField, answerKind, answerStored⟩⟩

theorem canonical_entropy {ids : FvapiSpec.Store.Selection} {row answer : Option String}
    (rowAt : ids.row = row) (answerAt : ids.answer = answer) :
    FvapiProof.Store.StartupWitness.entropyOf ids =
      (row.toList ++ answer.toList).map FvapiSpec.Store.Entropy.candidate := by
  simp [FvapiProof.Store.StartupWitness.entropyOf, rowAt, answerAt]

theorem witness_hit_complete {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {lookup : FvapiSpec.Store.Lookup} {f : FvapiSpec.Store.Facts}
    {ids : FvapiSpec.Store.Selection} {r : FvapiSpec.Store.Result} {entry : FvapiSpec.Store.EntryId}
    {id : String} {receipt : Value}
    (noFail : ∀ err, ¬ FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy before
      (.lookup lookup) f err)
    (allocation : FvapiSpec.Store.Allocations before (.lookup lookup) f (.ok ids))
    (success : FvapiSpec.Store.Success before f ids (.lookup lookup) next r)
    (selected : lookup.selected = some entry) (issued : lookup.issuance = some receipt)
    (answerId : ids.answer = some id) (command : e.command = "lookup-hit")
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootAnswer : FvapiSpec.Store.LogicalRef.answer lookup.context.actor.caller id ∈ e.roots)
    (rootReceipt : FvapiSpec.Store.LogicalRef.delivery e.operation ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before lookup.context "lookup" 200 "hit" ∈ s.audits)
    (answerIn : FvapiSpec.Store.Answer.mk lookup.context.actor.caller id
      (before.counters.request + 1) f.now lookup.basis (.lookup lookup.keys (some entry)) ∈
        s.answers)
    (delivered : (e.operation, receipt) ∈ s.deliveries) :
    WitnessOk world address before next e := by
  have wellFormed : FvapiSpec.Store.commandWellFormed f (.lookup lookup) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inl bad))
  have guard := basis_catalog noFail
  have rowNone : ids.row = none := allocation_row_none (by
    simp [FvapiSpec.Store.needsRow, selected]) allocation
  have canonical := FvapiProof.Store.StartupWitness.applyCanonicalOf noFail allocation success
  rw [canonical_entropy rowNone answerId] at canonical
  have stored := lookup_stored final event member rootAudit rootAnswer auditIn answerIn
  obtain ⟨receiptKind, receiptStored⟩ := stored_delivery final member rootReceipt delivered
  have receiptField : field (eventValue address (fromEvent e)) "receipt" =
      refValue (address (.delivery e.operation)) := step_field event address rootReceipt
  have hex := final.parts.answerIds _ answerIn
  refine ⟨_, _, StartupProject.witness_hit (keys := fromKeys lookup.keys)
    (entry := fromEntryId entry) (by rw [event_command]; exact command) stored
    (by simp [fromAnswer, fromAnswerResult]) receiptField receiptKind receiptStored, ?_, r, ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_cons, List.map_nil,
      List.mem_singleton, forall_eq]
    exact ⟨wellFormed.2.2.2.2.2.2, by simpa [toEntropy, fromAnswer] using hex⟩
  · obtain ⟨context, keys, basis, expected, selected', issuance⟩ := lookup
    simp only at selected issued guard
    subst selected issued
    simp only [FvapiSpec.Store.basisInvalid, Classical.not_not] at guard
    obtain ⟨_, _, catalogAt⟩ := guard
    subst catalogAt
    simp only [toCommand, toLookup, toFacts, toEntropy, fromAudit, fromAnswer,
      FvapiSpec.Store.auditFor, contextSpecRoundTrip, keysSpecRoundTrip, basisSpecRoundTrip,
      entryIdSpecRoundTrip, Option.map_some, List.map_cons, List.map_nil]
    simpa [fromBasis] using canonical

theorem witness_miss_new_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {lookup : FvapiSpec.Store.Lookup} {f : FvapiSpec.Store.Facts}
    {ids : FvapiSpec.Store.Selection} {r : FvapiSpec.Store.Result} {rowId answerId : String}
    (noFail : ∀ err, ¬ FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy before
      (.lookup lookup) f err)
    (allocation : FvapiSpec.Store.Allocations before (.lookup lookup) f (.ok ids))
    (success : FvapiSpec.Store.Success before f ids (.lookup lookup) next r)
    (selected : lookup.selected = none) (rowAt : ids.row = some rowId)
    (answerAt : ids.answer = some answerId) (command : e.command = "lookup-miss-new")
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootRow : FvapiSpec.Store.LogicalRef.row lookup.context.actor.caller rowId 1 ∈ e.roots)
    (rootAnswer : FvapiSpec.Store.LogicalRef.answer lookup.context.actor.caller answerId ∈
      e.roots)
    (auditIn : FvapiSpec.Store.auditFor before lookup.context "lookup" 404 "miss" ∈ s.audits)
    (originIn : FvapiSpec.Store.newOrigin before lookup.context rowId .miss lookup.keys none
      none ∈ s.origins)
    (rowIn : FvapiSpec.Store.firstRow before (FvapiSpec.Store.newOrigin before lookup.context
      rowId .miss lookup.keys none none) f.now ∈ s.revisions)
    (answerIn : FvapiSpec.Store.Answer.mk lookup.context.actor.caller answerId
      (before.counters.request + 1) f.now lookup.basis (.lookup lookup.keys none) ∈ s.answers) :
    WitnessOk world address before next e := by
  have wellFormed : FvapiSpec.Store.commandWellFormed f (.lookup lookup) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inl bad))
  have guard := basis_catalog noFail
  have canonical := FvapiProof.Store.StartupWitness.applyCanonicalOf noFail allocation success
  rw [canonical_entropy rowAt answerAt] at canonical
  have stored := lookup_stored final event member rootAudit rootAnswer auditIn answerIn
  obtain ⟨rowKind, payload, rowFound, rowValueAt, _⟩ := stored_row final member rootRow rowIn
  rw [rowValueAt] at rowFound
  have rowField : field (eventValue address (fromEvent e)) "row" =
      refValue (address (.row lookup.context.actor.caller rowId 1)) :=
    step_field event address rootRow
  have rowHex := (final.parts.originValid _ originIn).1
  have answerHex := final.parts.answerIds _ answerIn
  refine ⟨_, _, StartupProject.witness_miss_new (keys := fromKeys lookup.keys)
    (by rw [event_command]; exact command) stored (by simp [fromAnswer, fromAnswerResult])
    rowField rowKind rowFound, ?_, r, ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_cons, List.map_nil,
      List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil, or_false]
    exact ⟨wellFormed.2.2.2.2.2.2, by simpa [toEntropy, fromRow, FvapiSpec.Store.firstRow,
      FvapiSpec.Store.newOrigin, fromOrigin] using rowHex,
      by simpa [toEntropy, fromAnswer] using answerHex⟩
  · have issuance : lookup.issuance = none := by
      have := wellFormed.2.2.2.2.1
      cases issued : lookup.issuance with
      | none => rfl
      | some v => simp [issued, selected] at this
    obtain ⟨context, keys, basis, expected, selected', issuance'⟩ := lookup
    simp only at selected issuance guard
    subst selected issuance
    simp only [FvapiSpec.Store.basisInvalid, Classical.not_not] at guard
    obtain ⟨_, _, catalogAt⟩ := guard
    subst catalogAt
    simp only [toCommand, toLookup, toFacts, toEntropy, fromAudit, fromAnswer, fromRow,
      FvapiSpec.Store.auditFor, FvapiSpec.Store.firstRow, FvapiSpec.Store.newOrigin, fromOrigin,
      contextSpecRoundTrip, keysSpecRoundTrip, basisSpecRoundTrip, Option.map_none,
      List.map_cons, List.map_nil]
    simpa [fromBasis] using canonical

theorem witness_miss_coalesce_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {lookup : FvapiSpec.Store.Lookup} {f : FvapiSpec.Store.Facts}
    {ids : FvapiSpec.Store.Selection} {r : FvapiSpec.Store.Result} {old : FvapiSpec.Store.Row}
    {id : String}
    (noFail : ∀ err, ¬ FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy before
      (.lookup lookup) f err)
    (allocation : FvapiSpec.Store.Allocations before (.lookup lookup) f (.ok ids))
    (success : FvapiSpec.Store.Success before f ids (.lookup lookup) next r)
    (selected : lookup.selected = none)
    (coalesced : FvapiSpec.Store.coalescingRow before lookup.context.actor.caller lookup.keys =
      some old)
    (answerAt : ids.answer = some id) (command : e.command = "lookup-miss-coalesce")
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootAnswer : FvapiSpec.Store.LogicalRef.answer lookup.context.actor.caller id ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before lookup.context "lookup" 404 "miss" ∈ s.audits)
    (answerIn : FvapiSpec.Store.Answer.mk lookup.context.actor.caller id
      (before.counters.request + 1) f.now lookup.basis (.lookup lookup.keys none) ∈ s.answers) :
    WitnessOk world address before next e := by
  have wellFormed : FvapiSpec.Store.commandWellFormed f (.lookup lookup) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inl bad))
  have guard := basis_catalog noFail
  have rowNone : ids.row = none := allocation_row_none (by
    simp [FvapiSpec.Store.needsRow, selected, coalesced]) allocation
  have canonical := FvapiProof.Store.StartupWitness.applyCanonicalOf noFail allocation success
  rw [canonical_entropy rowNone answerAt] at canonical
  have stored := lookup_stored final event member rootAudit rootAnswer auditIn answerIn
  have hex := final.parts.answerIds _ answerIn
  refine ⟨_, _, StartupProject.witness_miss_coalesce (keys := fromKeys lookup.keys)
    (by rw [event_command]; exact command) stored (by simp [fromAnswer, fromAnswerResult]), ?_, r,
    ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_cons, List.map_nil,
      List.mem_singleton, forall_eq]
    exact ⟨wellFormed.2.2.2.2.2.2, by simpa [toEntropy, fromAnswer] using hex⟩
  · have issuance : lookup.issuance = none := by
      have := wellFormed.2.2.2.2.1
      cases issued : lookup.issuance with
      | none => rfl
      | some v => simp [issued, selected] at this
    obtain ⟨context, keys, basis, expected, selected', issuance'⟩ := lookup
    simp only at selected issuance guard
    subst selected issuance
    simp only [FvapiSpec.Store.basisInvalid, Classical.not_not] at guard
    obtain ⟨_, _, catalogAt⟩ := guard
    subst catalogAt
    simp only [toCommand, toLookup, toFacts, toEntropy, fromAudit, fromAnswer,
      FvapiSpec.Store.auditFor, contextSpecRoundTrip, keysSpecRoundTrip, basisSpecRoundTrip,
      Option.map_none, List.map_cons, List.map_nil]
    simpa [fromBasis] using canonical

theorem witness_check_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {check : FvapiSpec.Store.Check} {f : FvapiSpec.Store.Facts}
    {ids : FvapiSpec.Store.Selection} {r : FvapiSpec.Store.Result} {id outcome : String}
    (noFail : ∀ err, ¬ FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy before
      (.check check) f err)
    (allocation : FvapiSpec.Store.Allocations before (.check check) f (.ok ids))
    (success : FvapiSpec.Store.Success before f ids (.check check) next r)
    (answerAt : ids.answer = some id) (command : e.command = "check-answer")
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootAnswer : FvapiSpec.Store.LogicalRef.answer check.context.actor.caller id ∈ e.roots)
    (rootReceipt : FvapiSpec.Store.LogicalRef.delivery e.operation ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before check.context "check" 200 outcome ∈ s.audits)
    (answerIn : FvapiSpec.Store.Answer.mk check.context.actor.caller id
      (before.counters.request + 1) f.now check.basis (.check check.entry check.spec check.input
        check.output check.accept check.full check.verification) ∈ s.answers)
    (delivered : (e.operation, check.issuance) ∈ s.deliveries) :
    WitnessOk world address before next e := by
  have wellFormed : FvapiSpec.Store.commandWellFormed f (.check check) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inl bad))
  have guard := basis_catalog noFail
  have rowNone : ids.row = none := allocation_row_none rfl allocation
  have canonical := FvapiProof.Store.StartupWitness.applyCanonicalOf noFail allocation success
  rw [canonical_entropy rowNone answerAt] at canonical
  have stored := lookup_stored final event member rootAudit rootAnswer auditIn answerIn
  obtain ⟨receiptKind, receiptStored⟩ := stored_delivery final member rootReceipt delivered
  have receiptField : field (eventValue address (fromEvent e)) "receipt" =
      refValue (address (.delivery e.operation)) := step_field event address rootReceipt
  have hex := final.parts.answerIds _ answerIn
  refine ⟨_, _, StartupProject.witness_check (entry := fromEntryId check.entry)
    (spec := check.spec) (input := fromBlobRef check.input) (output := fromBlobRef check.output)
    (accept := check.accept) (full := check.full)
    (verification := fromCheckVerification check.verification)
    (by rw [event_command]; exact command) stored (by simp [fromAnswer, fromAnswerResult])
    receiptField receiptKind receiptStored, ?_, r, ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_cons, List.map_nil,
      List.mem_singleton, forall_eq]
    exact ⟨wellFormed.2.2.2.2.2.2.2.1, by simpa [toEntropy, fromAnswer] using hex⟩
  · obtain ⟨context, basis, expected, entry, spec, input, output, accept, full, verification,
      issuance⟩ := check
    simp only [FvapiSpec.Store.basisInvalid, Classical.not_not] at guard
    obtain ⟨_, _, catalogAt⟩ := guard
    subst catalogAt
    simp only [toCommand, toCheck, toFacts, toEntropy, fromAudit, fromAnswer,
      FvapiSpec.Store.auditFor, contextSpecRoundTrip, basisSpecRoundTrip, entryIdSpecRoundTrip,
      blobRefSpecRoundTrip, checkVerificationSpecRoundTrip, List.map_cons, List.map_nil]
    simpa [fromBasis] using canonical

/-! Appended attempts: the row's checked attempts history ends in the step's attempt record. -/

theorem record_names {fs : List Field} {ms : List (String × Value)} {name : String} {v : Value}
    (denotes : Denotes (.record fs) (.obj ms)) (member : (name, v) ∈ ms) :
    name ∈ fs.map Prod.fst :=
  denotes.2.1 _ member

theorem branch_names {bs : List Schema} {ms : List (String × Value)} {name : String} {v : Value}
    (member : (name, v) ∈ ms)
    (records : ∀ b ∈ bs, ∃ fs, b = .record fs ∧ name ∉ fs.map Prod.fst) :
    ¬ BranchDenotes bs (.obj ms) := by
  induction bs with
  | nil => simp [BranchDenotes]
  | cons b rest ih =>
    simp only [BranchDenotes, not_or]
    obtain ⟨fs, rfl, absent⟩ := records b (List.mem_cons_self ..)
    exact ⟨fun d => absent (record_names d member),
      ih fun b' inside => records b' (List.mem_cons_of_mem _ inside)⟩

/-- `claimed_ms` belongs to the row-attempt payload schema alone, so a stored attempt value is
a row-attempt record whatever reference names it. -/
theorem attempt_kind {k : Kind} {caller row : String} {a : Attempt}
    (admissible : PayloadAdmissible k (attemptValue caller row a)) : k = .rowAttempt := by
  have denotes := admissible.1
  obtain ⟨sorted, equal, perm, _, _⟩ := FvapiProof.Json.object_law
    ([("caller_id", .str caller), ("row", .str row), ("number", .int a.number),
      ("version", .int a.version), ("event", .int a.event),
      ("state", .str (attemptStateName a.state)), ("claimed_ms", .int a.claimed),
      ("expires_ms", .int a.expires)] ++ optionalValue "ended_ms" (fun n => .int n) a.ended)
  have value : attemptValue caller row a = .obj sorted := equal
  rw [value] at denotes
  have claimed : ("claimed_ms", Value.int a.claimed) ∈ sorted := perm.mem_iff.mpr (by simp)
  cases k
  case rowAttempt => rfl
  case indexChunk =>
    exfalso
    simp only [payloadSchema, chunkPayload, Denotes] at denotes
    refine branch_names claimed ?_ denotes
    intro b inside
    obtain ⟨name, _, rfl⟩ := List.mem_map.mp inside
    exact ⟨_, rfl, by simp [Fvapi.Store.req, Fvapi.Store.required]⟩
  all_goals
    exfalso
    simp only [payloadSchema, entryPayload, originPayload, rowPayload, contentPayload,
      auditPayload, answerPayload, profilePayload, challengePayload, evidencePayload,
      admissionPayload, deliveryPayload, segmentPayload, historyPayload, checkpointPayload,
      generationPayload, payload] at denotes
    have names := record_names denotes claimed
    simp [Fvapi.Store.req, Fvapi.Store.opt, Fvapi.Store.required, Fvapi.Store.optional]
      at names

theorem attempt_roundtrip (caller row : String) (a : Attempt) :
    DevCommand.attemptOf (attemptValue caller row a) = some a := by
  rcases a with ⟨number, version, event, state, claimed, expires, ended⟩
  cases state <;> cases ended <;>
    simp [DevCommand.attemptOf, attemptValue, jsonObject, StartupProject.member_object, textAt,
      numberAt, optionalValue, DevCommand.attemptState, attemptStateName,
      DevCommand.optionalNumber, Value.asInt?]

theorem related_drop {R : Value → Value → Bool} :
    ∀ {items xs ys : List Value}, relatedLists R items (xs ++ ys) = true →
      relatedLists R (items.drop xs.length) ys = true
  | items, [], ys, related => by simpa using related
  | [], _ :: _, _, related => by simp [relatedLists] at related
  | _ :: items, _ :: xs, ys, related => by
    simp only [List.cons_append, relatedLists, Bool.and_eq_true] at related
    simpa using related_drop related.2

theorem related_nil {R : Value → Value → Bool} {items : List Value}
    (related : relatedLists R items [] = true) : items = [] := by
  cases items with
  | nil => rfl
  | cons _ _ => simp [relatedLists] at related

theorem related_single {R : Value → Value → Bool} {items : List Value} {y : Value}
    (related : relatedLists R items [y] = true) : ∃ item, items = [item] ∧ R item y = true := by
  cases items with
  | nil => simp [relatedLists] at related
  | cons item rest =>
    simp only [relatedLists, Bool.and_eq_true] at related
    exact ⟨item, by rw [related_nil related.2], related.1⟩

theorem row_attempts_field (address : AddressMap) (head : Value) (row : Row) :
    field (rowValue address head row) "attempts" = head := by
  simp [rowValue, field, jsonObject, StartupProject.member_object]

/-- A checked attempts history whose items track `old`'s attempts plus at most one more: the
witness reads exactly that extra attempt. -/
theorem appended_attempt {world : World} {state : State} {old row : Row} {head : Value}
    {address : AddressMap} {items : List Value} {extra : Option Attempt}
    (locals : ∀ ref payload, world.records ref = some payload →
      PayloadAdmissible ref.kind payload)
    (historyAt : historyItems? state world head (.attempts old.caller old.id) = some items)
    (related : relatedLists (fun item event => recordCheck world item fun stored =>
      decide (stored = event)) items
      ((old.attempts ++ extra.toList).map (attemptValue old.caller old.id)) = true) :
    ∃ attemptRef, Fvapi.Store.Startup.appendedAttempt world old (rowValue address head row) =
        .ok attemptRef ∧ Fvapi.Store.Startup.attemptAt world attemptRef = .ok extra := by
  have values := StartupProject.historyValues_of_items historyAt
  rw [FvapiProof.Store.Hist.map_eq, FvapiProof.Store.Hist.append_eq,
    FvapiProof.Store.Hist.toList_pushMany, List.map_append] at related
  have rest := related_drop related
  rw [List.length_map] at rest
  unfold Fvapi.Store.Startup.appendedAttempt
  rw [row_attempts_field, values]
  simp only [bind, Except.bind, FvapiProof.Store.Hist.length_eq]
  cases extra with
  | none =>
    simp only [Option.toList, List.map_nil] at rest
    rw [related_nil rest]
    exact ⟨none, rfl, rfl⟩
  | some attempt =>
    simp only [Option.toList, List.map_cons, List.map_nil] at rest
    obtain ⟨item, itemsAt, check⟩ := related_single rest
    rw [itemsAt]
    refine ⟨some item, rfl, ?_⟩
    unfold recordCheck at check
    cases recorded : world.recordAt item with
    | none => simp [recorded] at check
    | some payload =>
      simp only [recorded] at check
      have same : payload = attemptValue old.caller old.id attempt := of_decide_eq_true check
      subst same
      unfold World.recordAt at recorded
      cases objectAt : objectRefOf item with
      | none => simp [objectAt] at recorded
      | some reference =>
        cases reference with
        | blob _ => simp [objectAt] at recorded
        | record ref =>
          simp only [objectAt] at recorded
          have kind := attempt_kind (locals ref _ recorded)
          unfold Fvapi.Store.Startup.attemptAt Fvapi.Store.Startup.record
          simp [objectAt, kind, recorded, Fvapi.Store.Startup.required, attempt_roundtrip, bind,
            Except.bind, pure, Except.pure]

theorem latest_key {st : FvapiSpec.Store.State} {caller id : String} {row : FvapiSpec.Store.Row}
    (latest : FvapiSpec.Store.latestRow st caller id = some row) :
    row.caller = caller ∧ row.id = id := by
  unfold FvapiSpec.Store.latestRow at latest
  simpa using List.find?_some latest

theorem allocation_answer_none {st : FvapiSpec.Store.State} {c : FvapiSpec.Store.Command}
    {f : FvapiSpec.Store.Facts} {ids : FvapiSpec.Store.Selection}
    (noAnswer : FvapiSpec.Store.needsAnswer c = false)
    (allocation : FvapiSpec.Store.Allocations st c f (.ok ids)) : ids.answer = none := by
  cases allocation with
  | none => rfl
  | row => rfl
  | answer _ needs => simp [noAnswer] at needs
  | both _ needs => simp [noAnswer] at needs

theorem step_member {before next : FvapiSpec.Store.State} {e : FvapiSpec.Store.Event}
    (event : StepEvent before next e) (address : AddressMap) {l : FvapiSpec.Store.LogicalRef}
    (root : l ∈ e.roots) :
    member (eventValue address (fromEvent e)) (FvapiSpec.Store.rootMember l) =
      some (refValue (address (fromLogicalRef l))) := by
  rw [← root_member_from]
  refine event_root_member address (List.mem_map_of_mem root) ?_
  intro l' inside' sameName
  obtain ⟨m', mAt', rfl⟩ := List.mem_map.mp inside'
  rw [root_member_from, root_member_from] at sameName
  rw [event.single m' mAt' l root sameName]

theorem witness_update_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {u : FvapiSpec.Store.Update} {old : FvapiSpec.Store.Row} {f : FvapiSpec.Store.Facts}
    {ids : FvapiSpec.Store.Selection} {r : FvapiSpec.Store.Result}
    (noFail : ∀ err, ¬ FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy before
      (.update u) f err)
    (allocation : FvapiSpec.Store.Allocations before (.update u) f (.ok ids))
    (success : FvapiSpec.Store.Success before f ids (.update u) next r)
    (latest : FvapiSpec.Store.latestRow before u.context.actor.caller u.id = some old)
    (command : e.command = "row-update") (callerAt : e.caller = u.context.actor.caller)
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootRow : FvapiSpec.Store.LogicalRef.row old.caller old.id (old.revision + 1) ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before u.context u.action 200 "row_updated" ∈ s.audits)
    (rowIn : FvapiSpec.Store.updateRow before old u f.now ∈ s.revisions) :
    WitnessOk world address before next e := by
  have wellFormed : FvapiSpec.Store.commandWellFormed f (.update u) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inl bad))
  have structured : FvapiSpec.Store.commandStructure before f (.update u) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inr bad))
  have shape := structured.2 old latest
  have cas : old.revision = u.expected := Classical.byContradiction fun bad =>
    noFail _ (FvapiSpec.Store.Fails.rowCAS rfl latest bad)
  obtain ⟨oldCaller, oldId⟩ := latest_key latest
  have rowNone : ids.row = none := allocation_row_none rfl allocation
  have answerNone : ids.answer = none := allocation_answer_none rfl allocation
  have canonical := FvapiProof.Store.StartupWitness.applyCanonicalOf noFail allocation success
  rw [canonical_entropy rowNone answerNone] at canonical
  obtain ⟨auditKind, content, contentKind, contentStored, auditStored⟩ :=
    stored_audit final member rootAudit auditIn
  obtain ⟨rowKind, payload, rowFound, rowValueAt, items, itemsAt, related⟩ :=
    stored_row final member rootRow rowIn
  have head := rowValueAt
  rw [rowValueAt] at rowFound
  have requestField : field (eventValue address (fromEvent e)) "request" =
      refValue (address (.audit (before.counters.request + 1))) :=
    step_field event address rootAudit
  have rowField : field (eventValue address (fromEvent e)) "row" =
      refValue (address (.row old.caller old.id (old.revision + 1))) :=
    step_field event address rootRow
  obtain ⟨attemptRef, appended, attempted⟩ := appended_attempt (old := fromRow old)
    (row := fromRow (FvapiSpec.Store.updateRow before old u f.now))
    (extra := u.attempt.map fromAttempt) final.locals itemsAt
    (by
      cases attemptAt : u.attempt <;>
        simpa [fromRow, FvapiSpec.Store.updateRow, List.map_append, attemptAt] using related)
  have latestP : Fvapi.Store.latestRow (fromState before)
      (fromAudit (FvapiSpec.Store.auditFor before u.context u.action 200
        "row_updated")).context.actor.caller
      (fromRow (FvapiSpec.Store.updateRow before old u f.now)).id = some (fromRow old) := by
    simp [FvapiProof.Store.Model.latestRowFrom, fromAudit, fromContext, fromActor, fromRow,
      FvapiSpec.Store.auditFor, FvapiSpec.Store.updateRow, oldId, latest]
  refine ⟨_, _, StartupProject.witness_update (by rw [event_command]; exact command)
    (by rw [event_caller]; exact callerAt) requestField auditKind auditStored contentKind
    contentStored rowField rowKind rowFound latestP appended attempted, ?_, r, ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_nil, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    exact wellFormed.2.2.2.2.2.1
  · obtain ⟨_, retained, _, _, fresh, _, _, _⟩ := shape
    obtain ⟨context, id, expected, action, state, resolved, entry, reason, attempt⟩ := u
    simp only at cas oldId retained fresh canonical
    subst cas oldId
    simp only [toCommand, toUpdate, toFacts, fromAudit, fromRow, FvapiSpec.Store.auditFor,
      FvapiSpec.Store.updateRow, contextSpecRoundTrip, rowStateSpecRoundTrip, Option.map_map,
      List.map_nil]
    cases oldResolved : old.resolved with
    | some kept =>
      have kept' := retained (by simp [oldResolved])
      rw [oldResolved] at kept'
      subst kept'
      simpa [Function.comp_def] using canonical
    | none =>
      cases resolved with
      | none => simpa [Function.comp_def] using canonical
      | some supplied =>
        obtain ⟨statement, request⟩ := supplied
        have ordinal := fresh ⟨statement, request⟩ rfl oldResolved
        simp only at ordinal
        subst ordinal
        simpa [Function.comp_def, fromResolved, fromCounters, toResolved] using canonical

theorem admit_stored {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {a : FvapiSpec.Store.Admission}
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootEntry : FvapiSpec.Store.LogicalRef.entry a.entry.identity ∈ e.roots)
    (rootReceipt : FvapiSpec.Store.LogicalRef.admission a.entry.identity ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before a.context "admit" 200 "admitted" ∈ s.audits)
    (entryIn : a.entry ∈ s.entries) (admitted : (a.entry.identity, a.receipt) ∈ s.admissions) :
    StartupProject.AdmitStored world (eventValue address (fromEvent e))
      (fromAudit (FvapiSpec.Store.auditFor before a.context "admit" 200 "admitted"))
      a.entry.payload a.receipt := by
  obtain ⟨auditKind, content, contentKind, contentStored, auditStored⟩ :=
    stored_audit final member rootAudit auditIn
  obtain ⟨entryKind, entryStored⟩ := stored_entry final member rootEntry entryIn
  obtain ⟨receiptKind, receiptStored⟩ := stored_admission final member rootReceipt admitted
  have requestField : field (eventValue address (fromEvent e)) "request" =
      refValue (address (.audit (before.counters.request + 1))) :=
    step_field event address rootAudit
  have entryField : field (eventValue address (fromEvent e)) "entry" =
      refValue (address (.entry (fromEntryId a.entry.identity))) :=
    step_field event address rootEntry
  have receiptField : field (eventValue address (fromEvent e)) "receipt" =
      refValue (address (.admission (fromEntryId a.entry.identity))) :=
    step_field event address rootReceipt
  exact ⟨⟨_, content, requestField, auditKind, auditStored, contentKind, contentStored⟩,
    ⟨_, entryField, entryKind, entryStored⟩, ⟨_, receiptField, receiptKind, receiptStored⟩⟩

/-- The reviewed admission's entry + expected revision = the witness's stored projections. -/
theorem admit_fields {before : FvapiSpec.Store.State} {f : FvapiSpec.Store.Facts}
    {a : FvapiSpec.Store.Admission}
    (noFail : ∀ err, ¬ FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy before
      (.admit a) f err) :
    (⟨Fvapi.Store.textAt a.entry.payload "id", Fvapi.Store.numberAt a.entry.payload "revision"⟩ :
        FvapiSpec.Store.EntryId) = a.entry.identity ∧
      FvapiSpec.Store.latestEntryRevision before a.entry.identity.id = a.expected ∧
      Fvapi.Store.numberAt a.entry.payload "admitted_ms" = f.now := by
  have wellFormed : FvapiSpec.Store.commandWellFormed f (.admit a) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inl bad))
  have structured : FvapiSpec.Store.commandStructure before f (.admit a) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inr bad))
  obtain ⟨_, _, _, idAt, revisionAt, _⟩ := wellFormed
  obtain ⟨_, admittedAt, _⟩ := structured
  simp only [FvapiProof.Store.Formats.text_equal, FvapiProof.Store.Formats.number_equal]
    at idAt revisionAt admittedAt
  refine ⟨by rw [idAt, revisionAt], ?_, admittedAt⟩
  exact Classical.byContradiction fun bad =>
    noFail _ (FvapiSpec.Store.Fails.entryCAS rfl (Or.inl bad))

theorem witness_admit_rowless_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {a : FvapiSpec.Store.Admission} {f : FvapiSpec.Store.Facts}
    {ids : FvapiSpec.Store.Selection} {r : FvapiSpec.Store.Result}
    (noFail : ∀ err, ¬ FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy before
      (.admit a) f err)
    (allocation : FvapiSpec.Store.Allocations before (.admit a) f (.ok ids))
    (success : FvapiSpec.Store.Success before f ids (.admit a) next r)
    (rowless : a.row = none) (command : e.command = "admit")
    (noRow : ∀ l ∈ e.roots, FvapiSpec.Store.rootMember l ≠ "row")
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootEntry : FvapiSpec.Store.LogicalRef.entry a.entry.identity ∈ e.roots)
    (rootReceipt : FvapiSpec.Store.LogicalRef.admission a.entry.identity ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before a.context "admit" 200 "admitted" ∈ s.audits)
    (entryIn : a.entry ∈ s.entries) (admitted : (a.entry.identity, a.receipt) ∈ s.admissions) :
    WitnessOk world address before next e := by
  have wellFormed : FvapiSpec.Store.commandWellFormed f (.admit a) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inl bad))
  obtain ⟨keysAt, casAt, nowAt⟩ := admit_fields noFail
  have rowNone : ids.row = none := allocation_row_none rfl allocation
  have answerNone : ids.answer = none := allocation_answer_none rfl allocation
  have canonical := FvapiProof.Store.StartupWitness.admitCanonical
    (FvapiProof.Store.StartupWitness.applyCanonicalOf noFail allocation success) rowless
  rw [canonical_entropy rowNone answerNone] at canonical
  have stored := admit_stored final event member rootAudit rootEntry rootReceipt auditIn entryIn
    admitted
  have absent : Fvapi.Store.member (eventValue address (fromEvent e)) "row" = none :=
    event_member_absent (e := fromEvent e) address (fun l inside => by
      obtain ⟨m, mAt, rfl⟩ := List.mem_map.mp inside
      rw [root_member_from]
      exact noRow m mAt) (by simp) (by simp) (by simp) (by simp)
  refine ⟨_, _, StartupProject.witness_admit_rowless (by rw [event_command]; exact command)
    stored absent, ?_, r, ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_nil, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    rw [nowAt]
    exact wellFormed.2.2.2.2.2.2.2.2
  · obtain ⟨context, ⟨⟨id, revision⟩, payload⟩, expected, receipt, row, attempt⟩ := a
    simp only [FvapiSpec.Store.EntryId.mk.injEq] at rowless keysAt casAt nowAt canonical
    obtain ⟨idEq, revisionEq⟩ := keysAt
    subst rowless
    simp only [toCommand, toAdmission, toEntry, toEntryId, toFacts, fromAudit,
      FvapiSpec.Store.auditFor, FvapiProof.Store.Model.latestEntryRevisionFrom, idEq, revisionEq,
      casAt, nowAt, contextSpecRoundTrip, List.map_nil, Option.map_none]
    simpa using canonical

theorem witness_admit_row_complete {s : FvapiSpec.Store.State} {world : World}
    {address : AddressMap} (final : Final s world address) {before next : FvapiSpec.Store.State}
    {e : FvapiSpec.Store.Event} (event : StepEvent before next e) (member : e ∈ s.authority)
    {a : FvapiSpec.Store.Admission} {f : FvapiSpec.Store.Facts}
    {ids : FvapiSpec.Store.Selection} {r : FvapiSpec.Store.Result} {id : String}
    {expected : Nat} {old : FvapiSpec.Store.Row}
    (noFail : ∀ err, ¬ FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy before
      (.admit a) f err)
    (allocation : FvapiSpec.Store.Allocations before (.admit a) f (.ok ids))
    (success : FvapiSpec.Store.Success before f ids (.admit a) next r)
    (rowAt : a.row = some (id, expected))
    (latest : FvapiSpec.Store.latestRow before a.context.actor.caller id = some old)
    (command : e.command = "admit") (callerAt : e.caller = a.context.actor.caller)
    (rootAudit : FvapiSpec.Store.LogicalRef.audit (before.counters.request + 1) ∈ e.roots)
    (rootRow : FvapiSpec.Store.LogicalRef.row old.caller old.id (old.revision + 1) ∈ e.roots)
    (rootEntry : FvapiSpec.Store.LogicalRef.entry a.entry.identity ∈ e.roots)
    (rootReceipt : FvapiSpec.Store.LogicalRef.admission a.entry.identity ∈ e.roots)
    (auditIn : FvapiSpec.Store.auditFor before a.context "admit" 200 "admitted" ∈ s.audits)
    (rowIn : ({ old with
        revision := old.revision + 1
        state := .added
        entry := some a.entry.identity
        reason := none
        attempts := old.attempts ++ a.attempt.toList
        seq := before.counters.change + 1
        updated := f.now } : FvapiSpec.Store.Row) ∈ s.revisions)
    (entryIn : a.entry ∈ s.entries) (admitted : (a.entry.identity, a.receipt) ∈ s.admissions) :
    WitnessOk world address before next e := by
  have wellFormed : FvapiSpec.Store.commandWellFormed f (.admit a) :=
    Classical.byContradiction fun bad => noFail _ (FvapiSpec.Store.Fails.invalid (Or.inl bad))
  obtain ⟨keysAt, casAt, nowAt⟩ := admit_fields noFail
  have cas : old.revision = expected := Classical.byContradiction fun bad =>
    noFail _ (FvapiSpec.Store.Fails.admissionRowCAS rfl rowAt latest bad)
  obtain ⟨oldCaller, oldId⟩ := latest_key latest
  have rowNone : ids.row = none := allocation_row_none rfl allocation
  have answerNone : ids.answer = none := allocation_answer_none rfl allocation
  have canonical := FvapiProof.Store.StartupWitness.applyCanonicalOf noFail allocation success
  rw [canonical_entropy rowNone answerNone] at canonical
  have stored := admit_stored final event member rootAudit rootEntry rootReceipt auditIn entryIn
    admitted
  obtain ⟨rowKind, payload, rowFound, rowValueAt, items, itemsAt, related⟩ :=
    stored_row final member rootRow rowIn
  have rowMember : Fvapi.Store.member (eventValue address (fromEvent e)) "row" =
      some (refValue (address (.row old.caller old.id (old.revision + 1)))) :=
    step_member event address rootRow
  obtain ⟨attemptRef, appended, attempted⟩ := appended_attempt (old := fromRow old)
    (extra := a.attempt.map fromAttempt) final.locals itemsAt
    (by cases attemptAt : a.attempt <;> simpa [fromRow, List.map_append, attemptAt] using related)
  rw [← rowValueAt] at appended
  have latest' : FvapiSpec.Store.latestRow before old.caller old.id = some old := by
    rw [oldCaller, oldId]
    exact latest
  have latestP : Fvapi.Store.latestRow (fromState before)
      (textAt (eventValue address (fromEvent e)) "caller_id") (textAt payload "id") =
        some (fromRow old) := by
    have callerEq : (fromEvent e).caller = old.caller := by
      rw [oldCaller]
      exact callerAt
    have idEq : textAt payload "id" = old.id := by
      rw [rowValueAt]
      simp [rowValue, textAt, jsonObject, StartupProject.member_object, fromRow]
    rw [event_caller, callerEq, idEq, FvapiProof.Store.Model.latestRowFrom, latest']
    rfl
  refine ⟨_, _, StartupProject.witness_admit_row (by rw [event_command]; exact command) stored
    rowMember rowKind rowFound latestP appended attempted, ?_, r, ?_⟩
  · simp only [toFacts, FvapiSpec.Store.Facts.Valid, List.map_nil, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    rw [nowAt]
    exact wellFormed.2.2.2.2.2.2.2.2
  · obtain ⟨context, ⟨⟨entryId, revision⟩, entryPayload⟩, expected', receipt, row, attempt⟩ := a
    simp only [FvapiSpec.Store.EntryId.mk.injEq] at rowAt keysAt casAt nowAt canonical
    obtain ⟨idEq, revisionEq⟩ := keysAt
    subst rowAt cas oldId
    simp only [toCommand, toAdmission, toEntry, toEntryId, toFacts, fromAudit, fromRow,
      FvapiSpec.Store.auditFor, FvapiProof.Store.Model.latestEntryRevisionFrom, idEq, revisionEq,
      casAt, nowAt, contextSpecRoundTrip, List.map_nil, Option.map_map]
    simpa [Function.comp_def] using canonical

end Witness

/-! Dispatch: every accepted serial step is identity or exactly one re-derivable stored event. -/
section Dispatch

open Fvapi.Store Fvapi.Json
open FvapiProof.Store.StartupBind

/-- The roots `extend` stamps on its event, at that event's operation number. -/
def extendRoots (operation : Nat) (audits : List FvapiSpec.Store.Audit)
    (origins : List FvapiSpec.Store.Origin) (rows : List FvapiSpec.Store.Row)
    (entries : List FvapiSpec.Store.Entry) (answers : List FvapiSpec.Store.Answer)
    (admissions : List (FvapiSpec.Store.EntryId × Value)) (deliveries : List Value)
    (descriptors : List FvapiSpec.Store.AnyRecordRef) : List FvapiSpec.Store.LogicalRef :=
  audits.map (fun a => .audit a.ordinal) ++ origins.map (fun o => .origin o.caller o.id) ++
    rows.map (fun r => .row r.caller r.id r.revision) ++ entries.map (fun e => .entry e.identity) ++
    answers.map (fun a => .answer a.caller a.id) ++ admissions.map (fun a => .admission a.1) ++
    deliveries.map (fun _ => .delivery operation) ++ descriptors.map .descriptor

theorem step_event_extend (before : FvapiSpec.Store.State) (tag caller : String)
    (audits : List FvapiSpec.Store.Audit) (origins : List FvapiSpec.Store.Origin)
    (rows : List FvapiSpec.Store.Row) (entries : List FvapiSpec.Store.Entry)
    (answers : List FvapiSpec.Store.Answer) (admissions : List (FvapiSpec.Store.EntryId × Value))
    (deliveries : List Value) (descriptors : List FvapiSpec.Store.AnyRecordRef)
    (auditsAt : ∀ a ∈ audits, a.ordinal = before.counters.request + 1)
    (names : ((extendRoots (before.counters.operation + 1) audits origins rows entries answers
      admissions deliveries descriptors).map FvapiSpec.Store.rootMember).Nodup) :
    StepEvent before (FvapiSpec.Store.extend before tag caller audits origins rows entries answers
        admissions deliveries descriptors)
      ⟨before.counters.operation + 1, before.generation + 1, tag, caller,
        extendRoots (before.counters.operation + 1) audits origins rows entries answers
          admissions deliveries descriptors⟩ := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, fun l inside l' inside' same => unique_pick names inside inside'
    same⟩
  · intro k inside
    simp only [extendRoots, List.mem_append, List.mem_map] at inside
    rcases inside with ((((((⟨a, member, same⟩ | ⟨_, _, impossible⟩) | ⟨_, _, impossible⟩) |
      ⟨_, _, impossible⟩) | ⟨_, _, impossible⟩) | ⟨_, _, impossible⟩) | ⟨_, _, impossible⟩) |
      ⟨_, _, impossible⟩
    · cases same
      exact auditsAt a member
    all_goals cases impossible
  · intro op inside
    simp only [extendRoots, List.mem_append, List.mem_map] at inside
    rcases inside with ((((((⟨_, _, impossible⟩ | ⟨_, _, impossible⟩) | ⟨_, _, impossible⟩) |
      ⟨_, _, impossible⟩) | ⟨_, _, impossible⟩) | ⟨_, _, impossible⟩) | ⟨_, _, same⟩) |
      ⟨_, _, impossible⟩
    all_goals first | cases impossible | (cases same; rfl)

theorem step_member_final {before next s : FvapiSpec.Store.State} {e : FvapiSpec.Store.Event}
    (event : StepEvent before next e) (grows : Grows next s) : e ∈ s.authority :=
  grows.2.2.2.2.2.2.2.2.subset (by rw [event.extended]; simp)

/-- One accepted serial step: identity (noop, existing provision), or one stored event with its
re-deriving witness. -/
theorem apply_step {s : FvapiSpec.Store.State} {world : World} {address : AddressMap}
    (final : Final s world address) {before next : FvapiSpec.Store.State}
    {c : FvapiSpec.Store.Command} {f : FvapiSpec.Store.Facts} {r : FvapiSpec.Store.Result}
    (valid : before.Valid) (factsValid : f.Valid)
    (applied : FvapiSpec.Store.Apply FvapiSpec.Store.structuralPolicy before c f next (.ok r))
    (grows : Grows next s) :
    next = before ∨ ∃ e, StepEvent before next e ∧ WitnessOk world address before next e := by
  have applied₀ := applied
  cases applied with
  | accepted noFail allocation success =>
    have success₀ := success
    have audits := grows.1.subset
    have origins := grows.2.1.subset
    have revisions := grows.2.2.1.subset
    have entries := grows.2.2.2.1.subset
    have answers := grows.2.2.2.2.1.subset
    have admissions := grows.2.2.2.2.2.1.subset
    have deliveries := grows.2.2.2.2.2.2.1.subset
    cases success with
    | @requestNew ctx intent key id origin row rowId unused originAt rowAt =>
      subst originAt rowAt
      right
      have event := step_event_extend before "request-created" ctx.actor.caller
        [FvapiSpec.Store.auditFor before ctx "request" 202 "queued"]
        [FvapiSpec.Store.newOrigin before ctx id .request (FvapiSpec.Store.intentKeys intent)
          (some intent) key]
        [FvapiSpec.Store.firstRow before (FvapiSpec.Store.newOrigin before ctx id .request
          (FvapiSpec.Store.intentKeys intent) (some intent) key) f.now] [] [] [] [] []
        (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_created_complete final event (step_member_final event grows)
        factsValid applied₀ unused rfl rfl
        (by simp [extendRoots, FvapiSpec.Store.auditFor])
        (by simp [extendRoots, FvapiSpec.Store.newOrigin])
        (by simp [extendRoots, FvapiSpec.Store.firstRow, FvapiSpec.Store.newOrigin])
        (audits (by simp [FvapiSpec.Store.extend])) (origins (by simp [FvapiSpec.Store.extend]))
        (revisions (by simp [FvapiSpec.Store.extend]))⟩
    | @requestReplay ctx intent key origin row replayed _ _ =>
      right
      have event := step_event_extend before "request-replay" ctx.actor.caller
        [FvapiSpec.Store.auditFor before ctx "request" 202 "replay"] [] [] [] [] [] [] []
        (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_replay_complete final event (step_member_final event grows) valid
        applied₀ replayed rfl rfl (by simp [extendRoots, FvapiSpec.Store.auditFor])
        (audits (by simp [FvapiSpec.Store.extend]))⟩
    | @lookupHit lookup entry id receipt answer selected issued answerId answerAt =>
      subst answerAt
      right
      have event := step_event_extend before "lookup-hit" lookup.context.actor.caller
        [FvapiSpec.Store.auditFor before lookup.context "lookup" 200 "hit"] [] [] []
        [⟨lookup.context.actor.caller, id, before.counters.request + 1, f.now, lookup.basis,
          .lookup lookup.keys (some entry)⟩] [] [receipt] []
        (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_hit_complete final event (step_member_final event grows) noFail
        allocation success₀ selected issued answerId rfl
        (by simp [extendRoots, FvapiSpec.Store.auditFor]) (by simp [extendRoots])
        (by simp [extendRoots]) (audits (by simp [FvapiSpec.Store.extend]))
        (answers (by simp [FvapiSpec.Store.extend]))
        (deliveries (by simp [FvapiSpec.Store.extend]))⟩
    | @missNew lookup rowId answerId origin row answer selected _ rowAt answerAt originAt rowEq
        answerEq =>
      subst originAt rowEq answerEq
      right
      have event := step_event_extend before "lookup-miss-new" lookup.context.actor.caller
        [FvapiSpec.Store.auditFor before lookup.context "lookup" 404 "miss"]
        [FvapiSpec.Store.newOrigin before lookup.context rowId .miss lookup.keys none none]
        [FvapiSpec.Store.firstRow before (FvapiSpec.Store.newOrigin before lookup.context rowId
          .miss lookup.keys none none) f.now] []
        [⟨lookup.context.actor.caller, answerId, before.counters.request + 1, f.now,
          lookup.basis, .lookup lookup.keys none⟩] [] [] []
        (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_miss_new_complete final event (step_member_final event grows)
        noFail allocation success₀ selected rowAt answerAt rfl
        (by simp [extendRoots, FvapiSpec.Store.auditFor])
        (by simp [extendRoots, FvapiSpec.Store.firstRow, FvapiSpec.Store.newOrigin])
        (by simp [extendRoots]) (audits (by simp [FvapiSpec.Store.extend]))
        (origins (by simp [FvapiSpec.Store.extend])) (revisions (by simp [FvapiSpec.Store.extend]))
        (answers (by simp [FvapiSpec.Store.extend]))⟩
    | @missCoalesce lookup old row id answer selected coalesced answerAt rowEq answerEq =>
      subst rowEq answerEq
      right
      have event := step_event_extend before "lookup-miss-coalesce" lookup.context.actor.caller
        [FvapiSpec.Store.auditFor before lookup.context "lookup" 404 "miss"] []
        [FvapiSpec.Store.incrementMiss before old f.now] []
        [⟨lookup.context.actor.caller, id, before.counters.request + 1, f.now, lookup.basis,
          .lookup lookup.keys none⟩] [] [] []
        (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_miss_coalesce_complete final event (step_member_final event grows)
        noFail allocation success₀ selected coalesced answerAt rfl
        (by simp [extendRoots, FvapiSpec.Store.auditFor]) (by simp [extendRoots])
        (audits (by simp [FvapiSpec.Store.extend])) (answers (by simp [FvapiSpec.Store.extend]))⟩
    | @check check id answer outcome answerAt answerEq _ =>
      subst answerEq
      right
      have event := step_event_extend before "check-answer" check.context.actor.caller
        [FvapiSpec.Store.auditFor before check.context "check" 200 outcome] [] [] []
        [⟨check.context.actor.caller, id, before.counters.request + 1, f.now, check.basis,
          .check check.entry check.spec check.input check.output check.accept check.full
            check.verification⟩] [] [check.issuance] []
        (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_check_complete (outcome := outcome) final event
        (step_member_final event grows) noFail allocation success₀ answerAt rfl
        (by simp [extendRoots, FvapiSpec.Store.auditFor])
        (by simp [extendRoots]) (by simp [extendRoots])
        (audits (by simp [FvapiSpec.Store.extend])) (answers (by simp [FvapiSpec.Store.extend]))
        (deliveries (by simp [FvapiSpec.Store.extend]))⟩
    | @update u old row latest rowEq =>
      subst rowEq
      right
      obtain ⟨oldCaller, oldId⟩ := latest_key latest
      have event := step_event_extend before "row-update" u.context.actor.caller
        [FvapiSpec.Store.auditFor before u.context u.action 200 "row_updated"] []
        [FvapiSpec.Store.updateRow before old u f.now] [] [] [] [] []
        (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_update_complete final event (step_member_final event grows) noFail
        allocation success₀ latest rfl rfl (by simp [extendRoots, FvapiSpec.Store.auditFor])
        (by simp [extendRoots, FvapiSpec.Store.updateRow])
        (audits (by simp [FvapiSpec.Store.extend]))
        (revisions (by simp [FvapiSpec.Store.extend]))⟩
    | @admit a rows shape =>
      right
      rcases shape with ⟨rowless, rfl⟩ | ⟨id, expected, old, rowAt, latest, rfl⟩
      · have event := step_event_extend before "admit" a.context.actor.caller
          [FvapiSpec.Store.auditFor before a.context "admit" 200 "admitted"] [] [] [a.entry] []
          [(a.entry.identity, a.receipt)] [] []
          (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
        exact ⟨_, event, witness_admit_rowless_complete final event (step_member_final event grows)
          noFail allocation success₀ rowless rfl
          (by simp [extendRoots, FvapiSpec.Store.rootMember])
          (by simp [extendRoots, FvapiSpec.Store.auditFor]) (by simp [extendRoots])
          (by simp [extendRoots]) (audits (by simp [FvapiSpec.Store.extend]))
          (entries (by simp [FvapiSpec.Store.extend]))
          (admissions (by simp [FvapiSpec.Store.extend]))⟩
      · have event := step_event_extend before "admit" a.context.actor.caller
          [FvapiSpec.Store.auditFor before a.context "admit" 200 "admitted"] []
          [{ old with
            revision := old.revision + 1
            state := .added
            entry := some a.entry.identity
            reason := none
            attempts := old.attempts ++ a.attempt.toList
            seq := before.counters.change + 1
            updated := f.now }] [a.entry] [] [(a.entry.identity, a.receipt)] [] []
          (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
        exact ⟨_, event, witness_admit_row_complete final event (step_member_final event grows)
          noFail allocation success₀ rowAt latest rfl rfl
          (by simp [extendRoots, FvapiSpec.Store.auditFor]) (by simp [extendRoots])
          (by simp [extendRoots]) (by simp [extendRoots])
          (audits (by simp [FvapiSpec.Store.extend])) (revisions (by simp [FvapiSpec.Store.extend]))
          (entries (by simp [FvapiSpec.Store.extend]))
          (admissions (by simp [FvapiSpec.Store.extend]))⟩
    | @issue caller receipt =>
      right
      have event := step_event_extend before "issue-reference" caller [] [] [] [] [] []
        [receipt] [] (by simp) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_issue_complete final event (step_member_final event grows) applied₀
        rfl rfl (by simp [extendRoots]) (deliveries (by simp [FvapiSpec.Store.extend]))⟩
    | @failure failure =>
      right
      have event := step_event_extend before "semantic-failure" failure.context.actor.caller
        [FvapiSpec.Store.auditFor before failure.context failure.route failure.status
          failure.outcome] [] [] [] [] [] [] []
        (by simp [FvapiSpec.Store.auditFor]) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_failure_complete final event (step_member_final event grows)
        applied₀ rfl (by simp [extendRoots, FvapiSpec.Store.auditFor])
        (audits (by simp [FvapiSpec.Store.extend]))⟩
    | @provisionNew caller ref _ =>
      right
      have event := step_event_extend before "provision" caller [] [] [] [] [] [] [] [ref]
        (by simp) (by simp [extendRoots, FvapiSpec.Store.rootMember])
      exact ⟨_, event, witness_provision_complete final event (step_member_final event grows)
        applied₀ rfl rfl (by simp [extendRoots])⟩
    | provisionExisting _ => exact Or.inl rfl
    | noop => exact Or.inl rfl

end Dispatch

end FvapiProof.Store.StartupStep
