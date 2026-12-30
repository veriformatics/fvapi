import FvapiSpec.Store.Graph
import FvapiSpec.Store.Commands

/-! S3 completeness: the reviewed representation reads the address map only at authority roots
(and refs the valid state makes roots), so it transfers between address maps agreeing there —
PostReadValid's address ↔ replay's bindings (support agreement, R6). -/
namespace FvapiProof.Store.StartupCongruence

open FvapiSpec.Store Fvapi.Json

/-- Two address maps agree on a set of logical refs. -/
def Agree (A B : AddressMap) (refs : List LogicalRef) : Prop :=
  ∀ logical ∈ refs, A logical = B logical

theorem event_value_congr {A B : AddressMap} {event : Event} (agree : Agree A B event.roots) :
    eventValue A event = eventValue B event := by
  unfold eventValue
  congr 2
  apply List.map_congr_left
  intro logical member
  rw [agree logical member]

theorem origin_value_congr {A B : AddressMap} {origin : Origin}
    (agree : A (.audit origin.request) = B (.audit origin.request)) :
    originValue A origin = originValue B origin := by
  simp only [originValue, agree]

theorem row_value_congr {A B : AddressMap} {head : Value} {row : Row}
    (originAgree : A (.origin row.caller row.id) = B (.origin row.caller row.id))
    (resolvedAgree : ∀ x ∈ row.resolved, A (.audit x.request) = B (.audit x.request)) :
    rowValue A head row = rowValue B head row := by
  unfold rowValue
  rw [originAgree]
  congr 3
  cases resolvedAt : row.resolved with
  | none => rfl
  | some x =>
    have same := resolvedAgree x (by simp [resolvedAt])
    simp only [optionalValue, Option.toList_some, List.map_cons, List.map_nil, same]

theorem answer_value_congr {A B : AddressMap} {answer : Answer}
    (agree : A (.audit answer.request) = B (.audit answer.request)) :
    answerValue A answer = answerValue B answer := by
  simp only [answerValue, agree]

theorem index_item_value_congr {A B : AddressMap} {item : IndexItem}
    (agree : ∀ logical, (match item with
      | .entry e | .entryHead e => logical = .entry e
      | .row caller id rev | .openMiss caller _ id rev => logical = .row caller id rev
      | .idempotency caller _ row => logical = .origin caller row
      | _ => False) → A logical = B logical) :
    indexItemValue A item = indexItemValue B item := by
  cases item with
  | entry e => simp only [indexItemValue, agree (.entry e) rfl]
  | entryHead e => simp only [indexItemValue, agree (.entry e) rfl]
  | row caller id rev => simp only [indexItemValue, agree (.row caller id rev) rfl]
  | openMiss caller keys id rev => simp only [indexItemValue, agree (.row caller id rev) rfl]
  | idempotency caller key row => simp only [indexItemValue, agree (.origin caller row) rfl]
  | spec _ _ => rfl
  | digest _ _ => rfl
  | subject _ _ => rfl


/-- Every logical ref of a valid state is an authority root. -/
theorem logical_root {s : State} (valid : s.Valid) {logical : LogicalRef}
    (member : logical ∈ logicalRefs s) : logical ∈ s.authority.flatMap Event.roots :=
  valid.2.2.1.2.2.1.subset member

theorem root_event {s : State} {logical : LogicalRef}
    (member : logical ∈ s.authority.flatMap Event.roots) :
    ∃ event ∈ s.authority, logical ∈ event.roots := by
  simpa only [List.mem_flatMap] using member

theorem root_of_event {s : State} {logical : LogicalRef} {event : Event}
    (inside : event ∈ s.authority) (member : logical ∈ event.roots) :
    logical ∈ s.authority.flatMap Event.roots :=
  List.mem_flatMap.mpr ⟨event, inside, member⟩

theorem origin_request_root {s : State} (valid : s.Valid) {origin : Origin}
    (member : origin ∈ s.origins) :
    LogicalRef.audit origin.request ∈ s.authority.flatMap Event.roots := by
  have originRoot := logical_root valid (logical := .origin origin.caller origin.id)
    (by simp only [logicalRefs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inl
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨origin, member, rfl⟩)))))))
  obtain ⟨event, inside, rooted⟩ := root_event originRoot
  exact root_of_event inside ((valid.2.2.2.1.1 event inside origin member rooted).2.1)

theorem answer_request_root {s : State} (valid : s.Valid) {answer : Answer}
    (member : answer ∈ s.answers) :
    LogicalRef.audit answer.request ∈ s.authority.flatMap Event.roots := by
  have answerRoot := logical_root valid (logical := .answer answer.caller answer.id)
    (by simp only [logicalRefs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inl
      (Or.inr ⟨answer, member, rfl⟩))))
  obtain ⟨event, inside, rooted⟩ := root_event answerRoot
  exact root_of_event inside ((valid.2.2.2.1.2.1 event inside answer member rooted).2)


theorem row_origin_root {s : State} (valid : s.Valid) {row : Row} (member : row ∈ s.revisions) :
    LogicalRef.origin row.caller row.id ∈ s.authority.flatMap Event.roots := by
  obtain ⟨rowValid, originIn, _⟩ := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 row member
  obtain ⟨sameCaller, sameId, _⟩ := rowValid.1
  rw [sameCaller, sameId]
  exact logical_root valid (by
    simp only [logicalRefs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨row.origin, originIn, rfl⟩)))))))

theorem row_root {s : State} (valid : s.Valid) {row : Row} (member : row ∈ s.revisions) :
    LogicalRef.row row.caller row.id row.revision ∈ s.authority.flatMap Event.roots :=
  logical_root valid (by
    simp only [logicalRefs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨row, member, rfl⟩))))))


/-- Entries enter only through admit, together with their admission receipt. -/
def EntriesAdmitted (s : State) : Prop :=
  ∀ entry ∈ s.entries, ∃ receipt, (entry.identity, receipt) ∈ s.admissions

theorem success_entries {s : State} {facts : Facts} {ids : Selection} {c : Command} {next : State}
    {result : Result} (success : Success s facts ids c next result) (admitted : EntriesAdmitted s) :
    EntriesAdmitted next := by
  cases success with
  | admit _ =>
    intro entry member
    simp only [extend, List.mem_append, List.mem_singleton] at member ⊢
    rcases member with old | fresh
    · obtain ⟨receipt, found⟩ := admitted entry old
      exact ⟨receipt, Or.inl found⟩
    · subst fresh
      exact ⟨_, Or.inr rfl⟩
  | provisionExisting _ => exact admitted
  | noop => exact admitted
  | _ =>
    intro entry member
    simp only [extend, List.mem_append, List.not_mem_nil, or_false] at member
    obtain ⟨receipt, found⟩ := admitted entry member
    exact ⟨receipt, by simp only [extend, List.mem_append]; exact Or.inl found⟩

theorem apply_entries {policy : OwnerPolicy} {s : State} {c : Command} {f : Facts} {next : State}
    {result : Except Error Result} (applied : Apply policy s c f next result)
    (admitted : EntriesAdmitted s) : EntriesAdmitted next := by
  cases applied with
  | rejected _ => exact admitted
  | accepted _ _ success => exact success_entries success admitted

theorem serial_entries {policy : OwnerPolicy} {s : State} {commands : List (Command × Facts)}
    {next : State} {results : List (Except Error Result)}
    (serial : Serial policy s commands next results) (admitted : EntriesAdmitted s) :
    EntriesAdmitted next := by
  induction serial with
  | nil => exact admitted
  | cons applied _ ih => exact ih (apply_entries applied admitted)

theorem replay_entries {before : State} {events : List Event} {final : State}
    (replayed : ReplayFrom before events final) (admitted : EntriesAdmitted before) :
    EntriesAdmitted final := by
  induction replayed with
  | nil => exact admitted
  | batch _ _ batched _ _ _ ih =>
    apply ih
    cases batched with
    | noEffects _ _ => exact admitted
    | publish serial _ _ =>
      have kept := serial_entries serial admitted
      exact kept
    | exhausted _ _ _ => exact admitted

theorem replay_admitted {s : State} (replayed : ReplayAuthority s) : EntriesAdmitted s := by
  obtain ⟨genesis, ⟨_, genesisAt, _⟩, replay⟩ := replayed
  refine replay_entries replay ?_
  intro entry inside
  rw [genesisAt] at inside
  simp at inside

theorem entry_admission_root {s : State} (valid : s.Valid) (admitted : EntriesAdmitted s)
    {entry : Entry} (member : entry ∈ s.entries) :
    LogicalRef.admission entry.identity ∈ s.authority.flatMap Event.roots := by
  obtain ⟨receipt, found⟩ := admitted entry member
  exact logical_root valid (by
    simp only [logicalRefs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨_, found, rfl⟩)))


/-- A row's resolution names a request audit that is a root: the revision that first resolved
it carried that audit (CausalBindings), later revisions retain it (State.Valid). -/
theorem resolved_request_root {s : State} (valid : s.Valid) :
    ∀ (bound : Nat) {row : Row}, row ∈ s.revisions → row.revision ≤ bound →
      ∀ x ∈ row.resolved, LogicalRef.audit x.request ∈ s.authority.flatMap Event.roots := by
  intro bound
  induction bound with
  | zero =>
    intro row member small x _
    have positive := ((valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 row member).1).1.2.2.2.1
    omega
  | succ bound ih =>
    intro row member small x resolvedAt
    obtain ⟨event, inside, rooted⟩ := root_event (row_root valid member)
    have causal := (valid.2.2.2.1.2.2.2.1 event inside row member rooted).2 x resolvedAt
    by_cases fresh : ∀ previous ∈ s.revisions, previous.caller = row.caller →
        previous.id = row.id → previous.revision + 1 = row.revision → previous.resolved = none
    · exact root_of_event inside (causal fresh)
    · simp only [Classical.not_forall] at fresh
      obtain ⟨previous, previousIn, sameCaller, sameId, consecutive, resolvedSome⟩ := fresh
      have retained := (valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 previous previousIn row member
        sameCaller sameId (by omega)).2.2
      have previousResolved : previous.resolved = row.resolved :=
        retained (by cases h : previous.resolved <;> simp_all)
      exact ih previousIn (by omega) x (by rw [previousResolved]; exact resolvedAt)


theorem meaning_congr_admitted {s : State} {A B : AddressMap} {w : World} {logical : LogicalRef}
    {ref : AnyRecordRef} {p : Value} (valid : s.Valid) (admitted : EntriesAdmitted s)
    (agree : Agree A B (s.authority.flatMap Event.roots))
    (member : logical ∈ s.authority.flatMap Event.roots) (meaning : Meaning s A w logical ref p) :
    Meaning s B w logical ref p := by
  obtain ⟨refAt, stored, facts⟩ := meaning
  refine ⟨refAt.trans (agree logical member), stored, ?_⟩
  cases logical with
  | entry id =>
    obtain ⟨kind, entry, entryIn, identity, payloadAt, admission⟩ := facts
    refine ⟨kind, entry, entryIn, identity, payloadAt, ?_⟩
    rw [admission, agree _ (identity ▸ entry_admission_root valid admitted entryIn)]
  | origin caller id =>
    obtain ⟨kind, origin, originIn, sameCaller, sameId, payloadAt⟩ := facts
    exact ⟨kind, origin, originIn, sameCaller, sameId,
      payloadAt.trans (origin_value_congr (agree _ (origin_request_root valid originIn)))⟩
  | row caller id revision =>
    obtain ⟨kind, row, rowIn, sameCaller, sameId, sameRevision, payloadAt, items, history,
      related⟩ := facts
    refine ⟨kind, row, rowIn, sameCaller, sameId, sameRevision, payloadAt.trans ?_, items,
      history, related⟩
    exact row_value_congr (agree _ (row_origin_root valid rowIn))
      (fun x inside => agree _ (resolved_request_root valid row.revision rowIn (Nat.le_refl _) x
        inside))
  | audit ordinal => exact facts
  | answer caller id =>
    obtain ⟨kind, answer, answerIn, sameCaller, sameId, payloadAt⟩ := facts
    exact ⟨kind, answer, answerIn, sameCaller, sameId,
      payloadAt.trans (answer_value_congr (agree _ (answer_request_root valid answerIn)))⟩
  | admission id => exact facts
  | delivery operation => exact facts
  | descriptor original => exact facts

theorem meaning_congr {s : State} {A B : AddressMap} {w : World} {logical : LogicalRef}
    {ref : AnyRecordRef} {p : Value} (valid : s.Valid) (replayed : ReplayAuthority s)
    (agree : Agree A B (s.authority.flatMap Event.roots))
    (member : logical ∈ s.authority.flatMap Event.roots) (meaning : Meaning s A w logical ref p) :
    Meaning s B w logical ref p :=
  meaning_congr_admitted valid (replay_admitted replayed) agree member meaning

theorem delivery_congr {s : State} {A B : AddressMap}
    (agree : Agree A B (s.authority.flatMap Event.roots)) (exact : DeliveryEventExact s A) :
    DeliveryEventExact s B := by
  intro event inside delivery deliveryIn rooted
  obtain ⟨named, audits, answers⟩ := exact event inside delivery deliveryIn rooted
  refine ⟨named, fun audit auditIn auditRoot => ?_, fun answer answerIn answerRoot => ?_⟩
  · rw [← agree _ (root_of_event inside auditRoot)]
    exact audits audit auditIn auditRoot
  · rw [← agree _ (root_of_event inside answerRoot)]
    exact answers answer answerIn answerRoot

#print axioms meaning_congr


theorem entry_root {s : State} (valid : s.Valid) {entry : Entry} (member : entry ∈ s.entries) :
    LogicalRef.entry entry.identity ∈ s.authority.flatMap Event.roots :=
  logical_root valid (by
    simp only [logicalRefs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨entry, member, rfl⟩)))))))

theorem origin_root {s : State} (valid : s.Valid) {origin : Origin} (member : origin ∈ s.origins) :
    LogicalRef.origin origin.caller origin.id ∈ s.authority.flatMap Event.roots :=
  logical_root valid (by
    simp only [logicalRefs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨origin, member, rfl⟩)))))))

theorem audit_root {s : State} (valid : s.Valid) {audit : Audit} (member : audit ∈ s.audits) :
    LogicalRef.audit audit.ordinal ∈ s.authority.flatMap Event.roots :=
  logical_root valid (by
    simp only [logicalRefs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨audit, member, rfl⟩)))))

theorem answer_root {s : State} (valid : s.Valid) {answer : Answer} (member : answer ∈ s.answers) :
    LogicalRef.answer answer.caller answer.id ∈ s.authority.flatMap Event.roots :=
  logical_root valid (by
    simp only [logicalRefs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨answer, member, rfl⟩))))

theorem events_value_congr {A B : AddressMap} {events roots : List Event}
    (agree : Agree A B (roots.flatMap Event.roots)) (sub : ∀ e ∈ events, e ∈ roots) :
    events.map (eventValue A) = events.map (eventValue B) := by
  apply List.map_congr_left
  intro event member
  exact event_value_congr fun logical rooted =>
    agree logical (List.mem_flatMap.mpr ⟨event, sub event member, rooted⟩)

theorem index_item_root {s : State} (valid : s.Valid) {covered : Nat} {kind : IndexKind}
    {item : IndexItem} (denotes : IndexDenotes (restrict s covered) kind item) :
    ∀ logical, (match item with
      | .entry e | .entryHead e => logical = .entry e
      | .row caller id rev | .openMiss caller _ id rev => logical = .row caller id rev
      | .idempotency caller _ row => logical = .origin caller row
      | _ => False) → logical ∈ s.authority.flatMap Event.roots := by
  intro logical shape
  have entryIn : ∀ {e : Entry}, e ∈ (restrict s covered).entries → e ∈ s.entries :=
    fun inside => (List.mem_filter.mp inside).1
  have rowIn : ∀ {r : Row}, r ∈ (restrict s covered).revisions → r ∈ s.revisions :=
    fun inside => (List.mem_filter.mp inside).1
  have originIn : ∀ {o : Origin}, o ∈ (restrict s covered).origins → o ∈ s.origins :=
    fun inside => (List.mem_filter.mp inside).1
  have latestIn : ∀ {caller id : String} {r : Row},
      latestRow (restrict s covered) caller id = some r →
      r ∈ s.revisions ∧ r.caller = caller ∧ r.id = id := by
    intro caller id r found
    unfold latestRow at found
    have inside := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
    have checked := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    exact ⟨rowIn inside, checked.1, checked.2⟩
  cases kind <;> cases item <;> simp only [IndexDenotes] at denotes <;> simp only at shape
  case entries.entry id =>
    obtain ⟨entry, inside, same⟩ := denotes
    subst shape; rw [← same]; exact entry_root valid (entryIn inside)
  case entryHeads.entryHead id =>
    obtain ⟨entry, inside, same, _⟩ := denotes
    subst shape; rw [← same]; exact entry_root valid (entryIn inside)
  case rows.row caller id revision =>
    obtain ⟨r, found, sameRevision⟩ := denotes
    obtain ⟨inside, sameCaller, sameId⟩ := latestIn found
    subst shape; rw [← sameCaller, ← sameId, ← sameRevision]; exact row_root valid inside
  case openMiss.openMiss caller keys id revision =>
    obtain ⟨r, found, sameId, sameRevision⟩ := denotes
    unfold coalescingRow at found
    have current := List.mem_of_find?_eq_some found
    have checked := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    have inside : r ∈ s.revisions := rowIn (List.mem_filter.mp current).1
    subst shape; rw [← checked.1.1.1, ← sameId, ← sameRevision]; exact row_root valid inside
  case idempotency.idempotency caller key row =>
    obtain ⟨o, found, sameId⟩ := denotes
    unfold idempotentOrigin at found
    have inside := originIn (List.mem_of_find?_eq_some found)
    have checked := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    subst shape; rw [← checked.1.1, ← sameId]; exact origin_root valid inside

#print axioms index_item_root


theorem tail_bytes_congr {A B : AddressMap} {events roots : List Event}
    (agree : Agree A B (roots.flatMap Event.roots)) (sub : ∀ e ∈ events, e ∈ roots) :
    tailBytes (eventValue A) events = tailBytes (eventValue B) events := by
  unfold tailBytes
  congr 1
  apply List.map_congr_left
  intro event member
  rw [event_value_congr fun logical rooted =>
    agree logical (List.mem_flatMap.mpr ⟨event, sub event member, rooted⟩)]

theorem view_congr {limits : Limits} {s : State} {A B : AddressMap} {w : World}
    {kind : IndexKind} {view : Value} (valid : s.Valid)
    (agree : Agree A B (s.authority.flatMap Event.roots))
    (represented : ViewRepresentation limits s A w kind view) :
    ViewRepresentation limits s B w kind view := by
  unfold ViewRepresentation at represented ⊢
  obtain ⟨coveredLe, countEq, bytesEq, countLe, bytesLe, checkpoint⟩ := represented
  refine ⟨coveredLe, countEq, bytesEq.trans (tail_bytes_congr agree
    (fun e inside => List.mem_of_mem_drop inside)), countLe, bytesLe, ?_⟩
  rcases checkpoint with none | ⟨reference, payload, items, at₁, at₂, at₃, at₄, source, chunks,
    sources, exact⟩
  · exact Or.inl none
  · refine Or.inr ⟨reference, payload, items, at₁, at₂, at₃, at₄, ?_, ?_, sources, exact⟩
    · rw [← events_value_congr agree (fun e inside => List.mem_of_mem_take inside)]
      exact source
    · have same : items.map (indexItemValue A) = items.map (indexItemValue B) := by
        apply List.map_congr_left
        intro item member
        exact index_item_value_congr fun logical shape =>
          agree logical (index_item_root valid ((exact.2.2 item).mp member) logical shape)
      rw [← same]
      exact chunks

/-- The reviewed representation reads the address only at authority roots. -/
theorem representation_congr {hash : Hash} {limits : Limits} {s : State} {A B : AddressMap}
    {w : World} {root : RecordRef .generation} (represented : Representation hash limits s A w root)
    (agree : Agree A B (s.authority.flatMap Event.roots)) :
    Representation hash limits s B w root := by
  obtain ⟨limitsValid, committed, replayed, delivery, closure, meaning, cross, generation,
    found, callers, founder, store, number, operation, request, answer, change, catalog,
    authority, requests, answers, changes, views⟩ := represented
  have valid := committed.1
  refine ⟨limitsValid, committed, replayed, delivery_congr agree delivery, closure,
    fun logical member => ?_, cross, generation, found, callers, founder, store, number,
    operation, request, answer, change, catalog, ?_, ?_, ?_, ?_,
    fun kind member => view_congr valid agree (views kind member)⟩
  · obtain ⟨p, means⟩ := meaning logical member
    refine ⟨p, ?_⟩
    rw [← agree logical member]
    exact meaning_congr valid replayed agree member means
  · rw [← events_value_congr agree (fun e inside => inside)]
    exact authority
  · have same : s.audits.map (fun a => refValue (A (.audit a.ordinal))) =
        s.audits.map (fun a => refValue (B (.audit a.ordinal))) := by
      apply List.map_congr_left
      intro audit member
      rw [agree _ (audit_root valid member)]
    rw [← same]
    exact requests
  · have same : s.answers.map (fun a => refValue (A (.answer a.caller a.id))) =
        s.answers.map (fun a => refValue (B (.answer a.caller a.id))) := by
      apply List.map_congr_left
      intro answer member
      rw [agree _ (answer_root valid member)]
    rw [← same]
    exact answers
  · have same : s.revisions.map (fun r => refValue (A (.row r.caller r.id r.revision))) =
        s.revisions.map (fun r => refValue (B (.row r.caller r.id r.revision))) := by
      apply List.map_congr_left
      intro row member
      rw [agree _ (row_root valid member)]
    rw [← same]
    exact changes

#print axioms representation_congr

#print axioms answer_request_root

#print axioms row_value_congr

end FvapiProof.Store.StartupCongruence
