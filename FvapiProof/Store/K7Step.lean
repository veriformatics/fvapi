import FvapiProof.Store.N6Chain
import FvapiProof.Store.StartupProject
import FvapiProof.Store.K2Index
import Fvapi.Store.GraphBy

open private Fvapi.Store.propose Fvapi.Store.typedProposal from Fvapi.Store.Apply

/-! Store walks SW-K7: the delivery conjunct over one serial step. A typed proposal = its state or
one `extend` of it; given the committed invariant `deliveryEventsExact before a`, agreement of the
candidate map with `a` on OLD audit/answer roots and reviewed validity (roots unique across events,
every OLD record's ref rooted in an OLD event), the full `deliveryEventsExact` of the proposal = the
step join with the original `deliveryAnswer` (`deliveryEventsStepFull`, the proof oracle). -/
namespace FvapiProof.Store.K7Step

open Fvapi.Store

/-! ### The frozen pair body + the oracle -/

/-- The frozen body of one (event, delivery) pair over given audit + answer lists. -/
def body (address : AddressMap) (check : Fvapi.Json.Value → Answer → Bool) (audits : List Audit)
    (answers : List Answer) (event : Event) (delivery : Nat × Fvapi.Json.Value) : Bool :=
  if (LogicalRef.delivery delivery.1) ∈ event.roots then
    audits.all (fun audit => if (LogicalRef.audit audit.ordinal) ∈ event.roots then
      decide (field delivery.2 "request" = refValue (address (.audit audit.ordinal)))
      else true) &&
    answers.all (fun answer => if (LogicalRef.answer answer.caller answer.id) ∈ event.roots then
      check delivery.2 answer else true)
  else true

/-- The proof oracle: the step join with the original `deliveryAnswer` (its `entryAt` join). -/
def deliveryEventsStepFull (before proposal : State) (address : AddressMap) : Bool :=
  (proposal.authority.drop before.authority.length).all fun event =>
    (proposal.deliveries.drop before.deliveries.length).all
      (body address (deliveryAnswer proposal address)
        (proposal.audits.drop before.audits.length) (proposal.answers.drop before.answers.length)
        event)

theorem exact_body (s : State) (address : AddressMap) :
    deliveryEventsExact s address = s.authority.toList.all fun event =>
      s.deliveries.toList.all
        (body address (deliveryAnswer s address) s.audits.toList s.answers.toList event) := by
  simp only [deliveryEventsExact, FvapiProof.Store.Hist.all_eq]
  rfl

theorem all_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons]
    rw [h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-! ### Splitting the full check at one appended event -/

/-- The full check over `OLD ++ NEW` lists = the NEW event × NEW deliveries join over NEW audits +
answers, when the OLD pairs passed, OLD bindings agree, NEW roots sit in the NEW event alone and
every OLD record is rooted in an OLD event. -/
theorem exact_append {Eo : List Event} {ev : Event} {Do Dn : List (Nat × Fvapi.Json.Value)}
    {Ao An : List Audit} {No Nn : List Answer} {a a' : AddressMap}
    {chk chk' : Fvapi.Json.Value → Answer → Bool}
    (inv : Eo.all (fun e => Do.all (body a chk Ao No e)) = true)
    (agreeAudit : ∀ x ∈ Ao, a' (.audit x.ordinal) = a (.audit x.ordinal))
    (keepChk : ∀ d ∈ Do, ∀ n ∈ No, chk d.2 n = true → chk' d.2 n = true)
    (oldNotNew : ∀ e ∈ Eo, ∀ r ∈ e.roots, r ∉ ev.roots)
    (newDel : ∀ d ∈ Dn, LogicalRef.delivery d.1 ∈ ev.roots)
    (newAud : ∀ x ∈ An, LogicalRef.audit x.ordinal ∈ ev.roots)
    (newAns : ∀ n ∈ Nn, LogicalRef.answer n.caller n.id ∈ ev.roots)
    (oldDel : ∀ d ∈ Do, ∃ e ∈ Eo, LogicalRef.delivery d.1 ∈ e.roots)
    (oldAud : ∀ x ∈ Ao, ∃ e ∈ Eo, LogicalRef.audit x.ordinal ∈ e.roots)
    (oldAns : ∀ n ∈ No, ∃ e ∈ Eo, LogicalRef.answer n.caller n.id ∈ e.roots) :
    (Eo ++ [ev]).all (fun e => (Do ++ Dn).all (body a' chk' (Ao ++ An) (No ++ Nn) e)) =
      Dn.all (body a' chk' An Nn ev) := by
  have notOld : ∀ e ∈ Eo, ∀ r, r ∈ ev.roots → r ∉ e.roots :=
    fun e he r hr hold => oldNotNew e he r hold hr
  have notNew : ∀ r, (∃ e ∈ Eo, r ∈ e.roots) → r ∉ ev.roots := by
    rintro r ⟨e, he, hr⟩
    exact oldNotNew e he r hr
  have oldPart : Eo.all (fun e => (Do ++ Dn).all (body a' chk' (Ao ++ An) (No ++ Nn) e)) =
      true := by
    rw [List.all_eq_true]
    intro e he
    rw [List.all_append, Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true]
      intro d hd
      have orig := List.all_eq_true.mp (List.all_eq_true.mp inv e he) d hd
      unfold body at orig ⊢
      by_cases hmem : LogicalRef.delivery d.1 ∈ e.roots
      case neg => simp only [hmem, ↓reduceIte]
      simp only [hmem, ↓reduceIte, Bool.and_eq_true, List.all_append, List.all_eq_true] at orig ⊢
      obtain ⟨audOk, ansOk⟩ := orig
      refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ⟨fun n hn => ?_, fun n hn => ?_⟩⟩
      · have h := audOk x hx
        rw [agreeAudit x hx]
        exact h
      · have out := notOld e he _ (newAud x hx)
        simp only [out, ↓reduceIte]
      · have h := ansOk n hn
        by_cases root : LogicalRef.answer n.caller n.id ∈ e.roots
        case neg => simp only [root, ↓reduceIte]
        simp only [root, ↓reduceIte] at h ⊢
        exact keepChk d hd n hn h
      · have out := notOld e he _ (newAns n hn)
        simp only [out, ↓reduceIte]
    · rw [List.all_eq_true]
      intro d hd
      have out := notOld e he _ (newDel d hd)
      simp only [body, out, ↓reduceIte]
  have newPart : (Do ++ Dn).all (body a' chk' (Ao ++ An) (No ++ Nn) ev) =
      Dn.all (body a' chk' An Nn ev) := by
    have dropOld : Do.all (body a' chk' (Ao ++ An) (No ++ Nn) ev) = true := by
      rw [List.all_eq_true]
      intro d hd
      have out := notNew _ (oldDel d hd)
      simp only [body, out, ↓reduceIte]
    rw [List.all_append, dropOld, Bool.true_and]
    apply all_congr_mem
    intro d _
    unfold body
    by_cases hmem : LogicalRef.delivery d.1 ∈ ev.roots
    case neg => simp only [hmem, ↓reduceIte]
    simp only [hmem, ↓reduceIte, List.all_append]
    have audOld : Ao.all (fun audit => if LogicalRef.audit audit.ordinal ∈ ev.roots then
        decide (field d.2 "request" = refValue (a' (.audit audit.ordinal))) else true) = true := by
      rw [List.all_eq_true]
      intro x hx
      have out := notNew _ (oldAud x hx)
      simp only [out, ↓reduceIte]
    have ansOld : No.all (fun answer => if LogicalRef.answer answer.caller answer.id ∈ ev.roots
        then chk' d.2 answer else true) = true := by
      rw [List.all_eq_true]
      intro n hn
      have out := notNew _ (oldAns n hn)
      simp only [out, ↓reduceIte]
    rw [audOld, ansOld, Bool.true_and, Bool.true_and]
  rw [List.all_append, oldPart, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
    newPart]

#print axioms exact_append

/-! ### One `extend` step -/

/-- `extend`'s new event. -/
def newEvent (s : State) (tag caller : String) (audits : List Audit) (origins : List Origin)
    (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) : Event :=
  ⟨s.counters.operation + 1, s.generation + 1, tag, caller,
    audits.map (fun a => LogicalRef.audit a.ordinal) ++
    origins.map (fun o => LogicalRef.origin o.caller o.id) ++
    rows.map (fun r => LogicalRef.row r.caller r.id r.revision) ++
    entries.map (fun e => LogicalRef.entry e.identity) ++
    answers.map (fun a => LogicalRef.answer a.caller a.id) ++
    admissions.map (fun a => LogicalRef.admission a.1) ++
    deliveries.map (fun _ => LogicalRef.delivery (s.counters.operation + 1)) ++
    descriptors.map LogicalRef.descriptor⟩

theorem extend_step (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    let ev := newEvent s tag caller audits origins rows entries answers admissions deliveries
      descriptors
    let p := extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors
    p.authority.toList = s.authority.toList ++ [ev] ∧
      p.deliveries.toList =
        s.deliveries.toList ++ deliveries.map (fun v => (s.counters.operation + 1, v)) ∧
      p.audits.toList = s.audits.toList ++ audits ∧
      p.answers.toList = s.answers.toList ++ answers ∧
      p.entries.toList = s.entries.toList ++ entries ∧
      (deliveries ≠ [] → LogicalRef.delivery (s.counters.operation + 1) ∈ ev.roots) ∧
      (∀ x ∈ audits, LogicalRef.audit x.ordinal ∈ ev.roots) ∧
      (∀ n ∈ answers, LogicalRef.answer n.caller n.id ∈ ev.roots) := by
  intro ev p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [p, ev, extend, newEvent, FvapiProof.Store.Hist.toList_pushMany]
  · simp only [p, extend, FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]
  · simp only [p, extend, FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]
  · simp only [p, extend, FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]
  · simp only [p, extend, FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]
  · intro nonempty
    obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    have here : LogicalRef.delivery (s.counters.operation + 1) ∈
        (v :: rest).map (fun _ => LogicalRef.delivery (s.counters.operation + 1)) := by
      simp only [List.map_cons, List.mem_cons, true_or]
    simp only [ev, newEvent, List.mem_append, here, true_or, or_true]
  · intro x hx
    have here : LogicalRef.audit x.ordinal ∈ audits.map (fun a => LogicalRef.audit a.ordinal) :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    simp only [ev, newEvent, List.mem_append, here, true_or]
  · intro n hn
    have here : LogicalRef.answer n.caller n.id ∈
        answers.map (fun a => LogicalRef.answer a.caller a.id) :=
      List.mem_map.mpr ⟨n, hn, rfl⟩
    simp only [ev, newEvent, List.mem_append, here, true_or, or_true]

/-! ### Reviewed validity, production side -/

open FvapiSpec.StoreModel in
/-- Roots are unique across events. -/
theorem roots_nodup {s : State} (valid : (toState s).Valid) :
    (s.authority.toList.flatMap Event.roots).Nodup := by
  have nd := valid.2.2.1.2.1
  simp only [toState, chron_eq, List.flatMap_map, toEvent] at nd
  rw [← List.map_flatMap] at nd
  exact List.Pairwise.of_map toLogicalRef (fun _ _ hne heq => hne (heq ▸ rfl)) nd

open FvapiSpec.StoreModel in
/-- A spec root of a converted state = a production root of the same name. -/
theorem rooted_of_spec {s : State} {r : Fvapi.Store.LogicalRef}
    (rooted : toLogicalRef r ∈ (toState s).authority.flatMap FvapiSpec.Store.Event.roots) :
    ∃ e ∈ s.authority.toList, r ∈ e.roots := by
  simp only [toState, chron_eq, List.flatMap_map, List.mem_flatMap, toEvent, List.mem_map]
    at rooted
  obtain ⟨e, he, r', hr', same⟩ := rooted
  have back := congrArg fromLogicalRef same
  simp only [logicalRefRoundTrip] at back
  exact ⟨e, he, back ▸ hr'⟩

open FvapiSpec.StoreModel in
theorem delivery_rooted {s : State} (valid : (toState s).Valid) {d : Nat × Fvapi.Json.Value}
    (hd : d ∈ s.deliveries.toList) :
    ∃ e ∈ s.authority.toList, LogicalRef.delivery d.1 ∈ e.roots := by
  have here : FvapiSpec.Store.LogicalRef.delivery d.1 ∈
      (toState s).deliveries.map (fun r => FvapiSpec.Store.LogicalRef.delivery r.1) := by
    simp only [toState, chron_eq]
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  apply rooted_of_spec (r := LogicalRef.delivery d.1)
  apply valid.2.2.1.2.2.1.subset
  simp only [FvapiSpec.Store.logicalRefs, List.mem_append, toLogicalRef, here, true_or, or_true]

open FvapiSpec.StoreModel in
theorem audit_rooted {s : State} (valid : (toState s).Valid) {x : Audit}
    (hx : x ∈ s.audits.toList) :
    ∃ e ∈ s.authority.toList, LogicalRef.audit x.ordinal ∈ e.roots := by
  have here : FvapiSpec.Store.LogicalRef.audit x.ordinal ∈
      (toState s).audits.map (fun a => FvapiSpec.Store.LogicalRef.audit a.ordinal) := by
    simp only [toState, chron_eq, List.map_map]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  apply rooted_of_spec (r := LogicalRef.audit x.ordinal)
  apply valid.2.2.1.2.2.1.subset
  simp only [FvapiSpec.Store.logicalRefs, List.mem_append, toLogicalRef, here, true_or, or_true]

open FvapiSpec.StoreModel in
theorem answer_rooted {s : State} (valid : (toState s).Valid) {n : Answer}
    (hn : n ∈ s.answers.toList) :
    ∃ e ∈ s.authority.toList, LogicalRef.answer n.caller n.id ∈ e.roots := by
  have here : FvapiSpec.Store.LogicalRef.answer n.caller n.id ∈
      (toState s).answers.map (fun a => FvapiSpec.Store.LogicalRef.answer a.caller a.id) := by
    simp only [toState, chron_eq, List.map_map]
    exact List.mem_map.mpr ⟨n, hn, rfl⟩
  apply rooted_of_spec (r := LogicalRef.answer n.caller n.id)
  apply valid.2.2.1.2.2.1.subset
  simp only [FvapiSpec.Store.logicalRefs, List.mem_append, toLogicalRef, here, true_or, or_true]

/-! ### OLD successes survive the step -/

theorem deliveryAnswer_keep {before after : State} {a a' : AddressMap} {d : Fvapi.Json.Value}
    {n : Answer} (agree : a' (.answer n.caller n.id) = a (.answer n.caller n.id))
    (entries : ∀ id x, entryAt before id = some x → entryAt after id = some x)
    (ok : deliveryAnswer before a d n = true) : deliveryAnswer after a' d n = true := by
  unfold deliveryAnswer at ok ⊢
  rw [agree]
  cases hres : n.result with
  | lookup keys ident =>
    cases ident with
    | none => simp only [hres, Bool.and_false, Bool.false_eq_true] at ok
    | some identity =>
      simp only [hres] at ok ⊢
      cases hat : entryAt before identity with
      | none => simp only [hat, Option.any_none, Bool.and_false, Bool.false_eq_true] at ok
      | some x =>
        rw [entries identity x hat]
        rw [hat] at ok
        exact ok
  | check identity spec input output accept full verification =>
    simp only [hres] at ok ⊢
    cases hat : entryAt before identity with
    | none => simp only [hat, Option.any_none, Bool.and_false, Bool.false_eq_true] at ok
    | some x =>
      rw [entries identity x hat]
      rw [hat] at ok
      exact ok

theorem entryAt_append {before after : State} {added : List Entry}
    (grown : after.entries.toList = before.entries.toList ++ added) :
    ∀ id x, entryAt before id = some x → entryAt after id = some x := by
  intro id x found
  simp only [entryAt, FvapiProof.Store.Hist.find?_eq] at found ⊢
  rw [grown, List.find?_append, found]
  rfl

/-! ### The reduction at one `extend` -/

/-- The full delivery check of a one-`extend` proposal = the oracle step join, given the committed
invariant, agreement on OLD audit/answer roots and reviewed validity before + after. -/
theorem exact_extend {before : State} {tag caller : String} {audits : List Audit}
    {origins : List Origin} {rows : List Row} {entries : List Entry} {answers : List Answer}
    {admissions : List (EntryId × Fvapi.Json.Value)} {deliveries : List Fvapi.Json.Value}
    {descriptors : List AnyRecordRef} {a a' : AddressMap}
    (inv : deliveryEventsExact before a = true)
    (validBefore : (FvapiSpec.StoreModel.toState before).Valid)
    (validNext : (FvapiSpec.StoreModel.toState (extend before tag caller audits origins rows
      entries answers admissions deliveries descriptors)).Valid)
    (agreeAudit : ∀ x ∈ before.audits.toList, a' (.audit x.ordinal) = a (.audit x.ordinal))
    (agreeAnswer : ∀ n ∈ before.answers.toList,
      a' (.answer n.caller n.id) = a (.answer n.caller n.id)) :
    deliveryEventsExact (extend before tag caller audits origins rows entries answers admissions
        deliveries descriptors) a' =
      deliveryEventsStepFull before (extend before tag caller audits origins rows entries answers
        admissions deliveries descriptors) a' := by
  obtain ⟨hA, hD, hAu, hAn, hE, newDel, newAud, newAns⟩ :=
    extend_step before tag caller audits origins rows entries answers admissions deliveries
      descriptors
  generalize newEvent before tag caller audits origins rows entries answers admissions
    deliveries descriptors = ev at hA newDel newAud newAns
  have nodup := roots_nodup validNext
  rw [hA, List.flatMap_append, List.nodup_append] at nodup
  have oldNotNew : ∀ e ∈ before.authority.toList, ∀ r ∈ e.roots, r ∉ ev.roots := by
    intro e he r hr hnew
    exact nodup.2.2 r (List.mem_flatMap.mpr ⟨e, he, hr⟩) r
      (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hnew) rfl
  rw [exact_body, hA, hD, hAu, hAn]
  unfold deliveryEventsStepFull
  simp only [FvapiProof.Store.Hist.drop_eq, hA, hD, hAu, hAn, FvapiProof.Store.Hist.length_eq,
    List.drop_left, List.all_cons, List.all_nil, Bool.and_true]
  rw [exact_body] at inv
  exact exact_append inv agreeAudit
    (fun d _ n hn => deliveryAnswer_keep (agreeAnswer n hn) (entryAt_append hE))
    oldNotNew
    (fun d hd => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
      exact newDel (List.ne_nil_of_mem hv))
    newAud newAns
    (fun d hd => delivery_rooted validBefore hd)
    (fun x hx => audit_rooted validBefore hx)
    (fun n hn => answer_rooted validBefore hn)

#print axioms exact_extend

/-! ### The conjunction boundary: the shipped answer join = the original -/

open FvapiProof.Store.StartupProject in
theorem entryValue_inj {x y : EntryId} (same : entryValue x = entryValue y) : x = y := by
  have hid := congrArg (fun v => member v "id") same
  have hrev := congrArg (fun v => member v "revision") same
  simp only [entryValue, jsonObject, member_object] at hid hrev
  cases x
  cases y
  simp only [EntryId.mk.injEq]
  simp_all
  omega

open FvapiProof.Store.StartupProject in
theorem result_field (a : AddressMap) (n : Answer) :
    field (answerValue a n) "result" = answerResultValue n.result := by
  simp [answerValue, jsonObject, field, member_object]

open FvapiProof.Store.StartupProject in
theorem lookup_status (keys : Keys) (entry : Option EntryId) :
    textAt (field (answerResultValue (.lookup keys entry)) "verification") "status" = "" := by
  have absent : member (answerResultValue (.lookup keys entry)) "verification" = none := by
    cases entry <;> simp [answerResultValue, optionalValue, jsonObject, member_object]
  simp only [field, absent, Option.getD_none]
  rfl

open FvapiProof.Store.StartupProject in
theorem check_verification (entry : EntryId) (spec : String) (input output : BlobRef)
    (accept full : Bool) (verification : CheckVerification) :
    field (answerResultValue (.check entry spec input output accept full verification))
      "verification" = verificationValue verification := by
  simp [answerResultValue, jsonObject, field, member_object]

open FvapiProof.Store.StartupProject in
theorem check_status (entry : EntryId) (spec : String) (input output : BlobRef)
    (accept full : Bool) (verification : CheckVerification) :
    textAt (field (answerResultValue (.check entry spec input output accept full verification))
      "verification") "status" =
      match verification with
      | .certificate _ => "kernel_certificate" | .compiled => "compiled_evaluation"
      | .failed => "failed" := by
  rw [check_verification]
  cases verification <;> simp [verificationValue, jsonObject, textAt, member_object]

open FvapiProof.Store.StartupProject in
theorem check_certificate (entry : EntryId) (spec : String) (input output : BlobRef)
    (accept full : Bool) (ref : BlobRef) :
    field (field (answerResultValue (.check entry spec input output accept full
      (.certificate ref))) "verification") "certificate" = blobValue ref := by
  rw [check_verification]
  simp [verificationValue, jsonObject, field, member_object]

theorem recordAt_ref (world : World) (r : AnyRecordRef) :
    world.recordAt (refValue r) = world.records r := by
  simp only [World.recordAt, FvapiProof.Store.Formats.object_ref_value]

/-- With unique identities the oldest entry of an identity is any entry holding it. -/
theorem entryAt_unique {p : State} {e : Entry}
    (unique : (p.entries.toList.map Entry.identity).Nodup) (member : e ∈ p.entries.toList) :
    entryAt p e.identity = some e := by
  simp only [entryAt, FvapiProof.Store.Hist.find?_eq]
  cases found : p.entries.toList.find? (fun x => x.identity == e.identity) with
  | none =>
    have := List.find?_eq_none.mp found e member
    simp at this
  | some x =>
    have xMember := List.mem_of_find?_eq_some found
    have xSame : x.identity = e.identity := by
      have := List.find?_some found
      simpa using this
    have := FvapiProof.Store.K2Index.inj_of_nodup_map unique xMember member xSame
    rw [this]

/-- Inside the shipped check: a NEW delivery `v` whose P17 cross check passed (`deliveryBinding`)
and a NEW answer `n` whose bound record is its meaning (`answerValue`) — the step answer join = the
original `deliveryAnswer` (`entryAt` join). -/
theorem deliveryAnswer_step {p : State} {a : AddressMap} {world : World} {v : Fvapi.Json.Value}
    {n : Answer} (binding : deliveryBinding p world v = true)
    (stored : world.records (a (.answer n.caller n.id)) = some (answerValue a n))
    (unique : (p.entries.toList.map Entry.identity).Nodup) :
    deliveryAnswer p a v n = deliveryAnswerStep a v n := by
  have declaredAt : ∀ ref, member v "answer" = some ref →
      ref = refValue (a (.answer n.caller n.id)) → world.recordAt ref = some (answerValue a n) :=
    fun ref _ same => by rw [same, recordAt_ref, stored]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro full
    unfold deliveryAnswer at full
    unfold deliveryAnswerStep
    simp only [Bool.and_eq_true] at full ⊢
    obtain ⟨declared, rest⟩ := full
    refine ⟨declared, ?_⟩
    cases hres : n.result with
    | lookup keys ident =>
      cases ident with
      | none => simp [hres] at rest
      | some identity =>
        simp only [hres, Bool.and_eq_true] at rest ⊢
        exact rest.1
    | check identity spec input output accept full' verification =>
      simp only [hres, Bool.and_eq_true] at rest ⊢
      obtain ⟨entryOk, found⟩ := rest
      refine ⟨entryOk, ?_⟩
      cases verification with
      | certificate ref =>
        simp only [Option.any_eq_true, decide_eq_true_eq] at found ⊢
        obtain ⟨_, _, answerOk, _⟩ := found
        exact answerOk
      | compiled => rfl
      | failed => rfl
  · intro step
    unfold deliveryAnswerStep at step
    unfold deliveryAnswer
    simp only [Bool.and_eq_true] at step ⊢
    obtain ⟨declared, rest⟩ := step
    refine ⟨declared, ?_⟩
    have declaredEq : ∀ ref, member v "answer" = some ref →
        ref = refValue (a (.answer n.caller n.id)) := by
      intro ref hm
      rw [hm] at declared
      simpa using declared
    unfold deliveryBinding at binding
    simp only [FvapiProof.Store.Hist.any_eq, List.any_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at binding
    obtain ⟨e, eMember, ⟨eEntry, _⟩, branch⟩ := binding
    have noCert : textAt (field (field (answerValue a n) "result") "verification") "status" ≠
        "kernel_certificate" →
        (member v "answer").any (fun reference => recordCheck world reference fun answer =>
          decide (field (field answer "result") "entry" = field v "entry" ∧
            textAt (field (field answer "result") "verification") "status" =
              "kernel_certificate" ∧
            field v "offered" = .arr [field e.payload "archive",
              field (field (field answer "result") "verification") "certificate"])) = false := by
      intro notKc
      cases hm : member v "answer" with
      | none => rfl
      | some ref =>
        simp only [Option.any_some, recordCheck, declaredAt ref hm (declaredEq ref hm)]
        simp [notKc]
    cases hres : n.result with
    | lookup keys ident =>
      cases ident with
      | none => simp [hres] at rest
      | some identity =>
        simp only [hres, Bool.and_eq_true, decide_eq_true_eq] at rest ⊢
        refine ⟨rest, ?_⟩
        have same : e.identity = identity := entryValue_inj (eEntry.trans rest)
        rw [← same, entryAt_unique unique eMember]
        have off := noCert (by rw [result_field, hres, lookup_status]; decide)
        rcases branch with ⟨offered, _⟩ | cert
        · simp only [Option.any_some, decide_eq_true_eq]
          exact offered
        · rw [off] at cert
          cases cert
    | check identity spec input output accept full' verification =>
      simp only [hres, Bool.and_eq_true, decide_eq_true_eq] at rest ⊢
      obtain ⟨entryOk, answerPart⟩ := rest
      refine ⟨entryOk, ?_⟩
      have same : e.identity = identity := entryValue_inj (eEntry.trans entryOk)
      rw [← same, entryAt_unique unique eMember]
      simp only [Option.any_some]
      cases verification with
      | certificate ref =>
        simp only [decide_eq_true_eq] at answerPart ⊢
        refine ⟨answerPart, ?_⟩
        have present : member v "answer" = some (refValue (a (.answer n.caller n.id))) := by
          unfold field at answerPart
          cases hm : member v "answer" with
          | none =>
            rw [hm] at answerPart
            simp [refValue, jsonObject, Fvapi.Json.Value.object] at answerPart
          | some x =>
            rw [hm] at answerPart
            simp only [Option.getD_some] at answerPart
            rw [answerPart]
        rcases branch with ⟨_, allNot⟩ | cert
        · rw [present] at allNot
          simp only [Option.all_some, recordAt_ref, stored, Option.all_some, decide_eq_true_eq,
            result_field, hres, check_status] at allNot
          exact absurd rfl allNot
        · rw [present] at cert
          simp only [Option.any_some, recordCheck, recordAt_ref, stored, decide_eq_true_eq,
            result_field, hres, check_certificate] at cert
          exact cert.2.2
      | compiled =>
        have off := noCert (by rw [result_field, hres, check_status]; decide)
        rcases branch with ⟨offered, _⟩ | cert
        · simpa using offered
        · rw [off] at cert
          cases cert
      | failed =>
        have off := noCert (by rw [result_field, hres, check_status]; decide)
        rcases branch with ⟨offered, _⟩ | cert
        · simpa using offered
        · rw [off] at cert
          cases cert

#print axioms deliveryAnswer_step

/-! ### Typed proposals: the state itself or one `extend` delivering the command's P17 values -/

/-- A proposal's step shape over its state + command. -/
def StepShape (s : State) (c : Command) (p : State) : Prop :=
  p = s ∨ ∃ (tag caller : String) (audits : List Audit) (origins : List Origin) (rows : List Row)
    (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef),
    p = extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors ∧ ∀ v ∈ deliveries, (Kind.deliveryReceipt, v) ∈ commandValues c

theorem require_eq_ok {α : Type} {o : Option α} {x : α} : require o = .ok x ↔ o = some x := by
  cases o <;> simp [require]

theorem propose_shape {s : State} {c : Command} {facts : Facts} {ids : Selection}
    {next : State} {r : Result} (ok : Fvapi.Store.propose s c facts ids = .ok (next, r)) :
    StepShape s c next := by
  simp only [Fvapi.Store.propose] at ok
  repeat' (first
    | split at ok
    | (obtain ⟨_, _, ok⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ok))
  all_goals (try simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok)
  all_goals (try obtain ⟨rfl, -⟩ := ok)
  all_goals first
    | exact .inl rfl
    | (refine .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, ?_⟩
       simp_all [commandValues, require_eq_ok]
       done)
    | cases ok

theorem typedProposal_shape (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) :
    StepShape state command (Fvapi.Store.typedProposal policy state command facts).1 := by
  simp only [Fvapi.Store.typedProposal, Id.run]
  repeat' split
  all_goals first
    | exact .inl rfl
    | exact propose_shape ‹Fvapi.Store.propose _ _ _ _ = Except.ok _›

/-! ### Address congruence -/

theorem exact_congr {s : State} {a a' : AddressMap}
    (agreeAudit : ∀ x ∈ s.audits.toList, a' (.audit x.ordinal) = a (.audit x.ordinal))
    (agreeAnswer : ∀ n ∈ s.answers.toList,
      a' (.answer n.caller n.id) = a (.answer n.caller n.id)) :
    deliveryEventsExact s a' = deliveryEventsExact s a := by
  rw [exact_body, exact_body]
  apply all_congr_mem
  intro e _
  apply all_congr_mem
  intro d _
  unfold body
  split
  · congr 1
    · apply all_congr_mem
      intro x hx
      rw [agreeAudit x hx]
    · apply all_congr_mem
      intro n hn
      split
      · unfold deliveryAnswer
        rw [agreeAnswer n hn]
      · rfl
  · rfl

/-! ### The shipped checker = the frozen keyed checker on a serial step -/

theorem step_body (before p : State) (a : AddressMap) :
    deliveryEventsStep before p a = (p.authority.drop before.authority.length).all fun event =>
      (p.deliveries.drop before.deliveries.length).all
        (body a (fun v n => deliveryAnswerStep a v n) (p.audits.drop before.audits.length)
          (p.answers.drop before.answers.length) event) := by
  unfold deliveryEventsStep
  apply all_congr_mem
  intro e _
  apply all_congr_mem
  intro d _
  unfold body
  simp only [rootsHaveDelivery_iff, rootsHaveAudit_iff, rootsHaveAnswer_iff]

theorem stepFull_eq_step {before p : State} {a : AddressMap} {world : World}
    (bindings : ∀ d ∈ p.deliveries.drop before.deliveries.length,
      deliveryBinding p world d.2 = true)
    (answers : ∀ n ∈ p.answers.drop before.answers.length,
      world.records (a (.answer n.caller n.id)) = some (answerValue a n))
    (unique : (p.entries.toList.map Entry.identity).Nodup) :
    deliveryEventsStepFull before p a = deliveryEventsStep before p a := by
  rw [step_body]
  unfold deliveryEventsStepFull
  apply all_congr_mem
  intro e _
  apply all_congr_mem
  intro d hd
  unfold body
  split
  · congr 1
    apply all_congr_mem
    intro n hn
    split
    · exact deliveryAnswer_step (bindings d hd) (answers n hn) unique
    · rfl
  · rfl

#print axioms stepFull_eq_step

/-! ### The shipped construction check = the frozen keyed check on one serial step -/

open FvapiSpec.StoreModel in
theorem entries_nodup {s : State} (valid : (toState s).Valid) :
    (s.entries.toList.map Entry.identity).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, entriesNodup, _⟩ := valid
  simp only [toState, chron_eq, List.map_map] at entriesNodup
  rw [List.Nodup, List.pairwise_map] at entriesNodup ⊢
  exact entriesNodup.imp fun hne heq => hne (by simp only [Function.comp_apply, toEntry, heq])

open FvapiSpec.StoreModel in
theorem answers_nodup {s : State} (valid : (toState s).Valid) :
    (s.answers.toList.map fun a => (a.caller, a.id)).Nodup := by
  obtain ⟨_, _, _, _, _, _, answersNodup, _⟩ := valid
  simp only [toState, chron_eq, List.map_map] at answersNodup
  rw [List.Nodup, List.pairwise_map] at answersNodup ⊢
  exact answersNodup.imp fun hne heq =>
    hne (by simpa only [Function.comp_apply, toAnswer] using heq)

/-- A NEW answer root's passed meaning check = its bound record is its `answerValue`. -/
theorem meaning_answer {gen : GenOracle} {p : State} {addr : AddressMap} {world : World}
    {n : Answer} (unique : (p.answers.toList.map fun a => (a.caller, a.id)).Nodup)
    (member : n ∈ p.answers.toList)
    (ok : logicalMeaningBy gen p addr world (.answer n.caller n.id) = true) :
    world.records (addr (.answer n.caller n.id)) = some (answerValue addr n) := by
  unfold logicalMeaningBy at ok
  cases hrec : world.records (addr (.answer n.caller n.id)) with
  | none => simp only [hrec, Bool.false_eq_true] at ok
  | some payload =>
    simp only [hrec, meaningBy, meaning, true_and, not_true_eq_false, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, FvapiProof.Store.Hist.any_eq, List.any_eq_true] at ok
    obtain ⟨-, ans, ansMem, hc, hi, hp⟩ := ok
    have same : ans = n := FvapiProof.Store.K2Index.inj_of_nodup_map unique ansMem member
      (by rw [hc, hi])
    rw [hp, same]

/-- A NEW delivery's P17 value passed its cross check ⇒ its `deliveryBinding`. -/
theorem binding_of_cross {gen : GenOracle} {hash : Hash} {p : State} {world : World}
    {c : Command} {v : Fvapi.Json.Value}
    (cross : (commandValues c).all (fun value => decide (PayloadAdmissible value.1 value.2) &&
      crossRecordBy gen hash p world value.1 value.2) = true)
    (mem : (Kind.deliveryReceipt, v) ∈ commandValues c) : deliveryBinding p world v = true := by
  have h := List.all_eq_true.mp cross _ mem
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  simp only [crossRecordBy, crossRecord] at h2
  unfold recordCheck at h2
  split at h2
  · simp only [Bool.false_eq_true] at h2
  · simp only [Bool.and_eq_true] at h2
    exact h2.2

/-- Six-conjunct congruence at the third conjunct, given the first two. -/
theorem conj_congr {c1 c2 c3 c3' c4 c5 c6 : Bool} (h : c1 = true → c2 = true → c3' = c3) :
    (c1 && c2 && c3' && c4 && c5 && c6) = (c1 && c2 && c3 && c4 && c5 && c6) := by
  cases c1 <;> cases c2 <;> simp_all

/-- Inside the shipped check, on one serial step: the step delivery conjunct = the full one. -/
theorem step_eq_exact {gen : GenOracle} {hash : Hash} {input : CheckedInput} {p : State}
    {world : World} {a : AddressMap}
    (shape : StepShape input.before input.command p)
    (inv : deliveryEventsExact input.before a = true)
    (validBefore : (FvapiSpec.StoreModel.toState input.before).Valid)
    (validNext : (FvapiSpec.StoreModel.toState p).Valid)
    (agreeAudit : ∀ x ∈ input.before.audits.toList,
      input.address (.audit x.ordinal) = a (.audit x.ordinal))
    (agreeAnswer : ∀ n ∈ input.before.answers.toList,
      input.address (.answer n.caller n.id) = a (.answer n.caller n.id))
    (cross : (commandValues input.command).all (fun value =>
      decide (PayloadAdmissible value.1 value.2) &&
        crossRecordBy gen hash p world value.1 value.2) = true)
    (meanings : ((p.authority.drop input.before.authority.length).flatMap Event.roots).all
      (logicalMeaningBy gen p input.address world) = true) :
    deliveryEventsStep input.before p input.address = deliveryEventsExact p input.address := by
  rcases shape with same | ⟨tag, caller, audits, origins, rows, entries, answers, admissions,
    deliveries, descriptors, hp, dmem⟩
  · subst same
    have empty : deliveryEventsStep input.before input.before input.address = true := by
      simp only [deliveryEventsStep, FvapiProof.Store.Hist.drop_eq,
        FvapiProof.Store.Hist.length_eq, List.drop_length, List.all_nil]
    rw [empty, exact_congr agreeAudit agreeAnswer, inv]
  · subst hp
    obtain ⟨hA, hD, _, hAn, _, _, _, newAns⟩ :=
      extend_step input.before tag caller audits origins rows entries answers admissions
        deliveries descriptors
    rw [exact_extend inv validBefore validNext agreeAudit agreeAnswer]
    refine (stepFull_eq_step (world := world) ?_ ?_ (entries_nodup validNext)).symm
    · intro d hd
      simp only [FvapiProof.Store.Hist.drop_eq, hD, FvapiProof.Store.Hist.length_eq,
        List.drop_left] at hd
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
      exact binding_of_cross cross (dmem v hv)
    · intro n hn
      simp only [FvapiProof.Store.Hist.drop_eq, hAn, FvapiProof.Store.Hist.length_eq,
        List.drop_left] at hn
      have rooted := newAns n hn
      simp only [FvapiProof.Store.Hist.drop_eq, hA, FvapiProof.Store.Hist.length_eq,
        List.drop_left, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.all_eq_true] at meanings
      refine meaning_answer (answers_nodup validNext) ?_ (meanings _ rooted)
      rw [hAn]
      exact List.mem_append_right _ hn

/-- The shipped keyed checker = the frozen keyed checker on one serial step (step shape, committed
invariant, reviewed validity before + after, agreement on OLD audit/answer bindings). -/
theorem constructionValidStepK_eq {gen : GenOracle} {hash : Hash} {input : CheckedInput}
    {p : State} {cache : ReadCache} {a : AddressMap}
    (shape : StepShape input.before input.command p)
    (inv : deliveryEventsExact input.before a = true)
    (validBefore : (FvapiSpec.StoreModel.toState input.before).Valid)
    (validNext : (FvapiSpec.StoreModel.toState p).Valid)
    (agreeAudit : ∀ x ∈ input.before.audits.toList,
      input.address (.audit x.ordinal) = a (.audit x.ordinal))
    (agreeAnswer : ∀ n ∈ input.before.answers.toList,
      input.address (.answer n.caller n.id) = a (.answer n.caller n.id)) :
    constructionValidStepK gen hash input p cache =
      constructionValidByK gen hash input p cache := by
  unfold constructionValidStepK constructionValidByK
  dsimp only
  split
  · rfl
  · apply conj_congr
    intro cross meanings
    exact step_eq_exact shape inv validBefore validNext agreeAudit agreeAnswer cross meanings

#print axioms constructionValidStepK_eq

end FvapiProof.Store.K7Step
