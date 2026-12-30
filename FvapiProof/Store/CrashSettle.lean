import FvapiProof.Store.CrashRest
import FvapiProof.Store.N26Size
import FvapiProof.Store.Formats.Bounds

open private Fvapi.Store.DevReply.errorSchema Fvapi.Store.DevReply.outcomeSchema
  Fvapi.Store.DevReply.responseSchema from Fvapi.Store.DevReply
open private Fvapi.Store.fittingPrefix from Fvapi.Store.Queue
open private Fvapi.Store.Session.framed from Fvapi.Store.Session
open private Fvapi.Store.DevRuntime.drain Fvapi.Store.DevRuntime.settleDrain
  Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.operationSchema
  Fvapi.Store.DevRuntime.success from Fvapi.Store.DevRuntime

/-! U4B, B5: a store that a failure has closed (contract `docs/contracts/U4B-native.md` § 4, O5):
every drain settles some of what it had taken on, without a call, + nothing keeps it from that. -/
namespace FvapiProof.Store.CrashSettle

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime FvapiSpec.Store.Formats
open Fvapi.Store.ObserveSize
open FvapiSpec.StoreModel (toState)
open FvapiProof.Store.CrashSession FvapiProof.Store.CrashRest FvapiProof.Store.G4Step
open FvapiProof.Store.Formats (schema_length_bound)

/-! The answer has room: less than what its ticket holds back. -/

section Room

variable {name : String} {needed : Bool} {schema : Schema} {id : String}

theorem field_within : ∀ {fields : List Field}, (name, needed, schema) ∈ fields →
    schemaBound schema ≤ fieldsBound fields
  | (_, _, _) :: _, inside => by
    rw [fieldsBound]
    rcases List.mem_cons.mp inside with same | later
    · cases same
      omega
    · have := field_within later
      omega

theorem record_within {fields : List Field} (inside : (name, needed, schema) ∈ fields) :
    schemaBound schema ≤ schemaBound (.record fields) := by
  rw [schemaBound]
  have := field_within inside
  omega

theorem branch_within : ∀ {branches : List Schema}, schema ∈ branches →
    schemaBound schema ≤ branchesBound branches
  | _ :: _, inside => by
    rw [branchesBound]
    rcases List.mem_cons.mp inside with rfl | later
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (branch_within later) (Nat.le_max_right _ _)

theorem union_within {branches : List Schema} (inside : schema ∈ branches) :
    schemaBound schema ≤ schemaBound (.union branches) :=
  Nat.le_trans (branch_within inside) (Nat.le_of_eq (by rw [schemaBound]))

theorem error_room : 1000 ≤ schemaBound Fvapi.Store.DevReply.errorSchema := by
  have text : 1000 ≤ schemaBound (atom (.text 1 256)) := by decide
  have value : 1000 ≤ schemaBound (.union [atom (.text 1 256), atom .number]) :=
    Nat.le_trans text (union_within (List.Mem.head _))
  have declaration := Nat.le_trans value (record_within (fields := [
    required "class" (atom (.text 1 8)),
    required "value" (.union [atom (.text 1 256), atom .number])])
      (List.Mem.tail _ (List.Mem.head _)))
  have branch := Nat.le_trans declaration (record_within (fields := [
    required "tag" (literal "unsupported"), required "declaration" (.record [
      required "class" (atom (.text 1 8)),
      required "value" (.union [atom (.text 1 256), atom .number])])])
        (List.Mem.tail _ (List.Mem.head _)))
  refine Nat.le_trans branch ?_
  unfold Fvapi.Store.DevReply.errorSchema
  exact union_within (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _)))))

theorem reservation_room (command : Value) : 1000 ≤ DevReply.reservation command := by
  have outcome : schemaBound Fvapi.Store.DevReply.errorSchema ≤
      schemaBound (Fvapi.Store.DevReply.outcomeSchema command) := by
    unfold Fvapi.Store.DevReply.outcomeSchema
    exact Nat.le_trans
      (record_within (fields := [required "error" Fvapi.Store.DevReply.errorSchema])
      (List.Mem.head _)) (union_within (List.Mem.tail _ (List.Mem.head _)))
  unfold DevReply.reservation
  refine Nat.le_trans error_room (Nat.le_trans outcome (Nat.le_trans ?_ (Nat.le_max_left _ _)))
  exact Nat.le_trans (record_within (fields := [required "ticket" (atom .id128),
    required "result" (Fvapi.Store.DevReply.outcomeSchema command)])
      (List.Mem.tail _ (List.Mem.head _)))
      (by
        unfold Fvapi.Store.DevReply.responseSchema
        exact record_within (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

theorem header_size (operation : String) (result : Value) :
    DevReply.headerBytes (DevRender.ok operation result) =
      objSize (memberSize "op" (printSize (.str operation)) + (memberSize "decision"
        (printSize (.str "ok")) + (memberSize "result" (printSize result) + memberSize "blobs" 2)))
          4 := by
  unfold DevReply.headerBytes DevProtocol.headed DevRender.ok
  have kept : ([("op", .str operation), ("decision", .str "ok"), ("result", result)] :
      List (String × Value)).filter (fun field => field.1 != "blobs") =
        [("op", .str operation), ("decision", .str "ok"), ("result", result)] := rfl
  show (Fvapi.Json.print (Value.object ((Value.sortMembers [("op", .str operation),
    ("decision", .str "ok"), ("result", result)]).filter (fun field => field.1 != "blobs") ++
      [("blobs", .arr [])]))).size = _
  rw [← FvapiProof.Json.Size.printSize_eq, FvapiProof.Store.N26Size.printSize_object]
  unfold Value.sortMembers
  have perm := (((List.mergeSort_perm [("op", .str operation), ("decision", .str "ok"),
    ("result", result)] (fun a b : String × Value => decide (a.1 ≤ b.1))).filter
      (fun field => field.1 != "blobs")).trans (List.Perm.of_eq kept)).append_right
        [("blobs", Value.arr [])]
  rw [FvapiProof.Store.N26Size.perm_sum (perm.map _), perm.length_eq]
  simp [printSize, listSize]

/-- An answer that tells an error, no more. -/
def unavailable : Value := .object [("error", DevRender.runtimeError .unavailable)]

theorem name_size (named : Hex 32 id) : printSize (.str id) ≤ 34 := by
  rw [FvapiProof.Json.Size.printSize_canonical]
  exact schema_length_bound (FvapiSpec.Store.atom .id128) (.str id) rfl named

theorem number_size {n : Nat} (small : n ≤ maxNumber) : printSize (.int n) ≤ 16 := by
  rw [FvapiProof.Json.Size.printSize_canonical]
  exact schema_length_bound (FvapiSpec.Store.atom .number) (.int n) rfl
    ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr small⟩

/-- What a root's state tells beside the answers. -/
structure Plain (state : Fvapi.Store.State) : Prop where
  store : Hex 32 state.store
  generation : state.generation ≤ maxNumber
  operation : state.counters.operation ≤ maxNumber
  request : state.counters.request ≤ maxNumber
  answer : state.counters.answer ≤ maxNumber
  change : state.counters.change ≤ maxNumber
  catalog : state.counters.catalog ≤ maxNumber

theorem summary_size {state : Fvapi.Store.State} (plain : Plain state) :
    printSize (DevRender.summary state) ≤ 400 := by
  unfold DevRender.summary
  rw [FvapiProof.Store.N26Size.printSize_object]
  have keys : strSize "store_id" = 10 ∧ strSize "generation" = 12 ∧ strSize "last_operation" = 16 ∧
      strSize "last_request" = 14 ∧ strSize "last_answer" = 13 ∧ strSize "last_change_seq" = 17 ∧
        strSize "catalog_revision" = 18 := by
    simp only [FvapiProof.Json.Size.strSize_eq]
    decide
  have store := name_size plain.store
  have generation := number_size plain.generation
  have operation := number_size plain.operation
  have request := number_size plain.request
  have answer := number_size plain.answer
  have change := number_size plain.change
  have catalog := number_size plain.catalog
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, objSize, memberSize]
  repeat' split
  all_goals omega

theorem charge_small {state : Fvapi.Store.State} (plain : Plain state) (named : Hex 32 id) :
    DevReply.terminalCharge state id unavailable ≤ 1000 := by
  have keys : strSize "op" = 4 ∧ strSize "decision" = 10 ∧ strSize "result" = 8 ∧
      strSize "blobs" = 7 ∧ strSize "ticket" = 8 ∧ strSize "settled" = 9 ∧
        strSize "snapshot" = 10 := by
    simp only [FvapiProof.Json.Size.strSize_eq]
    decide
  have words : printSize (.str "completion") = 12 ∧ printSize (.str "drain") = 7 ∧
      printSize (.str "ok") = 4 := by
    simp only [FvapiProof.Json.Size.printSize_canonical]
    decide
  have outcome : printSize unavailable ≤ 100 := by
    have texts : strSize "error" = 7 ∧ strSize "tag" = 5 := by
      simp only [FvapiProof.Json.Size.strSize_eq]
      decide
    have tag : printSize (.str "unavailable") = 13 := by
      simp only [FvapiProof.Json.Size.printSize_canonical]
      decide
    unfold unavailable DevRender.runtimeError
    simp only [FvapiProof.Store.N26Size.printSize_object, List.map_cons, List.map_nil,
      List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, objSize, memberSize]
    repeat' split
    all_goals omega
  have ticket := name_size named
  have summary := summary_size plain
  have item : printSize (.object [("ticket", .str id), ("result", unavailable)]) ≤ 160 := by
    rw [FvapiProof.Store.N26Size.printSize_object]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, objSize, memberSize]
    repeat' split
    all_goals omega
  unfold DevReply.terminalCharge
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · rw [header_size]
    simp only [objSize, memberSize]
    repeat' split
    all_goals omega
  · rw [header_size]
    have body : printSize (.object [("settled", .arr [.object [("ticket", .str id),
        ("result", unavailable)]]), ("snapshot", DevRender.summary state)]) ≤ 600 := by
      rw [FvapiProof.Store.N26Size.printSize_object]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, objSize, memberSize, FvapiProof.Store.N26Size.printSize_arr, arrSize]
      repeat' split
      all_goals omega
    simp only [objSize, memberSize]
    repeat' split
    all_goals omega

end Room

/-! What it takes. -/

section Settled

variable {hash : Hash} {settings : Engine.Settings} {session : Session.SessionOf Held}
  {sealed : SealedRoot}

theorem fitting_front : ∀ (count bytes : Nat) (tickets : List PendingTicket),
    Fvapi.Store.fittingPrefix count bytes tickets <+: tickets
  | _, _, [] => List.prefix_refl _
  | count, bytes, ticket :: rest => by
    unfold Fvapi.Store.fittingPrefix
    split
    · exact List.nil_prefix
    · exact (List.prefix_cons_inj ticket).mpr (fitting_front _ _ rest)

theorem front_fits {limits : Limits} {queue : QueueState} (valid : limits.Valid)
    (some' : queue.waiting ≠ [])
    (room : ∀ ticket ∈ queue.waiting, ticket.retained ≤ limits.batchRetainedBytes) :
    drainPrefix limits queue ≠ [] := by
  unfold drainPrefix
  cases is : queue.waiting with
  | nil => exact absurd is some'
  | cons ticket rest =>
    have count : 0 < limits.batchCommands := (valid.1 _ (by simp)).1
    have fits := room ticket (by rw [is]; exact List.mem_cons_self)
    unfold Fvapi.Store.fittingPrefix
    rw [ite_eq_right (by omega)]
    exact List.cons_ne_nil _ _

theorem settle_all {queue : QueueState} {selected : List PendingTicket} {outcome : Value}
    {charge : String → Value → Nat} (front : selected <+: queue.waiting)
    (room : ∀ ticket ∈ selected, charge ticket.id outcome ≤ ticket.reply) :
    ∃ queue', settleTickets queue selected (selected.map fun _ => outcome) charge = .ok queue' := by
  unfold settleTickets
  rw [ite_eq_right]
  · exact ⟨_, rfl⟩
  · rintro (long | other | full)
    · exact long (List.length_map _).symm
    · exact other (congrArg _ (List.prefix_iff_eq_take.mp front))
    · obtain ⟨⟨ticket, result⟩, inside, small⟩ := List.any_eq_true.mp full
      obtain ⟨there, told⟩ := List.of_mem_zip inside
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp told
      have := room ticket there
      simp only [decide_eq_true_eq] at small
      omega

theorem installed_plain {root : SealedRoot}
    (installed : FvapiProof.Store.WriterInstalled.Installed hash root) : Plain root.state := by
  obtain ⟨store, generation, _, _, counters, _⟩ := installed.valid
  exact ⟨store, generation, counters ("operation", root.state.counters.operation) (.head _),
    counters ("request", root.state.counters.request) (.tail _ (.head _)),
    counters ("answer", root.state.counters.answer) (.tail _ (.tail _ (.head _))),
    counters ("change", root.state.counters.change) (.tail _ (.tail _ (.tail _ (.head _)))),
    counters ("catalog", root.state.counters.catalog)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩

/-- It answers the first of what waits, each with an error, + is at rest with the others. -/
theorem closed_drain (seated : Seated hash settings session sealed) (valid : settings.limits.Valid)
    (closed : session.state.poisoned = true) :
    ∃ response next answers, driven hash settings session.state
        (Fvapi.Store.Session.framed "drain" []) = .ok response ∧ response.state.pending = none ∧
      Session.SessionOf.publish { session with state := response.state } = .ok (next, answers) ∧
      Seated hash settings next sealed.resident ∧ Trim next sealed.resident ∧
      Parted session next answers.length ∧ next.state.poisoned = true ∧
      next.state.model = session.state.model.map (fun machine =>
        { machine with acquisition := none, openedRoot := none }) ∧
      (session.carried ≠ [] → answers ≠ []) ∧
      answers.map Prod.fst =
        (session.state.queue.waiting.take answers.length).map PendingTicket.id ∧
      ∀ answer ∈ answers, answer.2 = unavailable := by
  letI := Held.world hash
  letI := Engine.host settings
  obtain ⟨config, configured, own⟩ := seated.configured
  rw [driven_drain seated.transfer seated.pending configured seated.opened seated.rooted]
  have checks : Fvapi.Store.DevRuntime.checked (Fvapi.Store.DevRuntime.operationSchema "drain" [])
      (.obj [("blobs", .arr []), ("op", .str "drain")]) = .ok true := rfl
  have front : drainPrefix config.limits session.state.queue <+: session.state.queue.waiting :=
    fitting_front _ _ _
  obtain ⟨queue', settles⟩ := settle_all (outcome := unavailable)
    (charge := DevReply.terminalCharge sealed.state) front fun ticket inside => by
      obtain ⟨reply, _, named⟩ := seated.queue.room ticket (front.subset inside)
      rw [reply]
      exact Nat.le_trans (charge_small (installed_plain seated.installed) named)
        (reservation_room _)
  have drained : ∃ response, Fvapi.Store.DevRuntime.drain session.state config sealed
      (.obj [("blobs", .arr []), ("op", .str "drain")]) session.state.model.isSome none =
        .ok response ∧ response.state = { session.state with
          queue := queue', acknowledged := response.state.acknowledged } := by
    unfold Fvapi.Store.DevRuntime.drain
    simp only [checks, bind, Except.bind, not_true_eq_false, ↓reduceIte, closed]
    split
    · next none' =>
      rw [List.isEmpty_iff.mp none'] at settles
      cases settles
      refine ⟨_, rfl, ?_⟩
      rw [← closed]
      rfl
    · have results : arrayAt (field (Fvapi.Store.DevRuntime.success session.state "batch" (.object [
          ("results", .arr ((drainPrefix config.limits session.state.queue).map fun _ =>
            .object [("error", DevRender.runtimeError .unavailable)]))])).header "result") "results"
              =
              (drainPrefix config.limits session.state.queue).map fun _ => unavailable := by
        simp [Fvapi.Store.DevRuntime.success, ResponseOf.header, DevRender.ok, field, arrayAt,
          FvapiProof.Store.StartupProject.member_object, unavailable]
      unfold Fvapi.Store.DevRuntime.settleDrain
      rw [results]
      simp only [Fvapi.Store.DevRuntime.success, seated.rooted, settles, bind, Except.bind]
      exact ⟨_, rfl, by simp only [closed]⟩
  obtain ⟨response, ran, is⟩ := drained
  generalize response.state.acknowledged = log at is
  obtain ⟨next, published, rests, trim, long, carried, waiting, poisoned, model⟩ := publish_seated
    (hash := hash)
    (settings := settings) (sealed := sealed) (session := { session with
      state := { session.state with queue := queue', acknowledged := log } })
    (queue := session.state.queue) ⟨seated.rooted, seated.installed, seated.backed, seated.pending,
      seated.transfer, seated.opened, seated.founder, ⟨config, configured, own⟩, seated.staged,
        seated.held, seated.queue⟩ settles
  have count : (((drainPrefix config.limits session.state.queue).map PendingTicket.id).zip
      ((drainPrefix config.limits session.state.queue).map fun _ => unavailable)).length =
        (drainPrefix config.limits session.state.queue).length := by
    rw [List.length_zip, List.length_map, List.length_map, Nat.min_self]
  refine ⟨response, next, _, ran, by rw [is]; exact seated.pending, by rw [is]; exact published,
    rests,
    trim, ?_, poisoned.trans closed, model, fun some' => ?_, ?_, fun answer inside => ?_⟩
  · rw [count]
    exact ⟨carried, waiting⟩
  · have waits : session.state.queue.waiting ≠ [] := by
      intro none'
      have order := seated.queue.order
      rw [none'] at order
      exact some' (List.map_eq_nil_iff.mp order.symm)
    have accepted := front_fits (own.limits ▸ valid) waits fun ticket inside =>
      own.limits ▸ (seated.queue.room ticket inside).2.1
    intro none'
    have long := congrArg List.length none'
    rw [List.length_zip, List.length_map, List.length_map, Nat.min_self] at long
    exact accepted (List.length_eq_zero_iff.mp long)
  · rw [count, ← List.prefix_iff_eq_take.mp front]
    exact List.map_fst_zip (by rw [List.length_map, List.length_map]; exact Nat.le_refl _)
  · obtain ⟨_, told⟩ := List.of_mem_zip inside
    obtain ⟨_, _, same⟩ := List.mem_map.mp told
    exact same.symm

theorem unavailable_tells : member unavailable "error" =
    some (DevRender.runtimeError .unavailable) := by
  unfold unavailable
  rw [FvapiProof.Store.StartupProject.member_object]
  rfl

end Settled

end FvapiProof.Store.CrashSettle
