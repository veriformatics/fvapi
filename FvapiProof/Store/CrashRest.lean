import FvapiProof.Store.CrashOpens
import FvapiProof.Store.G4ModelDriver
import FvapiSelf.StoreNative

open private Fvapi.Store.Session.framed Fvapi.Store.Session.step Fvapi.Store.Session.stage
  Fvapi.Store.Session.Source.frame Fvapi.Store.Session.stagedId Fvapi.Store.Session.owed
  from Fvapi.Store.Session
open private Fvapi.Store.DevRuntime.stage Fvapi.Store.DevRuntime.enqueue
  Fvapi.Store.DevRuntime.clock Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.certified
  Fvapi.Store.DevRuntime.enqueueSchema from Fvapi.Store.DevRuntime
open private Fvapi.Store.insertObject from Fvapi.Store.Candidates

/-! U4B, B5: a store in hand between two runs (contract `docs/contracts/U4B-native.md` § 4, N3, O5).
`Seated`: what its session holds; a submission + a tick keep it, + so does the root over its own
objects alone that a run leaves (`seated_rest`). -/
namespace FvapiProof.Store.CrashRest

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime FvapiSpec.Store.Formats
open FvapiProof.Store.CrashSession FvapiProof.Store.G4Step
open FvapiSpec.StoreServe (kept)
open FvapiProof.Store.WriterInstalled (Installed)
open FvapiProof.Store.SessionResident (Backed resident_installed resident_backed resident_fewer)

/-- A process's settings as its driver has them, its clock a number of the store's; the engine lets
every command through that the reviewed text does (`structuralPolicy`). -/
structure Configured (settings : Engine.Settings) (config : DevConfig.Config) : Prop where
  limits : config.limits = settings.limits
  clock : config.clock ≤ maxNumber
  ids : config.ids = []
  cursors : config.cursors = []
  temporaries : config.temporaries = []
  instances : config.instances = []
  allow : config.allow = true

/-- The waiting tickets are the session's own, in its order; none is settled + not yet told. -/
structure Queued (limits : Limits) (queue : QueueState)
    (carried : List Session.Carried) : Prop where
  done : queue.completed = []
  order : queue.waiting.map PendingTicket.id = carried.map Session.Carried.ticket
  once : (queue.waiting.map PendingTicket.id).Nodup
  room : ∀ ticket ∈ queue.waiting, ticket.reply = DevReply.reservation ticket.command ∧
    ticket.retained ≤ limits.batchRetainedBytes ∧ Hex 32 ticket.id

/-- What the session of a store in hand holds between two runs. -/
structure Seated (hash : Hash) (settings : Engine.Settings) (session : Session.SessionOf Held)
    (sealed : SealedRoot) : Prop where
  rooted : session.state.root = some sealed
  installed : Installed hash sealed
  backed : Backed sealed
  pending : session.state.pending = none
  transfer : session.state.transfer = none
  opened : session.state.opened = true
  founder : session.state.founder = sealed.state.founder
  configured : ∃ config, session.state.config = some config ∧ Configured settings config
  staged : DataGrows sealed.data session.state.staged
  held : ∀ ticket ∈ session.carried, ∀ object ∈ ticket.objects,
    session.state.staged.observe object.1 = .bytes object.2
  queue : Queued settings.limits session.state.queue session.carried

section Staged

/-- Objects put into a data that a larger one reads alike. -/
theorem inserted_grows {whole : CandidateData} : ∀ (objects : List (ObjectKey × Bytes))
    {data : CandidateData}, FvapiProof.Store.LiveSeal.Keeps data whole →
    (∀ object ∈ objects, whole.observe object.1 = .bytes object.2) →
    let after := objects.foldl (fun staged object => staged.liveInsert object.1 object.2) data
    FvapiProof.Store.LiveSeal.Keeps after whole ∧ DataGrows data after ∧
      ∀ object ∈ objects, after.observe object.1 = .bytes object.2
  | [], data, keeps, _ => ⟨keeps, dataGrows_refl _, fun _ h => by cases h⟩
  | object :: objects, data, keeps, own => by
    have here := own object List.mem_cons_self
    have next : FvapiProof.Store.LiveSeal.Keeps (data.liveInsert object.1 object.2) whole := by
      intro key bytes held
      rw [FvapiProof.Store.LiveCount.observe_liveInsert] at held
      split at held
      · next same =>
        subst same
        rw [here, held]
      · exact keeps key bytes held
    have grows : DataGrows data (data.liveInsert object.1 object.2) := by
      refine ⟨fun key bytes held => ?_, fun _ _ found => found⟩
      rw [FvapiProof.Store.LiveCount.observe_liveInsert]
      split
      · next same =>
        subst same
        exact here.symm.trans (keeps _ _ held)
      · exact held
    obtain ⟨keeps', grows', held'⟩ := inserted_grows objects next fun item inside =>
      own item (List.mem_cons_of_mem _ inside)
    refine ⟨keeps', dataGrows_trans grows grows', fun item inside => ?_⟩
    rcases List.mem_cons.mp inside with rfl | inside
    · refine grows'.1 _ _ ?_
      rw [FvapiProof.Store.LiveCount.observe_liveInsert, ite_eq_left rfl]
    · exact held' item inside

theorem carried_grows {whole : CandidateData} : ∀ (carried : List Session.Carried)
    {data : CandidateData}, FvapiProof.Store.LiveSeal.Keeps data whole →
    (∀ ticket ∈ carried, ∀ object ∈ ticket.objects, whole.observe object.1 = .bytes object.2) →
    let after := carried.foldl (fun staged ticket => ticket.objects.foldl
      (fun staged object => staged.liveInsert object.1 object.2) staged) data
    FvapiProof.Store.LiveSeal.Keeps after whole ∧ DataGrows data after ∧
      ∀ ticket ∈ carried, ∀ object ∈ ticket.objects, after.observe object.1 = .bytes object.2
  | [], data, keeps, _ => ⟨keeps, dataGrows_refl _, fun _ h => by cases h⟩
  | ticket :: carried, data, keeps, own => by
    obtain ⟨keeps1, grows1, held1⟩ := inserted_grows ticket.objects keeps
      (own ticket List.mem_cons_self)
    obtain ⟨keeps2, grows2, held2⟩ := carried_grows carried keeps1 fun item inside =>
      own item (List.mem_cons_of_mem _ inside)
    refine ⟨keeps2, dataGrows_trans grows1 grows2, fun item inside object among => ?_⟩
    rcases List.mem_cons.mp inside with rfl | inside
    · exact grows2.1 _ _ (held1 object among)
    · exact held2 item inside object among

variable {hash : Hash} {settings : Engine.Settings} {session : Session.SessionOf Held}
  {sealed : SealedRoot}

theorem rest_is (rooted : session.state.root = some sealed) :
    session.rest = { session with state := { session.state with
      root := some sealed.resident
      staged := session.carried.foldl (fun staged ticket => ticket.objects.foldl
        (fun staged object => staged.liveInsert object.1 object.2) staged) sealed.resident.data
      model := session.state.model.map fun machine =>
        { machine with acquisition := none, openedRoot := none }
      acknowledged := {} } } := by
  unfold Session.SessionOf.rest
  rw [rooted]

/-- The root over its own objects alone, the waiting tickets' beside them. -/
theorem seated_rest (seated : Seated hash settings session sealed) :
    Seated hash settings session.rest sealed.resident := by
  have grown := carried_grows session.carried (whole := session.state.staged)
    (data := sealed.resident.data)
    (fun key bytes held => seated.staged.1 key bytes
      (resident_fewer seated.installed.live key bytes held)) seated.held
  rw [rest_is seated.rooted]
  exact ⟨rfl, resident_installed seated.installed seated.backed,
    resident_backed seated.installed seated.backed, seated.pending, seated.transfer, seated.opened,
    seated.founder, seated.configured, grown.2.1, grown.2.2, seated.queue⟩

/-- What the commands that wait have brought + nothing else is there beside the data. -/
theorem inserted_only : ∀ (objects : List (ObjectKey × Bytes)) {data : CandidateData}
    {key : ObjectKey} {bytes : Bytes},
    (objects.foldl (fun staged object => staged.liveInsert object.1 object.2) data).observe key =
      .bytes bytes → (key, bytes) ∈ objects ∨ data.observe key = .bytes bytes
  | [], _, _, _, there => .inr there
  | object :: objects, data, key, bytes, there => by
    rcases inserted_only objects there with inside | there
    · exact .inl (List.mem_cons_of_mem _ inside)
    · rw [FvapiProof.Store.LiveCount.observe_liveInsert] at there
      split at there
      · next same =>
        cases there
        subst same
        exact .inl List.mem_cons_self
      · exact .inr there

theorem carried_only : ∀ (carried : List Session.Carried) {data : CandidateData} {key : ObjectKey}
    {bytes : Bytes}, (carried.foldl (fun staged ticket => ticket.objects.foldl
      (fun staged object => staged.liveInsert object.1 object.2) staged) data).observe key =
        .bytes bytes →
    (∃ ticket ∈ carried, (key, bytes) ∈ ticket.objects) ∨ data.observe key = .bytes bytes
  | [], _, _, _, there => .inr there
  | ticket :: carried, data, key, bytes, there => by
    rcases carried_only carried there with ⟨other, inside, brought⟩ | there
    · exact .inl ⟨other, List.mem_cons_of_mem _ inside, brought⟩
    · rcases inserted_only ticket.objects there with inside | there
      · exact .inl ⟨ticket, List.mem_cons_self, inside⟩
      · exact .inr there

/-- Between two runs the root holds its own objects alone; beside them there is what came with the
commands that wait, nothing else. -/
structure Trim (session : Session.SessionOf Held) (sealed : SealedRoot) : Prop where
  slim : sealed.resident = sealed
  only : ∀ key bytes, session.state.staged.observe key = .bytes bytes →
    (∃ ticket ∈ session.carried, (key, bytes) ∈ ticket.objects) ∨
      sealed.data.observe key = .bytes bytes

/-- What waits once a run has answered the first `count` commands: the others. -/
structure Parted (before after : Session.SessionOf Held) (count : Nat) : Prop where
  carried : after.carried = before.carried.drop count
  waiting : after.state.queue.waiting = before.state.queue.waiting.drop count

theorem rest_trim (rooted : session.state.root = some sealed) :
    Trim session.rest sealed.resident := by
  rw [rest_is rooted]
  exact ⟨rfl, fun _ _ there => carried_only _ there⟩

end Staged

section Objects

variable {hash : Hash} {data after : CandidateData} {bytes : Bytes}

/-- A record has one text. -/
theorem text_again {kind : Kind} {payload : Value}
    (decoded : decodeRecord kind bytes = .ok payload) :
    encodeRecord kind payload = bytes := by
  have outcome := FvapiProof.Store.Formats.decode_record_outcome kind
    (FvapiSpec.StoreModel.toBytes bytes)
  rw [FvapiSpec.StoreModel.bytesRoundTrip, decoded] at outcome
  have back := congrArg FvapiSpec.StoreModel.fromBytes
    (FvapiProof.Store.Startup.reencode_record kind payload _ outcome)
  rwa [FvapiSpec.StoreModel.bytesRoundTrip, FvapiSpec.StoreModel.bytesRoundTrip] at back

theorem blob_put {reference : BlobRef} (put : data.putBlob hash bytes = .ok (after, reference)) :
    reference.digest = hash bytes ∧ ∀ key, after.observe key =
      if key = objectKey (.blob reference) then .bytes bytes else data.observe key := by
  unfold CandidateData.putBlob at put
  dsimp only at put
  split at put
  · cases put
  obtain ⟨more, inserted, put⟩ := FvapiProof.Store.TierB.bind_eq_ok put
  cases put
  exact ⟨rfl, FvapiProof.Store.Startup.insert_object_observe _ _ _ _ inserted⟩

theorem record_put {kind : Kind} {payload : Value} {reference : AnyRecordRef}
    (decoded : decodeRecord kind bytes = .ok payload)
    (put : data.putRecord hash kind payload = .ok (after, reference)) :
    reference.digest = hash bytes ∧ ∀ key, after.observe key =
      if key = objectKey (.record reference) then .bytes bytes else data.observe key := by
  unfold CandidateData.putRecord at put
  rw [text_again decoded] at put
  dsimp only at put
  split at put
  · cases put
  obtain ⟨_, _, put⟩ := FvapiProof.Store.TierB.bind_eq_ok put
  obtain ⟨more, inserted, put⟩ := FvapiProof.Store.TierB.bind_eq_ok put
  cases put
  exact ⟨rfl, FvapiProof.Store.Startup.insert_object_observe _ _ _ _ inserted⟩

end Objects

/-! A submission. -/

section Submits

open FvapiProof.Store.NativeRun
open FvapiProof.Store.TierB (bind_eq_ok)

variable {hash : Hash} {settings : Engine.Settings} {state : Native.State}
  {header : Value} {response : Native.Response}

/-- Goal-directed split of a do-block into its exits. -/
local macro "exits" : tactic => `(tactic| (
  repeat' (first
    | (with_reducible apply yields_throw)
    | (with_reducible apply yields_error)
    | (with_reducible apply yields_pure)
    | (with_reducible apply yields_ok)
    | (with_reducible apply yields_bind; intro _ _)
    | split
    | (dsimp only))))

/-- What an error's reply says. -/
theorem error_told (operation : String) (error : RuntimeError) :
    member (DevRender.error operation error) "error" = some (DevRender.runtimeError error) := by
  unfold DevRender.error
  rw [FvapiProof.Store.StartupProject.member_object]
  rfl

theorem blob_named (reference : BlobRef) : objectRefOf (blobValue reference) = some
    (.blob reference) := by
  simp [objectRefOf, blobValue, jsonObject, FvapiProof.Store.StartupProject.member_object]

theorem record_named (reference : AnyRecordRef) :
    objectRefOf (refValue reference) = some (.record reference) := by
  obtain ⟨kind, digest, bytes⟩ := reference
  have kinds : ∀ kind : Kind,
    kindOfName (kindName kind) = some kind := by intro kind; cases kind <;> rfl
  simp [objectRefOf, refValue, jsonObject, FvapiProof.Store.StartupProject.member_object, kinds]

theorem staged_told {data : CandidateData} {reference : ObjectRef} {value : Value} {bytes : Bytes}
    {space : Space} {operation : String} (grows : DataGrows state.staged data)
    (names : objectRefOf value = some reference) (is : objectKey reference = ⟨space, hash bytes⟩)
    (all : ∀ key, data.observe key =
      if key = objectKey reference then .bytes bytes else state.staged.observe key) :
    ∃ data' reference, { state with staged := data } = { state with staged := data' } ∧
      DataGrows state.staged data' ∧
      objectRefOf (field (field (DevRender.ok operation (.object [("reference", value)])) "result")
        "reference") = some reference ∧ objectKey reference = ⟨space, hash bytes⟩ ∧
      ∀ key, data'.observe key =
        if key = objectKey reference then .bytes bytes else state.staged.observe key := by
  refine ⟨data, reference, rfl, grows, ?_, is, all⟩
  simp [DevRender.ok, field, FvapiProof.Store.StartupProject.member_object, names]

theorem stage_exact {attachment : DevProtocol.Attachment}
    (ran : @Fvapi.Store.DevRuntime.stage Held (Held.world hash) state header [attachment] =
      .ok response) (well : member response.header "error" = none) :
    ∃ data reference, response.state = { state with staged := data } ∧ DataGrows state.staged data ∧
      objectRefOf (field (field response.header "result") "reference") = some reference ∧
      objectKey reference = ⟨if textAt header "class" = "blob" then .blob else .record,
        hash attachment.data⟩ ∧
      ∀ key, data.observe key =
        if key = objectKey reference then .bytes attachment.data else state.staged.observe key := by
  letI := Held.world hash
  refine yields_of
    (post := fun response : Native.Response => member response.header "error" = none →
    ∃ data reference, response.state = { state with staged := data } ∧ DataGrows state.staged data ∧
      objectRefOf (field (field response.header "result") "reference") = some reference ∧
      objectKey reference = ⟨if textAt header "class" = "blob" then .blob else .record,
        hash attachment.data⟩ ∧
      ∀ key, data.observe key =
        if key = objectKey reference then .bytes attachment.data else state.staged.observe key)
        ?_ ran well
  unfold Fvapi.Store.DevRuntime.stage
  exits
  all_goals try (intro well; exact absurd ((error_told _ _).symm.trans well) (by simp))
  all_goals intro _
  all_goals try exact absurd rfl (‹∀ other, [attachment] = [other] → False› attachment)
  all_goals cases ‹[attachment] = [_]›
  all_goals first
    | (obtain ⟨digest, all⟩ := blob_put ‹CandidateData.putBlob _ _ _ = Except.ok _›
       exact staged_told (putBlob_grows ‹_›) (blob_named _) (congrArg (ObjectKey.mk _) digest) all)
    | (obtain ⟨digest, all⟩ := record_put ‹decodeRecord _ _ = Except.ok _›
         ‹CandidateData.putRecord _ _ _ _ = Except.ok _›
       exact staged_told (putRecord_grows ‹_›) (record_named _) (congrArg (ObjectKey.mk _) digest)
         all)

theorem enqueue_ticket {limits : Limits} {queue queue' : QueueState} {ticket : PendingTicket}
    (ran : enqueueTicket limits queue ticket = .ok queue') :
    queue' = { queue with waiting := queue.waiting ++ [ticket] } ∧
      queue.contains ticket.id = false ∧ ticket.retained ≤ limits.batchRetainedBytes := by
  refine yields_of (post := fun queue' => queue' =
    { queue with waiting := queue.waiting ++ [ticket] } ∧ queue.contains ticket.id = false ∧
      ticket.retained ≤ limits.batchRetainedBytes) ?_ ran
  unfold enqueueTicket
  exits
  all_goals try (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at *; done)
  all_goals exact ⟨rfl, by simpa using ‹¬ queue.contains ticket.id = true›,
    Nat.le_of_not_lt ‹¬ limits.batchRetainedBytes < ticket.retained›⟩

theorem enqueue_named (well : Fvapi.Store.DevRuntime.checked
    Fvapi.Store.DevRuntime.enqueueSchema header = .ok true) : Hex 32 (textAt header "ticket") := by
  have shape : Denotes Fvapi.Store.DevRuntime.enqueueSchema header := by
    unfold Fvapi.Store.DevRuntime.checked at well
    split at well
    · cases well
    · split at well
      · assumption
      · cases well
  obtain ⟨child, there, denotes⟩ := FvapiProof.Store.G4Driver.required_member (name := "ticket")
    (schema := atom .id128) shape (List.Mem.tail _ (List.Mem.head _))
  unfold textAt
  rw [there]
  cases child with
  | str => exact denotes
  | _ => cases denotes

/-- A command accepted: one more ticket waits, its reply's room reserved. -/
theorem enqueue_state {config : DevConfig.Config} {root : SealedRoot} {id : String}
    (is : textAt header "ticket" = id) (plain : member header "cancelled" = none)
    (ran : @Fvapi.Store.DevRuntime.enqueue Held (Held.world hash) state config root header =
      .ok response) (well : member response.header "error" = none) :
    ∃ ticket : PendingTicket, response.state = { state with queue :=
        { state.queue with waiting := state.queue.waiting ++ [ticket] } } ∧
      ticket.id = id ∧ state.queue.contains id = false ∧
      ticket.reply = DevReply.reservation ticket.command ∧
      ticket.retained ≤ config.limits.batchRetainedBytes ∧ Hex 32 id ∧
      ticket.command = field header "command" := by
  letI := Held.world hash
  subst is
  refine yields_of
    (post := fun response : Native.Response => member response.header "error" = none →
    ∃ ticket : PendingTicket, response.state = { state with queue :=
        { state.queue with waiting := state.queue.waiting ++ [ticket] } } ∧
      ticket.id = textAt header "ticket" ∧ state.queue.contains (textAt header "ticket") = false ∧
      ticket.reply = DevReply.reservation ticket.command ∧
      ticket.retained ≤ config.limits.batchRetainedBytes ∧
      Hex 32 (textAt header "ticket") ∧ ticket.command = field header "command") ?_ ran well
  unfold Fvapi.Store.DevRuntime.enqueue
  exits
  all_goals first
    | (intro well; exact absurd ((error_told _ _).symm.trans well) (by simp))
    | exact absurd (plain.symm.trans ‹member header "cancelled" = some (.bool true)›) (by simp)
    | (obtain ⟨rfl, fresh, fits⟩ := enqueue_ticket ‹enqueueTicket _ _ _ = Except.ok _›
       exact fun _ => ⟨_, rfl, rfl, fresh, rfl, fits, enqueue_named (by
         have passed := ‹Fvapi.Store.DevRuntime.checked _ _ = Except.ok _›
         exact passed.trans (congrArg Except.ok (by simpa using ‹¬ ¬ _ = true›))), rfl⟩)

/-- The clock is the caller's, a number of the store's. -/
theorem clock_state {config : DevConfig.Config}
    (ran : Fvapi.Store.DevRuntime.clock state config header = .ok response)
    (well : member response.header "error" = none) :
    numberAt header "clock_ms" ≤ maxNumber ∧ ∃ reads, response.state = { state with
      config := some { config with
        clock := numberAt header "clock_ms", monotonic := numberAt header "monotonic_ms" }
      reads } := by
  refine yields_of
    (post := fun response : Native.Response => member response.header "error" = none →
    numberAt header "clock_ms" ≤ maxNumber ∧ ∃ reads, response.state = { state with
      config := some { config with
        clock := numberAt header "clock_ms", monotonic := numberAt header "monotonic_ms" }
      reads }) ?_ ran well
  unfold Fvapi.Store.DevRuntime.clock
  exits
  all_goals first
    | (intro well; exact absurd ((error_told _ _).symm.trans well) (by simp))
    | (rename_i well checked not _
       exact fun _ => ⟨FvapiProof.Store.G4ModelDriver.clock_header_bound
         (checked.trans (congrArg Except.ok (by simpa using not))), _, rfl⟩)

end Submits

section Session

open FvapiProof.Store.NativeRun

variable {hash : Hash} {settings : Engine.Settings} {state next : Native.State} {header : Value}
  {session session' : Session.SessionOf Held} {sealed : SealedRoot} {response : Native.Response}

/-- Goal-directed split of a do-block into its exits. -/
local macro "exits" : tactic => `(tactic| (
  repeat' (first
    | (with_reducible apply yields_throw)
    | (with_reducible apply yields_error)
    | (with_reducible apply yields_pure)
    | (with_reducible apply yields_ok)
    | (with_reducible apply yields_bind; intro _ _)
    | split
    | (dsimp only))))

/-- The session's step as the owner takes it. -/
abbrev steps (hash : Hash) (settings : Engine.Settings) (state : Native.State)
    (frame : DevProtocol.Frame) : Except Trap (Except Value (Native.State × Value)) :=
  @Fvapi.Store.Session.step Held (Held.world hash) (Engine.host settings)
    Engine.fixtures
      (.native settings.root) state frame

theorem step_ran {frame : DevProtocol.Frame}
    (ran : steps hash settings state frame = .ok (.ok (next, header))) :
    ∃ response, driven hash settings state frame = .ok response ∧ response.state = next ∧
      response.header = header ∧ member header "error" = none := by
  unfold steps Fvapi.Store.Session.step at ran
  cases went : driven hash settings state frame with
  | error trap =>
    unfold driven at went
    rw [went] at ran
    cases ran
  | ok response =>
    refine ⟨response, rfl, ?_⟩
    unfold driven at went
    rw [went] at ran
    obtain ⟨state', reply⟩ := response
    cases reply with
    | inline reply => cases ran
    | value header' attachments =>
      have ran : (match member header' "error" with
        | some error => .ok (.error error)
        | none => .ok (.ok (state', header')) : Except Trap (Except Value (Native.State × Value))) =
          .ok (.ok (next, header)) := ran
      split at ran
      · cases ran
      · cases ran
        exact ⟨rfl, rfl, ‹_›⟩

theorem bound_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (ran : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases ran
  | ok a => exact ⟨a, rfl, ran⟩

/-- A source staged: it is there as it is kept, nothing else has come. -/
theorem source_exact {config : DevConfig.Config} {root : SealedRoot} (source : Session.Source)
    (transfer : state.transfer = none) (pending : state.pending = none)
    (configured : state.config = some config) (opened : state.opened = true)
    (rooted : state.root = some root) (clean : state.poisoned = false)
    (ran : driven hash settings state (Fvapi.Store.Session.Source.frame source) = .ok response)
    (well : member response.header "error" = none) :
    ∃ data reference, response.state = { state with staged := data } ∧ DataGrows state.staged data ∧
      objectRefOf (field (field response.header "result") "reference") = some reference ∧
      objectKey reference = (kept hash source).1 ∧ ∀ key, data.observe key =
        if key = (kept hash source).1 then .bytes
          (kept hash source).2 else state.staged.observe key := by
  cases source with
  | blob bytes =>
    unfold Fvapi.Store.Session.Source.frame at ran
    rw [driven_stage transfer pending configured opened rooted clean] at ran
    obtain ⟨_, _, ran⟩ := bound_ok ran
    obtain ⟨data, reference, is, grows, named, key, all⟩ := stage_exact ran well
    have key : objectKey reference = (kept hash (.blob bytes)).1 := key.trans (by
      unfold textAt Fvapi.Store.Session.framed
      rw [FvapiProof.Store.StartupProject.member_object]
      rfl)
    exact ⟨data, reference, is, grows, named, key, key ▸ all⟩
  | record kind bytes =>
    unfold Fvapi.Store.Session.Source.frame at ran
    rw [driven_stage transfer pending configured opened rooted clean] at ran
    obtain ⟨_, _, ran⟩ := bound_ok ran
    obtain ⟨data, reference, is, grows, named, key, all⟩ := stage_exact ran well
    have key : objectKey reference = (kept hash (.record kind bytes)).1 := key.trans (by
      unfold textAt Fvapi.Store.Session.framed
      rw [FvapiProof.Store.StartupProject.member_object]
      rfl)
    exact ⟨data, reference, is, grows, named, key, key ▸ all⟩

/-- Sources staged one after the other. -/
theorem stages_exact {config : DevConfig.Config} {root : SealedRoot} :
    ∀ (sources : List Session.Source) {state next : Native.State}
      {objects objects' : List (ObjectKey × Bytes)}, state.transfer = none → state.pending = none →
      state.config = some config → state.opened = true → state.root = some root →
      state.poisoned = false →
        (∀ object ∈ objects, state.staged.observe object.1 = .bytes object.2) →
      @Fvapi.Store.Session.stage Held (Held.world hash) (Engine.host settings)
        Engine.fixtures (.native settings.root) state
          objects sources = .ok (.ok (next, objects')) →
      ∃ data, next = { state with staged := data } ∧ DataGrows state.staged data ∧
        (∀ object ∈ objects', data.observe object.1 = .bytes object.2) ∧
        (∀ object ∈ objects, object ∈ objects') ∧
          (∀ source ∈ sources, kept hash source ∈ objects') ∧
        (∀ object ∈ objects', object ∈ objects ∨ ∃ source ∈ sources, object = kept hash source) ∧
        ∀ key bytes, data.observe key = .bytes bytes →
          (key, bytes) ∈ objects' ∨ state.staged.observe key = .bytes bytes
  | [], state, next, objects, objects', _, _, _, _, _, _, own, ran => by
    unfold Fvapi.Store.Session.stage at ran
    cases ran
    exact ⟨state.staged, rfl, dataGrows_refl _, own, fun _ inside => inside,
      (fun _ inside => by cases inside), fun _ => .inl, fun _ _ => .inr⟩
  | source :: rest, state, next, objects, objects', transfer, pending, configured, opened, rooted,
      clean, own, ran => by
    unfold Fvapi.Store.Session.stage at ran
    obtain ⟨one, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    cases one with
    | error error => cases ran
    | ok pair =>
      obtain ⟨state1, header1⟩ := pair
      obtain ⟨response, went, rfl, rfl, well⟩ := step_ran first
      obtain ⟨data, reference, is, grows, named, key, all⟩ := source_exact source transfer pending
        configured opened rooted clean went well
      have here : data.observe (kept hash source).1 = .bytes (kept hash source).2 := by
        rw [all, ite_eq_left rfl]
      rw [is] at ran
      dsimp only at ran
      rw [named] at ran
      dsimp only at ran
      rw [key, here] at ran
      dsimp only at ran
      obtain ⟨data', last, more, kept', stay, come, none', only⟩ := stages_exact rest
        (by exact transfer)
        (by exact pending) (by exact configured) (by exact opened) (by exact rooted)
        (by exact clean) (fun object inside => by
          rcases List.mem_cons.mp inside with rfl | inside
          · exact here
          · exact grows.1 _ _ (own object inside)) ran
      refine ⟨data', last, dataGrows_trans grows more, kept',
        fun object inside => stay object (List.mem_cons_of_mem _ inside), fun other inside => ?_,
        fun object inside => ?_, fun other bytes there => ?_⟩
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact stay _ List.mem_cons_self
        · exact come other inside
      · rcases none' object inside with inside | ⟨other, inside, is⟩
        · rcases List.mem_cons.mp inside with is | inside
          · exact .inr ⟨source, List.mem_cons_self, is⟩
          · exact .inl inside
        · exact .inr ⟨other, List.mem_cons_of_mem _ inside, is⟩
      · rcases only other bytes there with inside | there
        · exact .inl inside
        · have there : data.observe other = .bytes bytes := there
          rw [all] at there
          split at there
          · next same =>
            cases there
            subst same
            exact .inl (stay _ List.mem_cons_self)
          · exact .inr there

/-- One more ticket waits, with what it brought. -/
theorem seated_more (seated : Seated hash settings session sealed) {data : CandidateData}
    (grows : DataGrows session.state.staged data) {ticket : PendingTicket} {id : String}
    {objects : List (ObjectKey × Bytes)} {tickets : Nat} (is : ticket.id = id)
    (fresh : session.state.queue.contains id = false)
    (room : ticket.reply = DevReply.reservation ticket.command ∧
      ticket.retained ≤ settings.limits.batchRetainedBytes ∧ Hex 32 id)
    (own : ∀ object ∈ objects, data.observe object.1 = .bytes object.2) :
    Seated hash settings { session with
      state := { session.state with
        staged := data
        queue := { session.state.queue with waiting := session.state.queue.waiting ++ [ticket] } }
      carried := session.carried ++ [⟨id, objects⟩]
      tickets } sealed := by
  have none' : ∀ other ∈ session.state.queue.waiting, other.id ≠ id := by
    intro other inside same
    unfold QueueState.contains at fresh
    rw [Bool.or_eq_false_iff] at fresh
    have := List.any_eq_false.mp fresh.1 other inside
    simp [same] at this
  refine ⟨seated.rooted, seated.installed, seated.backed, seated.pending, seated.transfer,
    seated.opened, seated.founder, seated.configured, dataGrows_trans seated.staged grows,
    fun item inside object among => ?_, seated.queue.done, ?_, ?_, fun item inside => ?_⟩
  · rcases List.mem_append.mp inside with inside | inside
    · exact grows.1 _ _ (seated.held item inside object among)
    · cases List.mem_singleton.mp inside
      exact own object among
  · show (session.state.queue.waiting ++ [ticket]).map PendingTicket.id =
      (session.carried ++ [(⟨id, objects⟩ : Session.Carried)]).map Session.Carried.ticket
    rw [List.map_append, List.map_append, seated.queue.order, List.map_singleton,
      List.map_singleton, is]
  · show ((session.state.queue.waiting ++ [ticket]).map PendingTicket.id).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨seated.queue.once, by simp, fun one inside other among => ?_⟩
    obtain ⟨own', member, rfl⟩ := List.mem_map.mp inside
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at among
    rw [among, is]
    exact none' own' member
  · rcases List.mem_append.mp inside with inside | inside
    · exact seated.queue.room item inside
    · cases List.mem_singleton.mp inside
      exact is ▸ room

/-- What a submission that is taken on adds: one ticket behind the others, with its sources + the
audit that it owes. -/
structure Joins (hash : Hash) (session session' : Session.SessionOf Held)
    (sources : List Session.Source) (command : Value) : Prop where
  form : (DevCommand.schema (textAt command "type")).any
    (DevCommand.transportShape · command) = true
  config : session'.state.config = session.state.config
  /-- Nothing that these refer to is another ticket's. -/
  whole : ∃ root, session.state.root = some root ∧ ∀ carried,
    session'.carried = session.carried ++ [carried] →
      Fvapi.Store.Session.whole hash root carried.objects command = true
  more : ∃ (ticket : PendingTicket) (objects : List (ObjectKey × Bytes)),
    session'.state.queue.waiting = session.state.queue.waiting ++ [ticket] ∧
    ticket.command = command ∧ session'.carried = session.carried ++ [⟨ticket.id, objects⟩] ∧
    (∀ source ∈ sources, kept hash source ∈ objects) ∧
    (∀ object ∈ objects, (∃ source ∈ sources, object = kept hash source) ∨
      ∃ bytes, DevCommand.answerAudit command = some bytes ∧ object =
        (⟨.record, hash bytes⟩, bytes)) ∧
    ∀ key bytes, session'.state.staged.observe key = .bytes bytes →
      (key, bytes) ∈ objects ∨ session.state.staged.observe key = .bytes bytes

/-- The audit that a command owes is its own. -/
theorem owed_kept {objects : List (ObjectKey × Bytes)} {command : Value} {source : Session.Source}
    (owes : source ∈ Fvapi.Store.Session.owed hash objects command) :
    ∃ bytes, DevCommand.answerAudit command = some bytes ∧
      kept hash source = (⟨.record, hash bytes⟩, bytes) := by
  unfold Fvapi.Store.Session.owed at owes
  split at owes
  · cases owes
  · next bytes is =>
    dsimp only at owes
    split at owes
    · rw [List.mem_singleton.mp owes]
      exact ⟨bytes, is, rfl⟩
    · cases owes

/-- A submission taken on: the store is as it was, one more ticket waits with what it brought. -/
theorem submit_seated (seated : Seated hash settings session sealed) {sources : List Session.Source}
    {command : Value}
    (ran : @Session.SessionOf.submit Held (Held.world hash) (Engine.host settings)
      Engine.fixtures (.native settings.root) session
        sources command = .ok (.ok session')) :
    Seated hash settings session' sealed ∧ session.state.poisoned = false ∧
      session'.state.poisoned = false ∧ session'.state.model = session.state.model ∧
        Joins hash session session' sources command := by
  obtain ⟨config, configured, own⟩ := seated.configured
  unfold Session.SessionOf.submit at ran
  cases clean : session.state.poisoned with
  | true =>
    simp only [clean, ↓reduceIte] at ran
    cases ran
  | false =>
  simp only [clean, Bool.false_eq_true, ↓reduceIte] at ran
  split at ran
  · cases ran
  next form =>
  have form : (DevCommand.schema (textAt command "type")).any
    (DevCommand.transportShape · command) = true := by simpa using form
  obtain ⟨one, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  split at ran
  · cases ran
  next state1 objects1 =>
  obtain ⟨data1, rfl, grows1, own1, -, come1, none1, only1⟩ := stages_exact sources seated.transfer
    seated.pending configured seated.opened seated.rooted clean (fun _ h => by cases h) first
  obtain ⟨two, second, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  split at ran
  · cases ran
  next state2 objects2 =>
  obtain ⟨data2, rfl, grows2, own2, stay2, -, none2, only2⟩ := stages_exact _
    (by exact seated.transfer) (by exact seated.pending) (by exact configured)
    (by exact seated.opened) (by exact seated.rooted) (by exact clean) own1 second
  dsimp only at ran
  split at ran
  · next root rootIs =>
    split at ran
    · cases ran
    next leans =>
    have leans : Fvapi.Store.Session.whole hash root objects2 command = true := by
      rw [Bool.not_eq_true', Bool.not_eq_false] at leans
      exact leans
    generalize fixedHex (session.tickets + 1) = id at ran
    obtain ⟨three, third, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    split at ran
    · cases ran
    next state3 header3 =>
    cases ran
    obtain ⟨response, went, rfl, rfl, well⟩ := step_ran third
    rw [driven_enqueue (by exact seated.transfer) (by exact seated.pending) (by exact configured)
      (by exact seated.opened) (by exact seated.rooted) (by exact clean)] at went
    obtain ⟨_, _, went⟩ := bound_ok went
    obtain ⟨ticket, is, same, fresh, reply, fits, named, asks⟩ := enqueue_state (id := id) (by
        unfold textAt Fvapi.Store.Session.framed
        dsimp only
        rw [FvapiProof.Store.StartupProject.member_object]
        rfl) (by
        unfold Fvapi.Store.Session.framed
        dsimp only
        rw [FvapiProof.Store.StartupProject.member_object]
        rfl) went well
    have asks : ticket.command = command := asks.trans (by
      unfold field Fvapi.Store.Session.framed
      dsimp only
      rw [FvapiProof.Store.StartupProject.member_object]
      rfl)
    rw [is]
    refine ⟨seated_more seated (dataGrows_trans grows1 grows2) same fresh
      ⟨reply, own.limits ▸ fits, named⟩ own2, rfl, clean, rfl, form, rfl,
        ⟨root, rootIs, fun carried is => by
          rw [← List.head_eq_of_cons_eq (List.append_cancel_left is)]
          exact leans⟩, ticket, objects2, rfl, asks,
        by rw [same], fun source inside => stay2 _ (come1 source inside), fun object inside => ?_,
        fun key bytes there => ?_⟩
    · rcases none2 object inside with inside | ⟨source, owes, is⟩
      · rcases none1 object inside with inside | brought
        · cases inside
        · exact .inl brought
      · obtain ⟨bytes, audit, same⟩ := owed_kept owes
        exact .inr ⟨bytes, audit, is.trans same⟩
    · rcases only2 key bytes there with inside | there
      · exact .inl inside
      · rcases only1 key bytes there with inside | there
        · exact .inl (stay2 _ inside)
        · exact .inr there
  · cases ran

theorem submit_trim {sources : List Session.Source} {command : Value} (trim : Trim session sealed)
    (joins : Joins hash session session' sources command) : Trim session' sealed := by
  obtain ⟨ticket, objects, -, -, carried, -, -, only⟩ := joins.more
  refine ⟨trim.slim, fun key bytes there => ?_⟩
  rw [carried]
  rcases only key bytes there with inside | there
  · exact .inl ⟨_, List.mem_append_right _ List.mem_cons_self, inside⟩
  · exact (trim.only key bytes there).imp_left fun ⟨other, inside, brought⟩ =>
      ⟨other, List.mem_append_left _ inside, brought⟩

/-- A tick: the clock alone. -/
theorem tick_seated (seated : Seated hash settings session sealed) {wall monotonic : Nat}
    (ran : @Session.SessionOf.clock Held (Held.world hash) (Engine.host settings)
      Engine.fixtures (.native settings.root) session
        wall monotonic = .ok session') :
    Seated hash settings session' sealed ∧ ∃ (config : DevConfig.Config) (reads : ReadState),
      session' = { session with state := { session.state with
        config := some { config with clock := wall, monotonic }, reads } } := by
  obtain ⟨config, configured, own⟩ := seated.configured
  unfold Session.SessionOf.clock at ran
  obtain ⟨one, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  split at ran
  · cases ran
  next state1 header1 =>
  cases ran
  obtain ⟨response, went, rfl, rfl, well⟩ := step_ran first
  rw [driven_clock seated.transfer seated.pending configured] at went
  obtain ⟨_, _, went⟩ := bound_ok went
  obtain ⟨bound, reads, is⟩ := clock_state went well
  have times : numberAt (Fvapi.Store.Session.framed "clock" [("clock_ms", .int wall),
      ("monotonic_ms", .int monotonic)]).header "clock_ms" = wall ∧
      numberAt (Fvapi.Store.Session.framed "clock" [("clock_ms", .int wall),
        ("monotonic_ms", .int monotonic)]).header "monotonic_ms" = monotonic := by
    unfold numberAt Fvapi.Store.Session.framed
    dsimp only
    rw [FvapiProof.Store.StartupProject.member_object,
      FvapiProof.Store.StartupProject.member_object]
    exact ⟨rfl, rfl⟩
  rw [times.1] at bound
  rw [times.1, times.2] at is
  rw [is]
  exact ⟨⟨seated.rooted, seated.installed, seated.backed, seated.pending, seated.transfer,
    seated.opened, seated.founder, ⟨_, rfl, own.limits, bound, own.ids, own.cursors,
      own.temporaries, own.instances, own.allow⟩, seated.staged, seated.held, seated.queue⟩,
    config, reads, rfl⟩

/-! A drain's answers told. -/

/-- Every settled ticket of the queue released once: none is left. -/
theorem released : ∀ (settled : List CompletedTicket) (queue : QueueState),
    queue.completed.Perm settled → (settled.map CompletedTicket.id).Nodup →
    settled.foldlM (fun queue ticket => match releaseCompletion queue ticket.id with
      | .ok queue => Except.ok queue
      | .error _ => .error (Trap.capability "session_release")) queue =
        .ok { queue with completed := [] }
  | [], ⟨_, _⟩, same, _ => by cases same.eq_nil; rfl
  | ticket :: settled, queue, same, once => by
    have inside : queue.completed.any (fun item => item.id == ticket.id) = true :=
      List.any_eq_true.mpr ⟨ticket, same.symm.subset List.mem_cons_self, by simp⟩
    obtain ⟨others, once⟩ := List.nodup_cons.mp once
    have next : (queue.completed.filter fun item => item.id != ticket.id).Perm settled := by
      refine (same.filter _).trans (List.Perm.of_eq ?_)
      rw [List.filter_cons_of_neg (by simp)]
      refine List.filter_eq_self.mpr fun item among => ?_
      rw [bne_iff_ne]
      intro same
      exact others (List.mem_map.mpr ⟨item, among, same⟩)
    rw [List.foldlM_cons, releaseCompletion, ite_eq_left inside]
    exact released settled _ next once

/-- After a drain that settled the queue's first tickets the session tells their answers, in their
order, + is at rest with the others. -/
theorem publish_seated {queue : QueueState} {selected : List PendingTicket} {outcomes : List Value}
    {charge : String → Value → Nat}
    (seated : Seated hash settings { session with state := { session.state with queue } } sealed)
    (settles : settleTickets queue selected outcomes charge = .ok session.state.queue) :
    ∃ next, session.publish = .ok (next, (selected.map PendingTicket.id).zip outcomes) ∧
      Seated hash settings next sealed.resident ∧ Trim next sealed.resident ∧
      selected.length = outcomes.length ∧ next.carried = session.carried.drop selected.length ∧
      next.state.queue.waiting = queue.waiting.drop selected.length ∧
      next.state.poisoned = session.state.poisoned ∧
      next.state.model = session.state.model.map fun machine =>
        { machine with acquisition := none, openedRoot := none } := by
  unfold settleTickets at settles
  split at settles
  · cases settles
  next fits =>
  rw [not_or, not_or, Decidable.not_not, Decidable.not_not] at fits
  obtain ⟨long, front, -⟩ := fits
  have settles := (Except.ok.inj settles).symm
  generalize same : (selected.zip outcomes).map (fun item : PendingTicket × Value =>
    (⟨item.1.id, item.2, charge item.1.id item.2⟩ : CompletedTicket)) = settled
  have folded : ∀ (items : List (PendingTicket × Value)) (from' : List CompletedTicket),
      items.foldl (fun completed (ticket, result) =>
        ⟨ticket.id, result, charge ticket.id result⟩ :: completed) from' =
        (items.map fun item : PendingTicket × Value =>
          (⟨item.1.id, item.2, charge item.1.id item.2⟩ : CompletedTicket)).reverse ++ from' := by
    intro items
    induction items with
    | nil => intro from'; rfl
    | cons item items next =>
      intro from'
      rw [List.foldl_cons, next, List.map_cons, List.reverse_cons, List.append_assoc]
      rfl
  have ids : settled.map CompletedTicket.id = selected.map PendingTicket.id := by
    have firsts := congrArg (List.map PendingTicket.id) (List.map_fst_zip (Nat.le_of_eq long))
    rw [List.map_map] at firsts
    rw [← same, List.map_map]
    exact firsts
  have count : settled.length = selected.length := by
    rw [← List.length_map (f := CompletedTicket.id), ids, List.length_map]
  have after : session.state.queue = ⟨queue.waiting.drop selected.length, settled.reverse⟩ := by
    rw [settles, folded, same, seated.queue.done, List.append_nil]
  have order : (session.carried.take settled.length).map Session.Carried.ticket =
      settled.map CompletedTicket.id := by
    rw [count, ids, front, List.map_take, List.map_take]
    exact congrArg (List.take selected.length) seated.queue.order.symm
  have once : (settled.map CompletedTicket.id).Nodup := by
    rw [ids, front, List.map_take]
    exact seated.queue.once.sublist (List.take_sublist _ _)
  have told : settled.map (fun ticket => (ticket.id, ticket.result)) =
      (selected.map PendingTicket.id).zip outcomes := by
    rw [← same, List.map_map, List.zip_map_left]
    rfl
  have back : session.state.queue.completed.reverse = settled := by
    rw [after, List.reverse_reverse]
  have gone := released settled session.state.queue
    (by rw [after]; exact List.reverse_perm settled) once
  have left : Seated hash settings ({ session with
      state := { session.state with queue := ⟨queue.waiting.drop selected.length, []⟩ }
      carried := session.carried.drop selected.length } : Session.SessionOf Held) sealed := by
    refine ⟨seated.rooted, seated.installed, seated.backed, seated.pending, seated.transfer,
      seated.opened, seated.founder, seated.configured, seated.staged,
      fun ticket inside => seated.held ticket (List.mem_of_mem_drop inside), rfl, ?_, ?_,
      fun ticket inside => seated.queue.room ticket (List.mem_of_mem_drop inside)⟩
    · show (queue.waiting.drop selected.length).map PendingTicket.id =
        (session.carried.drop selected.length).map Session.Carried.ticket
      rw [List.map_drop, List.map_drop]
      exact congrArg (List.drop selected.length) seated.queue.order
    · show ((queue.waiting.drop selected.length).map PendingTicket.id).Nodup
      rw [List.map_drop]
      exact seated.queue.once.sublist (List.drop_sublist _ _)
  refine ⟨_, ?_, seated_rest left, rest_trim left.rooted, long, ?_⟩
  · unfold Session.SessionOf.publish
    simp only [back, order, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [told, count]
    refine (congrArg (fun left : Except Trap QueueState => left.bind _) gone).trans ?_
    rw [after]
    rfl
  · rw [rest_is left.rooted]
    exact ⟨rfl, rfl, rfl, rfl⟩

end Session

end FvapiProof.Store.CrashRest
