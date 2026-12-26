import FvapiProof.Store.CostRoots
import FvapiProof.Store.G4Driver
import FvapiProof.Store.K2Startup
import FvapiProof.Store.N8Cut

/-! E-A40 full rule, the driver's sites (contract `docs/contracts/U4A-ea40.md` § 8): the certified
enqueue's view, its dropped command parse, the tickets a drain takes, a pause's ids, a settlement's
completions, the model's bounded read. That the envelope covers every run = U19P's obligation, not
claimed here. -/

open private Fvapi.Store.DevRuntime.enqueue Fvapi.Store.DevRuntime.enqueueSchema
  Fvapi.Store.DevRuntime.commandParserBy Fvapi.Store.DevRuntime.certified
  Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.invalid Fvapi.Store.DevRuntime.failure
  Fvapi.Store.DevRuntime.success Fvapi.Store.DevRuntime.validateTransport
  Fvapi.Store.DevRuntime.inputSchema Fvapi.Store.DevRuntime.overBudget
  from Fvapi.Store.DevRuntime
open private Fvapi.Store.DevCommand.load Fvapi.Store.DevCommand.context
  Fvapi.Store.DevCommand.attempt Fvapi.Store.DevCommand.optionalAttempt
  Fvapi.Store.DevCommand.resolved Fvapi.Store.DevCommand.verification
  Fvapi.Store.DevCommand.record from Fvapi.Store.DevCommand
open private Fvapi.Store.ModelIO.chunks from Fvapi.Store.ModelIO

namespace FvapiProof.Store.ActiveSites

open Fvapi.Json Fvapi.Store FvapiProof.Store.K2Startup
open scoped FvapiProof.Store.G4Driver

section View

theorem claimed_of_own {value : Value} {key : ObjectKey} {bytes : Bytes}
    (own : DevCommand.ownAudit value = some (key, bytes)) :
    DevCommand.claimedAudit value = some key := by
  unfold DevCommand.ownAudit at own
  unfold DevCommand.claimedAudit
  split at own
  · cases own
  · rename_i update
    rw [ite_eq_right update]
    cases found : member value "resolved" with
    | none => simp [found] at own
    | some supplied =>
      simp only [found] at own
      split at own
      · rename_i same
        simp only [Option.some.injEq, Prod.mk.injEq] at own
        obtain ⟨rfl, -⟩ := own
        have digest : (⟨textAt (field supplied "request") "sha256"⟩ : Digest) = _ :=
          congrArg AnyRecordRef.digest same
        simp only [Option.map_some, digest]
      · cases own

theorem findSome_audit (key : ObjectKey) : ∀ commands : List Value,
    commands.findSome? (ActiveWork.auditView.auditAt key) =
      ((commands.filterMap DevCommand.ownAudit).find? (·.1 == key)).map Prod.snd
  | [] => rfl
  | command :: rest => by
    have later := findSome_audit key rest
    rw [List.findSome?_cons, List.filterMap_cons]
    cases own : DevCommand.ownAudit command with
    | none =>
      have skipped : ActiveWork.auditView.auditAt key command = none := by
        unfold ActiveWork.auditView.auditAt
        split <;> simp [own]
      simp only [skipped, later]
    | some audit =>
      obtain ⟨claimed, bytes⟩ := audit
      have claims := claimed_of_own own
      by_cases same : claimed = key
      · subst same
        simp [ActiveWork.auditView.auditAt, claims, own]
      · have skipped : ActiveWork.auditView.auditAt key command = none := by
          simp [ActiveWork.auditView.auditAt, claims, same]
        rw [skipped]
        simp only [later]
        rw [List.find?_cons_of_neg (by simpa using same)]

/-- The admission view = the frozen one over the commands' own audits, each encoded only when a walk
looks its key up. -/
theorem auditView_eq (staged : CandidateData) (commands : List Value) :
    ActiveWork.auditView staged commands =
      DevBudget.viewOver staged (commands.filterMap DevCommand.ownAudit) := by
  funext key
  unfold ActiveWork.auditView DevBudget.viewOver
  cases staged.observe key with
  | missing =>
    simp only [findSome_audit]
    cases (commands.filterMap DevCommand.ownAudit).find? (·.1 == key) <;> rfl
  | bytes => rfl
  | _ => rfl

end View

section Parse

/-- Not a protocol misuse. -/
def Kept {α : Type} (result : Except DevCommand.DecodeError α) : Prop :=
  result ≠ .error .usage

theorem Kept.bind {α β : Type} {first : Except DevCommand.DecodeError α}
    {next : α → Except DevCommand.DecodeError β} (kept : Kept first)
    (more : ∀ value, first = .ok value → Kept (next value)) : Kept (first >>= next) := by
  cases first with
  | error error =>
    intro usage
    simp only [Bind.bind, Except.bind, Except.error.injEq] at usage
    exact kept (by rw [usage])
  | ok value => exact more value rfl

theorem load_kept (data : CandidateData) (kind : Kind) (value : Value) (hash : Hash) :
    Kept (Fvapi.Store.DevCommand.load data kind value hash) := by
  unfold Fvapi.Store.DevCommand.load
  intro usage
  dsimp only at usage
  split at usage <;> simp at usage

theorem context_kept (data : CandidateData) (value : Value) (hash : Hash) :
    Kept (Fvapi.Store.DevCommand.context data value hash) := by
  unfold Fvapi.Store.DevCommand.context
  exact Kept.bind (load_kept _ _ _ _) fun _ _ => nofun

theorem attempt_kept (data : CandidateData) (caller : String) (row : Option String)
    (reference : Value) (hash : Hash) :
    Kept (Fvapi.Store.DevCommand.attempt data caller row reference hash) := by
  unfold Fvapi.Store.DevCommand.attempt
  refine Kept.bind (load_kept _ _ _ _) fun payload _ => ?_
  split
  · nofun
  · split <;> nofun

theorem optionalAttempt_kept (data : CandidateData) (caller : String) (row : Option String)
    (value : Value) (hash : Hash) :
    Kept (Fvapi.Store.DevCommand.optionalAttempt data caller row value hash) := by
  unfold Fvapi.Store.DevCommand.optionalAttempt
  split
  · nofun
  · rename_i reference _
    have kept := attempt_kept data caller row reference hash
    cases found : Fvapi.Store.DevCommand.attempt data caller row reference hash with
    | ok => nofun
    | error error =>
      rw [found] at kept
      intro usage
      simp only [Except.map, Except.error.injEq] at usage
      exact kept (by rw [usage])

theorem resolved_kept (state : State) (data : CandidateData) (ctx : Context) (value : Value)
    (hash : Hash) (latest : String → String → Option Row) :
    Kept (Fvapi.Store.DevCommand.resolved state data ctx value hash latest) := by
  unfold Fvapi.Store.DevCommand.resolved
  repeat' split
  all_goals nofun

/-- A value of the schema names a status `verificationOf` reads. -/
theorem verification_kept {value : Value} (denotes : Denotes verificationSchema value) :
    Kept (Fvapi.Store.DevCommand.verification value) := by
  simp only [verificationSchema, Denotes, BranchDenotes, or_false] at denotes
  rcases denotes with certified | plain
  · obtain ⟨status, located, shape⟩ := required_present (name := "status") certified
      (List.mem_cons_self ..)
    cases status <;> simp only [Fvapi.Store.literal, atom, Denotes, ScalarDenotes] at shape
    subst shape
    have read : textAt value "status" = "kernel_certificate" := by simp only [textAt, located]
    simp only [Fvapi.Store.DevCommand.verification, DevCommand.verificationOf, read]
    nofun
  · obtain ⟨status, located, shape⟩ := required_present (name := "status") plain
      (List.mem_cons_self ..)
    cases status <;>
      simp only [enumeration, Fvapi.Store.literal, atom, List.map, Denotes, BranchDenotes,
        ScalarDenotes, or_false] at shape
    rename_i text
    have read : textAt value "status" = text := by simp only [textAt, located]
    rcases shape with rfl | rfl <;>
      simp only [Fvapi.Store.DevCommand.verification, DevCommand.verificationOf, read] <;> nofun

theorem rowState_known {value : Value} {name : String}
    (present : ∃ held, member value name = some held ∧ Denotes stateSchema held) :
    ∃ state, DevCommand.rowState (textAt value name) = some state := by
  obtain ⟨held, located, shape⟩ := present
  cases held <;>
    simp only [stateSchema, enumeration, Fvapi.Store.literal, atom, List.map, Denotes,
      BranchDenotes, ScalarDenotes, or_false] at shape
  rename_i text
  have read : textAt value name = text := by simp only [textAt, located]
  rw [read]
  rcases shape with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem kind_known {value : Value} {kinds : List Kind}
    (denotes : Denotes (refsSchema kinds) value) :
    ∃ kind, kindOfName (textAt value "kind") = some kind := by
  simp only [refsSchema, Denotes] at denotes
  induction kinds with
  | nil => simp only [List.map, BranchDenotes] at denotes
  | cons kind rest ih =>
    simp only [List.map, BranchDenotes] at denotes
    rcases denotes with this | later
    · obtain ⟨tag, located, shape⟩ := required_present (name := "kind") this
        (List.mem_cons_self ..)
      cases tag <;> simp only [Fvapi.Store.literal, atom, Denotes, ScalarDenotes] at shape
      subst shape
      have read : textAt value "kind" = kindName kind := by simp only [textAt, located]
      rw [read]
      cases kind <;> exact ⟨_, rfl⟩
    · exact ih later

/-- A command that passed the transport check never fails as a protocol misuse: its schema fixes
every name the parse looks up. -/
theorem decode_kept (state : State) (data : CandidateData) (value : Value) (hash : Hash)
    (latest : String → String → Option Row) {shape : Schema}
    (known : DevCommand.schema (textAt value "type") = some shape)
    (carried : DevCommand.transportShape shape value = true) :
    Kept (DevCommand.decode state data value hash latest) := by
  unfold DevCommand.decode
  simp only [known, carried]
  by_cases denotes : Denotes shape value
  · simp only [denotes, not_true_eq_false, ↓reduceIte]
    generalize textAt value "type" = tag at known ⊢
    unfold DevCommand.schema at known
    split at known <;> cases known
    · exact Kept.bind (context_kept _ _ _) fun _ _ => nofun
    · refine Kept.bind (context_kept _ _ _) fun _ _ => ?_
      rw [ite_eq_left rfl]
      exact Kept.bind (load_kept _ _ _ _) fun _ _ => nofun
    · refine Kept.bind (context_kept _ _ _) fun _ _ => ?_
      rw [ite_eq_right (by decide)]
      nofun
    · split
      · nofun
      · obtain ⟨held, located, shape⟩ := required_present (name := "verification") denotes
          (List.mem_of_getElem? (i := 8) rfl)
        have read : field value "verification" = held := by
          simp only [field, located, Option.getD_some]
        exact Kept.bind (context_kept _ _ _) fun _ _ => Kept.bind (load_kept _ _ _ _) fun _ _ =>
          Kept.bind (read ▸ verification_kept shape) fun _ _ => nofun
    · refine Kept.bind (context_kept _ _ _) fun _ _ => ?_
      obtain ⟨status, named⟩ := rowState_known (required_present (name := "state") denotes
        (List.mem_of_getElem? (i := 5) rfl))
      rw [named]
      exact Kept.bind (resolved_kept _ _ _ _ _ _) fun _ _ =>
        Kept.bind (optionalAttempt_kept _ _ _ _ _) fun _ _ => nofun
    · exact Kept.bind (context_kept _ _ _) fun _ _ => Kept.bind (load_kept _ _ _ _) fun _ _ =>
        Kept.bind (load_kept _ _ _ _) fun _ _ =>
          Kept.bind (optionalAttempt_kept _ _ _ _ _) fun _ _ => nofun
    · exact Kept.bind (load_kept _ _ _ _) fun _ _ => nofun
    · exact Kept.bind (context_kept _ _ _) fun _ _ => nofun
    · obtain ⟨held, located, shape⟩ := required_present (name := "record") denotes
        (List.mem_of_getElem? (i := 2) rfl)
      have read : field value "record" = held := by simp only [field, located, Option.getD_some]
      obtain ⟨kind, named⟩ := kind_known shape
      rw [read, named]
      nofun
    · nofun
  · simp only [denotes, not_false_eq_true, ↓reduceIte]
    nofun

end Parse

section Selection

theorem longest_step (test : Nat → Bool) {low high : Nat} (more : ¬ high ≤ low) :
    ActiveWork.longest test low high =
      if test ((low + high + 1) / 2) = true then
        ActiveWork.longest test ((low + high + 1) / 2) high
      else ActiveWork.longest test low ((low + high + 1) / 2 - 1) := by
  rw [ActiveWork.longest, ite_eq_right more]

theorem longest_spec (test : Nat → Bool) (low high : Nat) (ordered : low ≤ high) :
    low ≤ ActiveWork.longest test low high ∧ ActiveWork.longest test low high ≤ high ∧
      (ActiveWork.longest test low high = low ∨
        test (ActiveWork.longest test low high) = true) := by
  induction low, high using ActiveWork.longest.induct test with
  | case1 low high stop =>
    rw [ActiveWork.longest, ite_eq_left stop]
    exact ⟨Nat.le_refl _, by omega, Or.inl rfl⟩
  | case2 low high more middle passes ih =>
    have passed : test ((low + high + 1) / 2) = true := passes
    rw [longest_step test more, ite_eq_left passed]
    obtain ⟨above, below, found⟩ := ih (by omega)
    refine ⟨Nat.le_trans (by omega) above, below, Or.inr ?_⟩
    rcases found with same | tested
    · exact same ▸ passed
    · exact tested
  | case3 low high more middle fails ih =>
    have failed : ¬ test ((low + high + 1) / 2) = true := fails
    rw [longest_step test more, ite_eq_right failed]
    obtain ⟨above, below, found⟩ := ih (by omega)
    exact ⟨above, Nat.le_trans below (by omega), found⟩

/-- Over a test that keeps failing once it fails, nothing longer passes. That a drain's own test
(`ActiveWork.fits` over longer + longer prefixes) is one = owed with the bound's proof (U19P); until
then `active-terms.py` holds each drain of ≤ 64 tickets against a search of every count. -/
theorem longest_max (test : Nat → Bool) (low high : Nat)
    (falls : ∀ short long, short ≤ long → test long = true → test short = true) (count : Nat)
    (longer : ActiveWork.longest test low high < count) (inside : count ≤ high) :
    test count = false := by
  induction low, high using ActiveWork.longest.induct test with
  | case1 low high stop =>
    rw [ActiveWork.longest, ite_eq_left stop] at longer
    omega
  | case2 low high more middle passes ih =>
    have passed : test ((low + high + 1) / 2) = true := passes
    rw [longest_step test more, ite_eq_left passed] at longer
    exact ih longer inside
  | case3 low high more middle fails ih =>
    have failed : ¬ test ((low + high + 1) / 2) = true := fails
    rw [longest_step test more, ite_eq_right failed] at longer
    by_cases short : count ≤ (low + high + 1) / 2 - 1
    · exact ih longer short
    · cases tested : test count with
      | false => rfl
      | true => exact absurd (falls _ count (by omega) tested) failed

/-- What a drain takes: a prefix of the frozen one, never empty beside waiting tickets that fit it,
within the active bound unless it is a single ticket (its certificate covers it). -/
theorem drainSelection_spec (limits : Limits) (root : SealedRoot) (staged : Nat)
    (queue : QueueState) :
    ∃ count, drainSelection limits root staged queue = (drainPrefix limits queue).take count ∧
      count ≤ (drainPrefix limits queue).length ∧
      (drainPrefix limits queue ≠ [] → 0 < count) ∧
      (count ≤ 1 ∨ ActiveWork.fits limits root staged
        ((((drainPrefix limits queue).take count).map PendingTicket.load).foldl
          ActiveWork.Load.add {}) = true) := by
  refine ⟨_, rfl, ?_⟩
  generalize drainPrefix limits queue = tickets
  unfold ActiveWork.fitting
  dsimp only
  rw [List.length_map]
  split
  · rename_i whole
    refine ⟨Nat.le_refl _, List.length_pos_iff.mpr, ?_⟩
    rcases whole with single | fitted
    · exact Or.inl single
    · right
      rw [List.take_length]
      rwa [← List.length_map (f := PendingTicket.load), List.take_length] at fitted
  · rename_i partly
    have several : 1 < tickets.length := by omega
    obtain ⟨above, below, found⟩ := longest_spec (fun count =>
      ActiveWork.fits limits root staged
        (((tickets.map PendingTicket.load).take count).foldl ActiveWork.Load.add {}))
      1 (tickets.length - 1) (by omega)
    refine ⟨by omega, fun _ => by omega, ?_⟩
    rcases found with single | fitted
    · exact Or.inl (by omega)
    · exact Or.inr (by rwa [List.map_take])

end Selection

section Pause

/-- A pause lists the ids it listed before: read off the waiting tickets its run holds. -/
theorem evaluationStart_accepted {state : DevRuntime.State}
    {program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {purpose : ModelIO.EntropyPurpose} {request : Value} {operation : String}
    {tickets : List String} {noNormalHeader : Bool} {pending : DevRuntime.Deferred}
    {machine : ModelIO.Machine}
    (ran : DevRuntime.ModelOps.evaluationStart state program purpose request operation tickets
      noNormalHeader = .ok (pending, machine)) :
    pending.accepted = state.queue.waiting.map PendingTicket.id ∧ pending.tickets = tickets := by
  unfold DevRuntime.ModelOps.evaluationStart at ran
  exits
  all_goals first
    | (cases ran; exact ⟨rfl, rfl⟩)
    | cases ran

end Pause

section Settlement

private theorem prepended {α β : Type} (f : α → β) : ∀ (items : List α) (kept : List β),
    (items.foldl (fun kept item => f item :: kept) kept).Perm (kept ++ items.map f)
  | [], kept => by simp
  | item :: rest, kept => by
    refine (prepended f rest (f item :: kept)).trans ?_
    simp only [List.map_cons, List.cons_append]
    exact (List.perm_middle (l₁ := kept)).symm

/-- The settlement before E-A40: a drain's completions go behind the retained ones. -/
def settleFrozen (queue : QueueState) (selected : List PendingTicket) (results : List Value)
    (charge : String → Value → Nat) : Except RuntimeError QueueState :=
  if selected.length ≠ results.length ∨
      selected.map PendingTicket.id ≠ (queue.waiting.take selected.length).map PendingTicket.id ∨
      (selected.zip results).any (fun (ticket, result) =>
        ticket.reply < charge ticket.id result) then
    .error (.semantic .invalid)
  else .ok { queue with
    waiting := queue.waiting.drop selected.length
    completed := queue.completed ++ (selected.zip results).map fun (ticket, result) =>
      ⟨ticket.id, result, charge ticket.id result⟩ }

/-- A settlement = the frozen one: the same refusals, the same waiting tickets, the same completions
in another order (ids are unique; every reader finds or filters by id, or sums the replies). -/
theorem settleTickets_completed (queue : QueueState) (selected : List PendingTicket)
    (results : List Value) (charge : String → Value → Nat) :
    match settleTickets queue selected results charge,
        settleFrozen queue selected results charge with
    | .ok settled, .ok frozen =>
      settled.waiting = frozen.waiting ∧ settled.completed.Perm frozen.completed
    | .error error, .error frozen => error = frozen
    | _, _ => False := by
  by_cases refused : selected.length ≠ results.length ∨
      selected.map PendingTicket.id ≠ (queue.waiting.take selected.length).map PendingTicket.id ∨
      (selected.zip results).any (fun (ticket, result) =>
        ticket.reply < charge ticket.id result)
  · have same : settleTickets queue selected results charge = .error (.semantic .invalid) :=
      ite_eq_left refused
    have frozen : settleFrozen queue selected results charge = .error (.semantic .invalid) :=
      ite_eq_left refused
    rw [same, frozen]
  · unfold settleTickets settleFrozen
    rw [ite_eq_right refused, ite_eq_right refused]
    exact ⟨rfl, prepended (fun (pair : PendingTicket × Value) =>
      (⟨pair.1.id, pair.2, charge pair.1.id pair.2⟩ : CompletedTicket)) _ _⟩

end Settlement

section Read

open Fvapi.Store.ModelIO (compared)
open FvapiProof.Bytes (size_toList toList_inj toList_extract toList_drop toList_drop_end)

/-- A run compared in place = its bytes are a prefix of the other's rest. -/
theorem sameRun_prefix (first second : Bytes) : ∀ (count i j : Nat), j + count ≤ second.size →
    sameRun first i second j count =
      ((second.data.toList.drop j).take count).isPrefixOf (first.data.toList.drop i)
  | 0, _, _, _ => by simp [sameRun]
  | count + 1, i, j, within => by
    have inside : j < second.size := by omega
    rw [toList_drop second j inside, List.take_succ_cons]
    by_cases held : i < first.size
    · rw [toList_drop first i held, sameRun]
      simp only [held, inside, and_self, ↓reduceDIte, List.isPrefixOf]
      by_cases same : first[i] = second[j]
      · simp only [same, beq_self_eq_true, ↓reduceIte, Bool.true_and]
        exact sameRun_prefix first second count (i + 1) (j + 1) (by omega)
      · have back : ¬ second[j] = first[i] := fun h => same h.symm
        simp [same, back]
    · rw [toList_drop_end first i (by omega), sameRun]
      simp [held]

theorem compared_taken (job file : Bytes) (start count : Nat) (left : Bytes) :
    compared job file start count left =
      if ((file.data.toList.drop start).take count).isPrefixOf left.data.toList then
        left.extract ((file.data.toList.drop start).take count).length left.size
      else job.push 0 := by
  have length : ((file.data.toList.drop start).take count).length =
      min count (file.size - start) := by
    rw [List.length_take, List.length_drop, ← size_toList]
  unfold compared
  dsimp only
  rw [length]
  by_cases past : file.size ≤ start
  · have none_ : min count (file.size - start) = 0 := by omega
    rw [none_, toList_drop_end file start past]
    simp [sameRun]
  · have taken : (file.data.toList.drop start).take (min count (file.size - start)) =
        (file.data.toList.drop start).take count := by
      rw [List.take_eq_take_iff, List.length_drop, ← size_toList]
      omega
    rw [sameRun_prefix left file _ 0 start (by omega), List.drop_zero, taken]

/-- A reused file's buffer after reads of these lengths, the first from `start`. -/
def afterReads (job file : Bytes) : List Nat → Nat → Bytes → Bytes
  | [], _, left => left
  | count :: rest, start, left =>
    afterReads job file rest (start + count)
      (if job.size < left.size then left else compared job file start count left)

theorem afterReads_differs (job file : Bytes) : ∀ (reads : List Nat) (start : Nat) (left : Bytes),
    job.size < left.size → afterReads job file reads start left = left
  | [], _, _, _ => rfl
  | count :: rest, start, left, longer => by
    rw [afterReads, ite_eq_left longer]
    exact afterReads_differs job file rest _ left longer

/-- Whatever pieces the reads give, a file leaves its buffer empty exactly when the bytes read =
the job's, an end reported early (V14 `zero`) included. `equalBytes` demands besides that the reads
reached the file's size (S06): then the bytes read = the whole file. -/
theorem afterReads_verdict (job file : Bytes) : ∀ (reads : List Nat) (start : Nat) (left : Bytes),
    left.size ≤ job.size →
      (afterReads job file reads start left = .empty ↔
        (file.data.toList.drop start).take reads.sum = left.data.toList)
  | [], start, left, _ => by
    rw [List.sum_nil, List.take_zero]
    exact ⟨fun same => (congrArg (fun held : Bytes => held.data.toList)
      (show left = .empty from same)).symm, fun same => toList_inj.mp same.symm⟩
  | count :: rest, start, left, within => by
    rw [List.sum_cons, List.take_add, afterReads, ite_eq_right (by omega), compared_taken]
    by_cases agrees :
        ((file.data.toList.drop start).take count).isPrefixOf left.data.toList = true
    · rw [ite_eq_left agrees]
      obtain ⟨tail, split⟩ := List.isPrefixOf_iff_prefix.mp agrees
      have remains : (left.extract ((file.data.toList.drop start).take count).length
          left.size).data.toList = tail := by
        rw [toList_extract, size_toList, List.take_length, ← split, List.drop_left]
      have shorter : (left.extract ((file.data.toList.drop start).take count).length
          left.size).size ≤ job.size := by
        rw [size_toList, remains]
        rw [size_toList left, ← split, List.length_append] at within
        omega
      rw [afterReads_verdict job file rest (start + count) _ shorter, remains, List.drop_drop]
      constructor
      · intro same
        rw [same, split]
      · intro same
        exact List.append_cancel_left (same.trans split.symm)
    · rw [ite_eq_right agrees,
        afterReads_differs job file rest _ _ (by rw [ByteArray.size_push]; omega)]
      refine ⟨fun same => ?_, fun same => absurd ?_ agrees⟩
      · have size := congrArg ByteArray.size same
        rw [ByteArray.size_push] at size
        exact absurd size (Nat.succ_ne_zero _)
      · exact List.isPrefixOf_iff_prefix.mpr ⟨_, same⟩

/-- The write list before E-A40: every write a copied run of the job's rest. -/
def chunksFrozen : Nat → Bytes → List ModelIO.Instruction
  | 0, _ => []
  | fuel + 1, bytes =>
    if bytes.size = 0 then [] else
      .before (.write "file" (bytes.extract 0 1073741824)) ::
        chunksFrozen fuel (bytes.extract 1073741824 bytes.size)

/-- A job is written by the same calls: one that fits a write is handed over whole. -/
theorem chunks_eq : ∀ (fuel : Nat) (bytes : Bytes),
    Fvapi.Store.ModelIO.chunks fuel bytes = chunksFrozen fuel bytes
  | 0, _ => rfl
  | fuel + 1, bytes => by
    rw [Fvapi.Store.ModelIO.chunks, chunksFrozen]
    by_cases none_ : bytes.size = 0
    · rw [ite_eq_left none_, ite_eq_left none_]
    · rw [ite_eq_right none_, ite_eq_right none_]
      by_cases short : bytes.size ≤ 1073741824
      · have whole : bytes.extract 0 1073741824 = bytes := by
          rw [show 1073741824 = max 1073741824 bytes.size by omega,
            ByteArray.extract_zero_max_size]
        have rest : (bytes.extract 1073741824 bytes.size).size = 0 := by
          rw [ByteArray.size_extract]
          omega
        rw [ite_eq_left short, whole]
        cases fuel with
        | zero => rfl
        | succ fuel => rw [chunksFrozen, ite_eq_left rest]
      · rw [ite_eq_right short, chunks_eq fuel]

end Read

section Explicit

/-- An explicit frame passes when its envelope over the current state fits + the frozen charge F
does, over the staged data + its own commands' audits. -/
theorem overBudget_spec (config : DevConfig.Config) (root : SealedRoot) (staged : CandidateData)
    (header : Value) (commands : List Value) :
    Fvapi.Store.DevRuntime.overBudget config root staged header commands = false ↔
      ActiveWork.admits config.limits root staged.objectCount
          (DevBudget.viewOver staged (commands.filterMap DevCommand.ownAudit)) commands = true ∧
        DevBudget.chargedExceeds config.limits.batchRetainedBytes root.live.contains
          (DevBudget.viewOver staged (commands.filterMap DevCommand.ownAudit))
          ⟨header, []⟩ commands = false := by
  unfold Fvapi.Store.DevRuntime.overBudget
  simp only [auditView_eq, Bool.or_eq_false_iff, Bool.not_eq_false']

end Explicit

section Enqueue

theorem parse_answers (state : Fvapi.Store.State) (data : CandidateData) (value : Value)
    (latest : String → String → Option Row) {shape : Schema}
    (known : DevCommand.schema (textAt value "type") = some shape)
    (carried : DevCommand.transportShape shape value = true) :
    ∃ parsed, Fvapi.Store.DevRuntime.commandParserBy latest state data value = .ok parsed := by
  have kept := decode_kept state data value sha256 latest known carried
  unfold Fvapi.Store.DevRuntime.commandParserBy
  cases decoded : DevCommand.decode state data value (latest := latest) with
  | ok command => exact ⟨_, rfl⟩
  | error error =>
    cases error with
    | usage => exact absurd decoded kept
    | decision error => exact ⟨_, rfl⟩

/-- `enqueue` with the command parse it made before E-A40; the usage trap was its one effect. -/
def parsingEnqueue (state : DevRuntime.State) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) : Except DevRuntime.Trap DevRuntime.Response := do
  if ¬ (← Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.enqueueSchema header) then
    return Fvapi.Store.DevRuntime.invalid state "enqueue"
  let id := textAt header "ticket"
  if state.queue.contains id then throw .usage
  let _ ← Fvapi.Store.DevRuntime.commandParserBy (latestRowA3 (A3Overlay.ofRoot root))
    root.state state.staged (field header "command")
  if member header "cancelled" = some (.bool true) then
    return Fvapi.Store.DevRuntime.success state "enqueue"
      (.object [("state", .str "cancelled_before_accept")])
  let (load, retained) :=
    (Fvapi.Store.DevRuntime.certified config root state.staged state.queue header).getD
      ({}, config.limits.batchRetainedBytes + 1)
  let command := field header "command"
  let reply := DevReply.reservation command
  if 16777216 < reply then
    return Fvapi.Store.DevRuntime.failure state "enqueue" (.busy "driver_reply")
  match enqueueTicket config.limits state.queue { id, command, retained, reply, load } with
  | .error error => return Fvapi.Store.DevRuntime.failure state "enqueue" error
  | .ok queue => return ⟨{ state with queue }, .value (.object [
      ("op", .str "enqueue"), ("decision", .str "pending"), ("ticket", .str id)]) []⟩

/-- Behind the transport check (`validated_command`) the parse changed no answer. -/
theorem enqueue_parses (state : DevRuntime.State) (config : DevConfig.Config) (root : SealedRoot)
    (header : Value) {shape : Schema}
    (known : DevCommand.schema (textAt (field header "command") "type") = some shape)
    (carried : DevCommand.transportShape shape (field header "command") = true) :
    parsingEnqueue state config root header =
      Fvapi.Store.DevRuntime.enqueue state config root header := by
  obtain ⟨parsed, answered⟩ := parse_answers root.state state.staged (field header "command")
    (latestRowA3 (A3Overlay.ofRoot root)) known carried
  unfold parsingEnqueue Fvapi.Store.DevRuntime.enqueue
  rw [answered]
  rfl

/-- The transport check's first half: the frame's own shape, then each command's. -/
theorem validateTransport_loop (frame : DevProtocol.Frame) :
    ∃ rest : Schema → Except DevRuntime.Trap Schema,
      Fvapi.Store.DevRuntime.validateTransport frame = (do
        let some schema := Fvapi.Store.DevRuntime.inputSchema (textAt frame.header "op")
          | throw .usage
        if ¬ DevCommand.transportShape schema frame.header then throw .usage
        for command in (if textAt frame.header "op" = "batch" then
            arrayAt frame.header "commands"
          else if textAt frame.header "op" ∈ ["apply", "enqueue"] then
            [field frame.header "command"] else []) do
          let some schema := DevCommand.schema (textAt command "type") | throw .usage
          if ¬ DevCommand.transportShape schema command then throw .usage
        rest schema) :=
  ⟨_, rfl⟩

/-- What the driver knows of the command before it calls `enqueue`. -/
theorem validated_command {frame : DevProtocol.Frame} {schema : Schema}
    (ran : Fvapi.Store.DevRuntime.validateTransport frame = .ok schema)
    (named : textAt frame.header "op" = "enqueue") :
    ∃ shape, DevCommand.schema (textAt (field frame.header "command") "type") = some shape ∧
      DevCommand.transportShape shape (field frame.header "command") = true := by
  obtain ⟨rest, same⟩ := validateTransport_loop frame
  rw [same, named] at ran
  simp only [String.reduceEq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, or_true,
    List.forIn_cons, List.forIn_nil] at ran
  split at ran
  · split at ran
    · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ran
    · cases known : DevCommand.schema (textAt (field frame.header "command") "type") with
      | none =>
        simp [known, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ran
      | some shape =>
        by_cases carried : DevCommand.transportShape shape (field frame.header "command") = true
        · exact ⟨shape, rfl, carried⟩
        · simp [known, carried, Bind.bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw] at ran
  · simp [throw, throwThe, MonadExceptOf.throw] at ran

/-- What a certificate says: the frozen charge A over the staged data + the audits the commands
ahead name, and an envelope over every state they can leave that fits the active bound. -/
theorem certified_spec {config : DevConfig.Config} {root : SealedRoot} {staged : CandidateData}
    {queue : QueueState} {header : Value} {load : ActiveWork.Load} {retained : Nat}
    (found : Fvapi.Store.DevRuntime.certified config root staged queue header =
      some (load, retained)) :
    DevBudget.admissionBytesBy
        (DevBudget.admissionResidentBy (!queue.waiting.isEmpty) root.live.contains)
        (DevBudget.viewOver staged
          ((queue.waiting.map PendingTicket.command ++ [field header "command"]).filterMap
            DevCommand.ownAudit))
        ⟨header, []⟩ (field header "command") = some retained ∧
      ∃ bound, ActiveWork.envelope ⟨root, config.limits, staged.objectCount,
          some (queue.load, queue.waiting.length)⟩ load = some bound ∧
        bound ≤ config.limits.batchRetainedBytes := by
  unfold Fvapi.Store.DevRuntime.certified at found
  simp only [auditView_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at found
  obtain ⟨own, certificate, charged, charge, rfl, rfl⟩ := found
  refine ⟨N8Cut.admissionBytesCut_some charge, ?_⟩
  unfold ActiveWork.certify at certificate
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at certificate
  obtain ⟨analyzed, -, bound, priced, fits⟩ := certificate
  split at fits
  · rename_i within
    cases fits
    exact ⟨bound, priced, within⟩
  · cases fits

/-- An accepted ticket waits behind the others. -/
theorem enqueueTicket_next {limits : Limits} {queue next : QueueState} {ticket : PendingTicket}
    (ran : enqueueTicket limits queue ticket = .ok next) :
    next = { queue with waiting := queue.waiting ++ [ticket] } := by
  unfold enqueueTicket at ran
  exits
  all_goals first
    | (cases ran; rfl)
    | cases ran

/-- Without a certificate the ticket is charged past the bound, so `enqueueTicket` refuses it. -/
theorem ticket_certified {config : DevConfig.Config} {root : SealedRoot} {staged : CandidateData}
    {queue next : QueueState} {header : Value} {id : String} {command : Value} {reply : Nat}
    (accepted : enqueueTicket config.limits queue
      { id, command, reply
        retained := ((Fvapi.Store.DevRuntime.certified config root staged queue header).getD
          ({}, config.limits.batchRetainedBytes + 1)).2
        load := ((Fvapi.Store.DevRuntime.certified config root staged queue header).getD
          ({}, config.limits.batchRetainedBytes + 1)).1 } = .ok next) :
    ∃ load retained,
      Fvapi.Store.DevRuntime.certified config root staged queue header = some (load, retained) ∧
      retained ≤ config.limits.batchRetainedBytes ∧
      next = { queue with
        waiting := queue.waiting ++ [{ id, command, retained, reply, load }] } := by
  have within := CostRoots.enqueue_retained_le accepted
  have placed := enqueueTicket_next accepted
  cases found : Fvapi.Store.DevRuntime.certified config root staged queue header with
  | none =>
    rw [found] at within
    simp only [Option.getD_none] at within
    omega
  | some pair =>
    rw [found] at within placed
    exact ⟨pair.1, pair.2, rfl, within, placed⟩

/-- An accepted command waits with its certificate. -/
theorem enqueue_accepts {state : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Value} {response : DevRuntime.Response}
    (ran : Fvapi.Store.DevRuntime.enqueue state config root header = .ok response)
    (grown : response.state.queue ≠ state.queue) :
    ∃ load retained,
      Fvapi.Store.DevRuntime.certified config root state.staged state.queue header =
        some (load, retained) ∧
      retained ≤ config.limits.batchRetainedBytes ∧
      response.state.queue = { state.queue with waiting := state.queue.waiting ++ [
        { id := textAt header "ticket", command := field header "command", retained
          reply := DevReply.reservation (field header "command"), load }] } := by
  unfold Fvapi.Store.DevRuntime.enqueue at ran
  exits
  all_goals first
    | (cases ran; exact absurd rfl grown)
    | (cases ran; exact ticket_certified ‹_›)

end Enqueue

end FvapiProof.Store.ActiveSites

#print axioms FvapiProof.Store.ActiveSites.auditView_eq
#print axioms FvapiProof.Store.ActiveSites.decode_kept
#print axioms FvapiProof.Store.ActiveSites.drainSelection_spec
#print axioms FvapiProof.Store.ActiveSites.longest_max
#print axioms FvapiProof.Store.ActiveSites.evaluationStart_accepted
#print axioms FvapiProof.Store.ActiveSites.settleTickets_completed
#print axioms FvapiProof.Store.ActiveSites.afterReads_verdict
#print axioms FvapiProof.Store.ActiveSites.overBudget_spec
#print axioms FvapiProof.Store.ActiveSites.enqueue_parses
#print axioms FvapiProof.Store.ActiveSites.validated_command
#print axioms FvapiProof.Store.ActiveSites.certified_spec
#print axioms FvapiProof.Store.ActiveSites.enqueue_accepts
