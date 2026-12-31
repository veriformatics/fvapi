import FvapiProof.Check.Submits
import FvapiSelf.Check

/-! One check through everything that the world may answer (contract `docs/contracts/U10-check.md`
E2-E5; claims `Keeps` + `Answers`). -/
namespace FvapiProof.Check

open Fvapi.Check
open Fvapi.Json (Value)
open Fvapi.Serve (Outcome)
open Fvapi.Serve.Checking
open Fvapi.Store (SealedRoot)
open Fvapi.Store.Session (Source)
open FvapiSpec.Check
open FvapiSpec.StoreModel (toEntry toState)
open FvapiSpec.StoreReads (Ground Shown)
open FvapiSpec.Store (member textAt)

/-! ## A part of a check over a course -/

/-- What holds of the log + the value that it leaves. -/
def Leaves {α : Type} (act : StateM (List Event) α) (before : List Event)
    (Q : List Event → α → Prop) : Prop := Q (act.run before).2 (act.run before).1

variable {α β : Type} {before : List Event} {course : Course}

theorem leaves_pure {value : α} {Q : List Event → α → Prop} :
    Leaves (pure value) before Q ↔ Q before value := Iff.rfl

theorem leaves_bind {act : StateM (List Event) α} {next : α → StateM (List Event) β}
    {Q : List Event → β → Prop} : Leaves (act >>= next) before Q ↔
      Leaves act before fun log value => Leaves (next value) log Q := Iff.rfl

theorem leaves_still {Q : List Event → Bool → Prop} : Leaves (scripted course).still before Q ↔
    Q (before ++ [.still (course.still before)]) (course.still before) := Iff.rfl

theorem leaves_work {job : Job} {input : ByteArray} {Q : List Event → Done → Prop} :
    Leaves ((scripted course).work job input) before Q ↔
      Q (before ++ [.worked job input (course.work before job input)])
        (course.work before job input) := Iff.rfl

theorem leaves_tells {events : List (String × List (String × Value))}
    {Q : List Event → PUnit → Prop} (holds : Q before ⟨⟩) :
    Leaves (events.forM fun event => (scripted course).tell event.1 event.2) before Q := by
  induction events with
  | nil => exact holds
  | cons _ _ ih => exact leaves_bind.mpr ih

theorem leaves_look {f : SealedRoot → α}
    {Q : List Event → Except Fvapi.Store.RuntimeError α → Prop}
    (error : ∀ error, course.look before = .error error → Q before (.error error))
    (ok : ∀ root, course.look before = .ok root → Q (before ++ [.looked root]) (.ok (f root))) :
    Leaves ((scripted course).look f) before Q := by
  cases seen : course.look before with
  | error why =>
    have same : ((scripted course).look f).run before = (.error why, before) := by
      simp [scripted, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, seen]
    rw [Leaves, same]
    exact error why seen
  | ok root =>
    have same : ((scripted course).look f).run before = (.ok (f root), before ++ [.looked root]) :=
      by simp [scripted, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, seen, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
    rw [Leaves, same]
    exact ok root seen

/-! ## A command of its own -/

/-- What a check is told of a command that the store was given: it is kept; or it was refused
unread, for its basis; or, for all that is known, it is not kept. -/
def Word (event : Event) (answer : Option Fvapi.Store.Engine.Answer) (settled : Settled) : Prop :=
  settled = .done ∧ event.kept ∨ settled = .stale ∧ Stale answer ∨
    (∃ error unsure, settled = .failed (.failed error unsure)) ∧ ¬event.kept

/-- What a turn comes to: nothing was given, or this command. -/
inductive Turned (course : Course)
    (make : SealedRoot → Except Value (List Source × Value)) (before : List Event) :
    List Event → Settled → Prop
  | nothing {settled : Settled} :
      settled = .stale ∨ (∃ error unsure, settled = .failed (.failed error unsure)) →
      Turned course make before before settled
  | given {root : SealedRoot} {sources : List Source} {command : Value}
      {answer : Option Fvapi.Store.Engine.Answer} {settled : Settled} :
      course.turn before = .over root answer → make root = .ok (sources, command) →
      Word (.submitted root sources command answer) answer settled →
      Turned course make before (before ++ [.submitted root sources command answer]) settled

theorem settled_word (root : SealedRoot) (sources : List Source) (command : Value)
    (answer : Option Fvapi.Store.Engine.Answer) :
    Word (.submitted root sources command answer) answer (settledBy (.ok answer)) := by
  cases answer with
  | none => exact .inr (.inr ⟨⟨_, _, rfl⟩, id⟩)
  | some answer => cases answer with
    | cancelled => exact .inr (.inr ⟨⟨_, _, rfl⟩, id⟩)
    | refused error =>
      simp only [settledBy]
      split
      · rename_i is
        refine .inr (.inl ⟨rfl, ?_⟩)
        rw [Stale, FvapiProof.Store.Formats.text_equal]
        exact beq_iff_eq.mp is
      · exact .inr (.inr ⟨⟨_, _, rfl⟩, id⟩)
    | settled said generation =>
      simp only [settledBy, Word, Event.kept, ← FvapiProof.Store.Formats.member_equal]
      cases found : member said "error" with
      | none => exact .inl ⟨rfl, rfl⟩
      | some error => exact .inr (.inr ⟨⟨_, _, rfl⟩, nofun⟩)

theorem stale_unkept {root : SealedRoot} {sources : List Source} {command : Value}
    {answer : Option Fvapi.Store.Engine.Answer} (stale : Stale answer) :
    ¬(Event.submitted root sources command answer).kept := by
  cases answer with
  | none => exact stale.elim
  | some answer => cases answer with
    | refused _ => exact id
    | settled | cancelled => exact stale.elim

theorem leaves_record {charge : Nat} {make : SealedRoot → Except Value (List Source × Value)}
    {next : Settled → StateM (List Event) β} {Q : List Event → β → Prop}
    (rest : ∀ log settled, Turned course make before log settled → Leaves (next settled) log Q) :
    Leaves ((scripted course).record charge make >>= fun came => next (settledBy came)) before
      Q := by
  refine leaves_bind.mpr ?_
  cases turn : course.turn before with
  | never error =>
    cases error with
    | none =>
      have same : ((scripted course).record charge make).run before = (.ok none, before) := by
        simp [scripted, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
          pure, StateT.pure, turn]
      rw [Leaves, same]
      exact rest _ _ (.nothing (.inr ⟨_, _, rfl⟩))
    | some why =>
      have same : ((scripted course).record charge make).run before = (.error why, before) := by
        simp [scripted, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
          pure, StateT.pure, turn]
      rw [Leaves, same]
      exact rest _ _ (.nothing (.inr ⟨_, _, rfl⟩))
  | over root answer =>
    cases made : make root with
    | error why =>
      have same : ((scripted course).record charge make).run before =
          (.ok (some (.refused why)), before) := by
        simp [scripted, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
          pure, StateT.pure, turn, made]
      rw [Leaves, same]
      refine rest _ _ (.nothing ?_)
      simp only [settledBy]
      split
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    | ok given =>
      obtain ⟨sources, command⟩ := given
      have same : ((scripted course).record charge make).run before =
          (.ok answer, before ++ [.submitted root sources command answer]) := by
        simp [scripted, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
          pure, StateT.pure, turn, made, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet]
      rw [Leaves, same]
      exact rest _ _ (.given turn made (settled_word ..))

/-! ## What was given to the store -/

section

variable (hash : Fvapi.Store.Hash) (budget : Nat) (ask : Ask)

/-- Behind `start`: each command is one that the reviewed text allows; each was refused unread. -/
def Clean (start more : List Event) : Prop := ∀ before root sources command answer after,
  more = before ++ .submitted root sources command answer :: after →
    (∃ told, Submits hash budget ask (start ++ before) root sources command told) ∧ Stale answer

/-- How a check ends: without a command that the store has read, or with one, the last. -/
inductive Comes (start log : List Event) (outcome : Outcome) : Prop
  | failed {more : List Event} {error : Value} {unsure : Bool} : log = start ++ more →
      Clean hash budget ask start more → outcome = .failed error unsure → Comes start log outcome
  | given {more after : List Event} {root : SealedRoot} {sources : List Source} {command : Value}
      {answer : Option Fvapi.Store.Engine.Answer} {told : Nat × Value} :
      log = start ++ more ++ .submitted root sources command answer :: after →
      Clean hash budget ask start more →
      Submits hash budget ask (start ++ more) root sources command told →
      (∀ event ∈ after, ∃ yes, event = .still yes) →
      ((Event.submitted root sources command answer).kept ∧
          (outcome = .told told.1 told.2 ∨ ∃ error, outcome = .failed error true) ∨
        ¬(Event.submitted root sources command answer).kept ∧
          ∃ error unsure, outcome = .failed error unsure) →
      Comes start log outcome

variable {hash budget ask} {start more log : List Event} {outcome : Outcome}

theorem clean_none (none_ : ∀ event ∈ more, ∀ root sources command answer,
    event ≠ .submitted root sources command answer) : Clean hash budget ask start more := by
  rintro before root sources command answer after rfl
  exact absurd rfl (none_ _ (by simp) root sources command answer)

theorem Clean.append {last : List Event} (first : Clean hash budget ask start more)
    (second : Clean hash budget ask (start ++ more) last) :
    Clean hash budget ask start (more ++ last) := by
  intro before root sources command answer after whole
  rcases List.append_eq_append_iff.mp whole with ⟨rest, rfl, same⟩ | ⟨rest, rfl, same⟩
  · have := second rest root sources command answer after same
    rwa [List.append_assoc] at this
  · clear whole
    cases rest with
    | nil =>
      have := second [] root sources command answer after same.symm
      simpa using this
    | cons event rest =>
      cases same
      exact first before root sources command answer rest rfl

theorem Comes.behind (first : Clean hash budget ask start more)
    (comes : Comes hash budget ask (start ++ more) log outcome) :
    Comes hash budget ask start log outcome := by
  cases comes with
  | failed is second end_ =>
    exact .failed (by rw [is, List.append_assoc]) (first.append second) end_
  | given is second submits after end_ =>
    refine .given (by rw [is, List.append_assoc start]) (first.append second) ?_ after end_
    rwa [← List.append_assoc]

/-- A command that the text allows, + that was refused unread. -/
theorem clean_given {root : SealedRoot} {sources : List Source} {command : Value}
    {answer : Option Fvapi.Store.Engine.Answer} {told : Nat × Value}
    (submits : Submits hash budget ask start root sources command told) (stale : Stale answer) :
    Clean hash budget ask start [.submitted root sources command answer] := by
  intro before root' sources' command' answer' after is
  cases before with
  | nil =>
    cases is
    exact ⟨⟨told, by simpa using submits⟩, stale⟩
  | cons event before =>
    have := congrArg List.length is
    simp at this

/-- A command that is not kept ends the check. -/
theorem comes_unkept {root : SealedRoot} {sources : List Source} {command : Value}
    {answer : Option Fvapi.Store.Engine.Answer} {told : Nat × Value} {error : Value} {unsure : Bool}
    (submits : Submits hash budget ask start root sources command told)
    (not : ¬(Event.submitted root sources command answer).kept) :
    Comes hash budget ask start (start ++ [.submitted root sources command answer])
      (.failed error unsure) :=
  .given (more := []) (after := []) (by simp) (clean_none (by simp)) (by simpa using submits)
    (by simp) (.inr ⟨not, _, _, rfl⟩)

/-- One that is kept: he is told so, where there is time left. -/
theorem comes_told {root : SealedRoot} {sources : List Source} {command : Value}
    {answer : Option Fvapi.Store.Engine.Answer} {status : Nat} {value : Value}
    (submits : Submits hash budget ask start root sources command (status, value))
    (kept : (Event.submitted root sources command answer).kept) :
    Leaves (do
        if ← (scripted course).still then pure (Outcome.told status value)
        else pure (.failed (Fvapi.Store.DevRender.runtimeError (.busy "time")) true))
      (start ++ [.submitted root sources command answer]) (Comes hash budget ask start) := by
  refine leaves_bind.mpr (leaves_still.mpr ?_)
  generalize course.still (start ++ [.submitted root sources command answer]) = yes
  have own (outcome : Outcome) (is : outcome = .told status value ∨
      ∃ error, outcome = .failed error true) : Comes hash budget ask start
        (start ++ [.submitted root sources command answer] ++ [.still yes]) outcome :=
    .given (more := []) (after := [.still yes]) (by simp) (clean_none (by simp))
      (by simpa using submits) (by simp) (.inl ⟨kept, is⟩)
  split
  · exact own _ (.inl rfl)
  · exact own _ (.inr ⟨_, rfl⟩)

end

/-! ## What a worker brought -/

theorem made_not {done : Done} {outcome : Outcome} (is : madeBy done = .error outcome) :
    ∃ error unsure, outcome = .failed error unsure := by
  cases done with
  | none | lost =>
    cases is
    exact ⟨_, _, rfl⟩
  | ran ended line tried =>
    simp only [madeBy] at is
    split at is
    · cases is
      exact ⟨_, _, rfl⟩
    · cases is

theorem made_by {done : Done} {made : Made} (is : madeBy done = .ok made) :
    ∃ ended line tried, done = .ran ended line tried ∧ ended.why = none ∧
      Line made.verdict made.output line ∧ (text made.output).size ≤ 65536 ∧
        KnownBy tried made.known := by
  cases done with
  | none | lost => cases is
  | ran ended line tried =>
    simp only [madeBy] at is
    split at is
    · cases is
    · rename_i verdict output answer
      cases is
      rw [answered] at answer
      split at answer
      · cases answer
      · cases answer
      · rename_i why says
        split at answer
        · cases answer
        · rename_i small
          cases answer
          exact ⟨ended, line, tried, rfl, why, (taken_iff _ _ _).mp says,
            by rw [← text_is]; exact Nat.le_of_not_lt small, known_by tried⟩

/-! ## The whole check -/

/-- What a worker is asked for. -/
def jobOf (ask : Ask) (entry : FvapiSpec.Store.Entry) (budget : Nat) : Job where
  archive := textAt (FvapiSpec.Store.field entry.payload "archive") "sha256"
  checker := textAt (checker entry) "declaration"
  bytes := ask.input.size
  budget := budget

section

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String} {ask : Ask} {budget : Nat}

theorem leaves_behind {start more : List Event} {act : StateM (List Event) Outcome}
    (clean : Clean hash budget ask start more)
    (rest : Leaves act (start ++ more) (Comes hash budget ask (start ++ more))) :
    Leaves act (start ++ more) (Comes hash budget ask start) := Comes.behind clean rest

theorem comes_failed {start : List Event} {outcome : Outcome}
    (is : ∃ error unsure, outcome = .failed error unsure) :
    Comes hash budget ask start start outcome := by
  obtain ⟨error, unsure, rfl⟩ := is
  exact .failed (more := []) (by simp) (clean_none (by simp)) rfl

theorem check_comes (ground : Ground hash dir limits engine) (honest : course.Honest hash dir)
    (proper : Proper hash ask) (attempts : Nat) (start : List Event) :
    Leaves (check hash (scripted course) budget ask attempts) start
      (Comes hash budget ask start) := by
  induction attempts generalizing start with
  | zero => exact comes_failed ⟨_, _, rfl⟩
  | succ attempts ih =>
    rw [check]
    refine leaves_bind.mpr (leaves_still.mpr ?_)
    refine leaves_behind (clean_none (by simp)) ?_
    generalize start ++ [.still (course.still start)] = now
    split
    · refine leaves_bind.mpr (leaves_look (fun error _ => comes_failed ⟨_, _, rfl⟩)
        fun root seen => ?_)
      have shown := (honest now).1 root seen
      refine leaves_behind (clean_none (by simp)) ?_
      generalize now ++ [.looked root] = now
      cases found : first ask root with
      | inl given =>
        obtain ⟨why, charge⟩ := given
        refine leaves_record (next := fun settled => match settled with
          | .done => do
            if ← (scripted course).still then
              pure (.told (Fvapi.Serve.refusal .check why).1 (Fvapi.Serve.refusal .check why).2)
            else pure (.failed (Fvapi.Store.DevRender.runtimeError (.busy "time")) true)
          | .stale => check hash (scripted course) budget ask attempts
          | .failed outcome => pure outcome) fun log settled turned => ?_
        cases turned with
        | nothing open_ =>
          rcases open_ with rfl | ⟨error, unsure, rfl⟩
          · exact ih _
          · exact comes_failed ⟨_, _, rfl⟩
        | given turn made word =>
          have submits := refusing_submits ground proper ((honest _).2 _ _ turn) made budget now
          rcases word with ⟨rfl, kept⟩ | ⟨rfl, stale⟩ | ⟨⟨error, unsure, rfl⟩, not⟩
          · exact comes_told submits kept
          · exact leaves_behind (clean_given submits stale) (ih _)
          · exact comes_unkept submits not
      | inr given =>
        obtain ⟨entry, declaration⟩ := given
        have own : (Job.mk (Fvapi.Store.textAt (Fvapi.Store.field entry.payload "archive") "sha256")
            declaration ask.input.size budget) = jobOf ask (toEntry entry) budget := by
          have named : look root ask = .checker entry declaration := by
            rw [first] at found
            split at found
            · cases found
            · rename_i is
              cases found
              exact is
          rw [look_names named, jobOf, FvapiProof.Store.Formats.text_equal,
            FvapiProof.Store.Formats.field_equal]
          rfl
        dsimp only
        rw [own]
        refine leaves_bind.mpr (leaves_work.mpr ?_)
        refine leaves_behind (clean_none (by simp)) ?_
        generalize course.work now (jobOf ask (toEntry entry) budget) ask.input = done
        have worked : Event.worked (jobOf ask (toEntry entry) budget) ask.input done ∈
            now ++ [.worked (jobOf ask (toEntry entry) budget) ask.input done] :=
          List.mem_append_right _ (List.mem_singleton_self _)
        generalize now ++ [.worked (jobOf ask (toEntry entry) budget) ask.input done] = now
          at worked ⊢
        refine leaves_bind.mpr (leaves_tells ?_)
        split
        · rename_i bad
          exact comes_failed (made_not bad)
        · rename_i made is
          obtain ⟨ended, line, tried, rfl, brought⟩ := made_by is
          refine leaves_bind.mpr ?_
          rw [show ∀ Q, Leaves ((scripted course).note _) now Q ↔ Q now PUnit.unit from
            fun _ => Iff.rfl]
          refine leaves_bind.mpr (leaves_still.mpr ?_)
          refine leaves_behind (clean_none (by simp)) ?_
          have worked := List.mem_append_left [Event.still (course.still now)] worked
          generalize now ++ [.still (course.still now)] = now at worked ⊢
          split
          · refine leaves_bind.mpr (leaves_look (fun error _ => comes_failed ⟨_, _, rfl⟩)
              fun late seen' => ?_)
            have shown' := (honest now).1 late seen'
            refine leaves_behind (clean_none (by simp)) ?_
            have worked := List.mem_append_left [Event.looked late] worked
            have looked : Event.looked late ∈ now ++ [.looked late] :=
              List.mem_append_right _ (List.mem_singleton_self _)
            generalize now ++ [.looked late] = now at worked looked ⊢
            cases drawn : drafted hash ask entry made late with
            | error why => exact comes_failed ⟨_, _, rfl⟩
            | ok given =>
              obtain ⟨draft, charge⟩ := given
              refine leaves_record (next := fun settled => match settled with
                | .done => do
                  if ← (scripted course).still then
                    pure (.told 200 (Fvapi.Check.reply hash ask entry made))
                  else pure (.failed (Fvapi.Store.DevRender.runtimeError (.busy "time")) true)
                | .stale => pure (.failed (Fvapi.Store.DevRender.runtimeError (.busy "catalog"))
                    false)
                | .failed outcome => pure outcome) fun log settled turned => ?_
              cases turned with
              | nothing open_ =>
                rcases open_ with rfl | ⟨error, unsure, rfl⟩ <;> exact comes_failed ⟨_, _, rfl⟩
              | @given root sources command answer _ turn settles word =>
                have submits := settling_submits (budget := budget) ground proper
                  ((honest _).2 _ _ turn) shown' drawn settles
                  ⟨ended, line, tried, worked, brought⟩ looked
                rcases word with ⟨rfl, kept⟩ | ⟨rfl, stale⟩ | ⟨⟨error, unsure, rfl⟩, not⟩
                · exact comes_told submits kept
                · exact comes_unkept submits (stale_unkept stale)
                · exact comes_unkept submits not
          · exact comes_failed ⟨_, _, rfl⟩
    · exact comes_failed ⟨_, _, rfl⟩

end

theorem keeps : FvapiSelf.Check.Keeps := by
  intro hash dir limits engine course budget ask attempts outcome log ground honest proper ran
  have comes := check_comes (budget := budget) ground honest proper attempts []
  rw [Leaves, ran] at comes
  dsimp only at comes
  cases comes with
  | failed is clean end_ =>
    rw [List.nil_append] at is
    subst is
    refine ⟨fun before root sources command answer after same => ?_, .inr ⟨_, _, end_⟩⟩
    obtain ⟨⟨told, submits⟩, stale⟩ := clean before root sources command answer after same
    exact ⟨told, by simpa using submits, .inl stale, fun kept => absurd kept (stale_unkept stale)⟩
  | @given more after root sources command answer told is clean submits quiet end_ =>
    rw [List.nil_append] at is submits
    subst is
    have own : ∃ told, Submits hash budget ask more root sources command told ∧
        (Stale answer ∨ ∀ event ∈ after, ∃ yes, event = .still yes) ∧
        ((Event.submitted root sources command answer).kept →
          outcome = .told told.1 told.2 ∨ ∃ error, outcome = .failed error true) := by
      refine ⟨told, submits, .inr quiet, fun kept => ?_⟩
      rcases end_ with ⟨-, end_⟩ | ⟨not, -⟩
      · exact end_
      · exact absurd kept not
    refine ⟨fun before root' sources' command' answer' after' whole => ?_, ?_⟩
    · rcases List.append_eq_append_iff.mp whole with ⟨rest, rfl, same⟩ | ⟨rest, rfl, same⟩
      · clear whole
        cases rest with
        | nil =>
          cases same
          simpa using own
        | cons event rest =>
          cases same
          obtain ⟨_, bad⟩ := quiet (.submitted root' sources' command' answer') (by simp)
          cases bad
      · clear whole
        cases rest with
        | nil =>
          cases same
          simpa using own
        | cons event rest =>
          cases same
          obtain ⟨⟨told, submits⟩, stale⟩ := clean before root' sources' command' answer' rest rfl
          exact ⟨told, by simpa using submits, .inl stale,
            fun kept => absurd kept (stale_unkept stale)⟩
    · rcases end_ with ⟨kept, is | ⟨error, is⟩⟩ | ⟨-, error, unsure, is⟩
      · exact .inl ⟨_, _, is, _, List.mem_append_right _ (List.mem_cons_self ..), kept⟩
      · exact .inr ⟨_, _, is⟩
      · exact .inr ⟨_, _, is⟩

/-! ## It is answered -/

/-- What came with an answer can be made over every root that has the entry. -/
theorem receipt_there {limits : FvapiSpec.Store.Limits}
    {r : FvapiSpec.Store.RecordRef .generation} {hash : Fvapi.Store.Hash} {root : SealedRoot}
    (rep : FvapiSpec.Store.Representation (FvapiSpec.Store.Formats.Convert.hash hash) limits
      (toState root.state) (FvapiSpec.StoreModel.toAddress root.data.address)
      (FvapiSpec.Store.Formats.Convert.world root.data.world) r) {entry : Fvapi.Store.Entry}
    (inside : toEntry entry ∈ (toState root.state).entries) {command : Value} {more : List Value}
    (owes : (FvapiSpec.StoreServe.owedAudit command).isSome) :
    ∃ bytes, Fvapi.Lookup.receipt hash root entry command more = .ok bytes := by
  obtain ⟨-, -, -, admission, -, found, stored, -⟩ := Lookup.Record.entry_kept rep inside
  have named : FvapiSpec.StoreModel.toAddress root.data.address
      (.admission (FvapiSpec.StoreModel.toEntryId entry.identity)) =
        FvapiSpec.Store.Formats.Convert.record (root.data.address (.admission entry.identity)) := by
    show FvapiSpec.StoreModel.toAddress root.data.address
      (FvapiSpec.StoreModel.toLogicalRef (.admission entry.identity)) = _
    simp only [FvapiSpec.StoreModel.toAddress, FvapiSpec.StoreModel.logicalRefRoundTrip,
      FvapiProof.Store.Formats.model_record]
  have stored : FvapiSpec.Store.Stored _ _ (.record (FvapiSpec.StoreModel.toAddress
    root.data.address (.admission (FvapiSpec.StoreModel.toEntryId entry.identity)))) := stored
  rw [named] at stored
  obtain ⟨_, -, reads⟩ := FvapiProof.Store.Snapshot.recordSnapshotStored _ root.data
    (root.data.address (.admission entry.identity)) stored
  rw [FvapiProof.Store.Formats.hash_roundtrip_prod] at reads
  obtain ⟨audit, is⟩ := Option.isSome_iff_exists.mp owes
  rw [FvapiProof.Store.ServeForm.audit_owed] at is
  obtain ⟨own, audits, -⟩ := Option.map_eq_some_iff.mp is
  unfold Fvapi.Lookup.receipt
  rw [audits]
  dsimp only
  exact ⟨_, by
    change (Fvapi.Store.recordSnapshot root.data _ hash >>= _) = _
    rw [reads]
    rfl⟩

/-- A turn that keeps what is made for its root. -/
theorem leaves_kept {charge : Nat} {make : SealedRoot → Except Value (List Source × Value)}
    {next : Settled → StateM (List Event) β} {Q : List Event → β → Prop} {root : SealedRoot}
    {said : Value} {generation : Nat} {sources : List Source} {command : Value}
    (turn : course.turn before = .over root (some (.settled said generation)))
    (made : make root = .ok (sources, command)) (fine : member said "error" = none)
    (rest : ∀ log, Leaves (next .done) log Q) :
    Leaves ((scripted course).record charge make >>= fun came => next (settledBy came)) before
      Q := by
  refine leaves_bind.mpr ?_
  have same : ((scripted course).record charge make).run before =
      (.ok (some (.settled said generation)),
        before ++ [.submitted root sources command (some (.settled said generation))]) := by
    simp [scripted, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, turn, made, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rw [Leaves, same]
  have done : settledBy (.ok (some (.settled said generation))) = .done := by
    simp only [settledBy, ← FvapiProof.Store.Formats.member_equal, fine]
  dsimp only
  rw [done]
  exact rest _

theorem draft_there {limits : FvapiSpec.Store.Limits}
    {r : FvapiSpec.Store.RecordRef .generation} {hash : Fvapi.Store.Hash} {root : SealedRoot}
    (rep : FvapiSpec.Store.Representation (FvapiSpec.Store.Formats.Convert.hash hash) limits
      (toState root.state) (FvapiSpec.StoreModel.toAddress root.data.address)
      (FvapiSpec.Store.Formats.Convert.world root.data.world) r) {entry : Fvapi.Store.Entry}
    (inside : toEntry entry ∈ (toState root.state).entries) {ask : Ask} (made : Made) :
    ∃ draft, Fvapi.Check.draft hash root ask entry made = .ok draft := by
  obtain ⟨receipt, wrote⟩ := receipt_there rep inside
    (command := .object (heard hash ask (toEntry entry) made))
    (more := (certificate made.known).map (FvapiSpec.Serve.blob hash))
    (by rw [owed_is heard_says]; rfl)
  rw [draft_eq, wrote]
  exact ⟨_, rfl⟩

theorem made_there {ended : Ended} {line : ByteArray} {tried : Option Tried}
    {verdict : FvapiKit.Verdict} {output : Value} (why : ended.why = none)
    (says : Line verdict output line) (small : (text output).size ≤ 65536) :
    madeBy (.ran ended line tried) = .ok ⟨verdict, output, knownBy tried⟩ := by
  have answer : answered ended line = .ok (verdict, output) := by
    rw [answered, why, (taken_iff _ _ _).mpr says]
    dsimp only
    rw [text_is]
    exact ite_eq_right (Nat.not_lt.mpr small)
  simp only [madeBy, answer]

theorem stale_tag : Fvapi.Store.textAt stale "tag" = "stale_basis" := by
  have same : ∀ value : Value, member value "tag" = value.get? "tag" :=
    fun value => by cases value <;> rfl
  rw [← FvapiProof.Store.Formats.text_equal, textAt, same, stale, FvapiProof.Bundle.get_object]
  rfl

/-- A turn over a root that has no place any more for what was to be made. -/
theorem leaves_stale {charge : Nat} {make : SealedRoot → Except Value (List Source × Value)}
    {next : Settled → StateM (List Event) β} {Q : List Event → β → Prop} {root : SealedRoot}
    {answer : Option Fvapi.Store.Engine.Answer} (turn : course.turn before = .over root answer)
    (made : make root = .error stale) (rest : Leaves (next .stale) before Q) :
    Leaves ((scripted course).record charge make >>= fun came => next (settledBy came)) before
      Q := by
  refine leaves_bind.mpr ?_
  have same : ((scripted course).record charge make).run before =
      (.ok (some (.refused stale)), before) := by
    simp [scripted, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, turn, made]
  rw [Leaves, same]
  have again : settledBy (.ok (some (.refused stale))) = .stale :=
    ite_eq_left (beq_iff_eq.mpr stale_tag)
  dsimp only
  rw [again]
  exact rest

theorem seen_looked (log : List Event) (root : SealedRoot) :
    seen (log ++ [.looked root]) = seen log ++ [root] := by
  rw [seen, List.filterMap_append]
  rfl

theorem seen_still (log : List Event) (yes : Bool) : seen (log ++ [.still yes]) = seen log := by
  rw [seen, List.filterMap_append]
  exact List.append_nil _

section

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String} {ask : Ask} {budget calm : Nat}

theorem passed_nil : Passed hash dir ask calm [] := fun before root after bad =>
  absurd bad (by simp)

/-- What is no look leaves the past as it was. -/
theorem passed_other {log : List Event} {event : Event} (past : Passed hash dir ask calm log)
    (other : ∀ root, event ≠ .looked root) : Passed hash dir ask calm (log ++ [event]) := by
  intro before root after same
  rcases List.eq_nil_or_concat after with rfl | ⟨init, last, rfl⟩
  · exact absurd (List.cons.inj (List.append_inj' same rfl).2).1 (other root)
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at same
    exact past before root init (List.append_inj' same rfl).1

theorem passed_looked {log : List Event} {root : SealedRoot} (past : Passed hash dir ask calm log)
    (shown : Shown hash dir root) (behind : Later ask calm log root) :
    Passed hash dir ask calm (log ++ [.looked root]) := by
  intro before other after same
  rcases List.eq_nil_or_concat after with rfl | ⟨init, last, rfl⟩
  · obtain ⟨rfl, is⟩ := List.append_inj' same rfl
    cases is
    exact ⟨shown, behind⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at same
    exact past before other init (List.append_inj' same rfl).1

/-- One attempt: he is told, or a refusal has passed away since; then no more than `calm` looks were
taken. -/
theorem answer_step (ground : Ground hash dir limits engine)
    (good : course.Good hash dir ask calm) {attempts : Nat} {start : List Event}
    (past : Passed hash dir ask calm start)
    (again : ∀ log, Passed hash dir ask calm log →
      (seen log).length = (seen start).length + 1 → (seen log).length ≤ calm →
      Leaves (check hash (scripted course) budget ask attempts) log
        fun _ outcome => ∃ status value, outcome = .told status value) :
    Leaves (check hash (scripted course) budget ask (attempts + 1)) start
      fun _ outcome => ∃ status value, outcome = .told status value := by
  rw [check]
  refine leaves_bind.mpr (leaves_still.mpr ?_)
  rw [good.still, ite_eq_left rfl]
  replace past := passed_other (event := .still true) past fun _ bad => by cases bad
  refine leaves_bind.mpr (leaves_look (fun _ bad => ?_) fun root looked => ?_)
  · obtain ⟨_, is, -⟩ := good.look _ past
    rw [is] at bad
    cases bad
  obtain ⟨other, is, shown, behind⟩ := good.look _ past
  obtain rfl : root = other := Except.ok.inj (looked.symm.trans is)
  replace past := passed_looked past shown behind
  have meets := shown_meets (ask := ask) ground shown
  have count : (seen (start ++ [.still true] ++ [.looked root])).length =
      (seen start).length + 1 := by
    rw [seen_looked, seen_still, List.length_append]
    rfl
  have last : (seen (start ++ [.still true] ++ [.looked root])).getLast? = some root := by
    rw [seen_looked, List.getLast?_concat]
  have among : root ∈ seen (start ++ [.still true] ++ [.looked root]) := by
    rw [seen_looked]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  generalize start ++ [.still true] ++ [.looked root] = now at past count last among ⊢
  cases found : look root ask with
  | refused why =>
    obtain ⟨charge, is⟩ : ∃ charge, first ask root = .inl (why, charge) :=
      ⟨_, by rw [first, found]⟩
    rw [is]
    obtain ⟨later, said, generation, turn, fine, shown', behind⟩ := good.turn now past
    by_cases same : look later ask = .refused why
    · refine leaves_kept (next := fun settled => match settled with
        | .done => do
          if ← (scripted course).still then
            pure (.told (Fvapi.Serve.refusal .check why).1 (Fvapi.Serve.refusal .check why).2)
          else pure (.failed (Fvapi.Store.DevRender.runtimeError (.busy "time")) true)
        | .stale => check hash (scripted course) budget ask attempts
        | .failed outcome => pure outcome) turn
        (show refusing ask why later = .ok (ask.sources,
            Fvapi.Check.refusal ask why later.state) by
          rw [refusing, same]
          exact ite_eq_left rfl) fine fun log => ?_
      refine leaves_bind.mpr (leaves_still.mpr ?_)
      rw [good.still, ite_eq_left rfl]
      exact ⟨_, _, rfl⟩
    · refine leaves_stale (next := fun settled => match settled with
        | .done => do
          if ← (scripted course).still then
            pure (.told (Fvapi.Serve.refusal .check why).1 (Fvapi.Serve.refusal .check why).2)
          else pure (.failed (Fvapi.Store.DevRender.runtimeError (.busy "time")) true)
        | .stale => check hash (scripted course) budget ask attempts
        | .failed outcome => pure outcome) turn
        (show refusing ask why later = .error stale by
          rw [refusing]
          split
          · rename_i other is
            exact ite_eq_right fun bad => same (by rw [is, bad])
          · rfl)
        (again _ past count (Nat.le_of_not_lt fun more => same ?_))
      have stood := FvapiProof.Store.ReadRoot.stood ground shown
      have stood' := FvapiProof.Store.ReadRoot.stood ground shown'
      rw [look_alike stood'.installed.toRootInv
        (FvapiProof.Store.ReadRoot.represented stood' ground.limits).2.1.1
        stood.installed.toRootInv (FvapiProof.Store.ReadRoot.represented stood ground.limits).2.1.1
        (behind.2 root more last), found]
  | checker entry declaration =>
    have is : first ask root = .inr (entry, declaration) := by rw [first, found]
    rw [is]
    rw [found] at meets
    have inside : toEntry entry ∈ (toState root.state).entries := by
      cases meets with
      | found inside _ _ _ _ => exact inside
    have stays {log : List Event} {other : SealedRoot} (among : root ∈ seen log)
        (behind : Later ask calm log other) (shown' : Shown hash dir other) :
        toEntry entry ∈ (toState other.state).entries ∧ stands ask entry other = true := by
      have stood := FvapiProof.Store.ReadRoot.stood ground shown'
      have there := behind.1 root among _ inside
      exact ⟨there, stands_iff.mpr (look_there stood.installed.toRootInv
        (FvapiProof.Store.ReadRoot.represented stood ground.limits).2.1.1 meets there)⟩
    dsimp only
    refine leaves_bind.mpr (leaves_work.mpr ?_)
    obtain ⟨ended, line, tried, verdict, output, ran, why, says, small⟩ := good.work now
      ⟨Fvapi.Store.textAt (Fvapi.Store.field entry.payload "archive") "sha256", declaration,
        ask.input.size, budget⟩ ask.input
    rw [ran]
    have among : root ∈ seen (now ++ [.worked ⟨Fvapi.Store.textAt (Fvapi.Store.field entry.payload
        "archive") "sha256", declaration, ask.input.size, budget⟩ ask.input
          (.ran ended line tried)]) := by
      rw [seen, List.filterMap_append]
      exact List.mem_append_left _ among
    replace past := passed_other (event := .worked ⟨Fvapi.Store.textAt (Fvapi.Store.field
      entry.payload "archive") "sha256", declaration, ask.input.size, budget⟩ ask.input
        (.ran ended line tried)) past fun _ bad => by cases bad
    generalize now ++ [.worked ⟨Fvapi.Store.textAt (Fvapi.Store.field entry.payload "archive")
      "sha256", declaration, ask.input.size, budget⟩ ask.input (.ran ended line tried)] = now
      at past among ⊢
    refine leaves_bind.mpr (leaves_tells ?_)
    rw [made_there why says small]
    dsimp only
    refine leaves_bind.mpr ?_
    rw [show ∀ Q, Leaves ((scripted course).note _) now Q ↔ Q now PUnit.unit from
      fun _ => Iff.rfl]
    refine leaves_bind.mpr (leaves_still.mpr ?_)
    rw [good.still, ite_eq_left rfl]
    have among : root ∈ seen (now ++ [.still true]) := by rwa [seen_still]
    replace past := passed_other (event := .still true) past fun _ bad => by cases bad
    generalize now ++ [.still true] = now at past among ⊢
    obtain ⟨second, looks, shown', behind⟩ := good.look now past
    refine leaves_bind.mpr (leaves_look (fun _ bad => ?_) fun other seen_ => ?_)
    · rw [looks] at bad
      cases bad
    cases looks.symm.trans seen_
    obtain ⟨there, has⟩ := stays among behind shown'
    have among : root ∈ seen (now ++ [.looked second]) := by
      rw [seen_looked]
      exact List.mem_append_left _ among
    replace past := passed_looked past shown' behind
    generalize now ++ [.looked second] = now at past among ⊢
    obtain ⟨draft, drawn⟩ := draft_there (FvapiProof.Store.ReadRoot.represented
      (FvapiProof.Store.ReadRoot.stood ground shown') ground.limits) there (ask := ask)
      ⟨verdict, output, knownBy tried⟩
    obtain ⟨charge, drawn⟩ : ∃ charge, drafted hash ask entry ⟨verdict, output, knownBy tried⟩
        second = .ok (draft, charge) := by
      rw [drafted, has, drawn]
      exact ⟨_, rfl⟩
    rw [drawn]
    obtain ⟨later, said, generation, turn, fine, shown', behind⟩ := good.turn now past
    obtain ⟨-, has⟩ := stays among behind shown'
    refine leaves_kept (next := fun settled => match settled with
      | .done => do
        if ← (scripted course).still then
          pure (.told 200 (Fvapi.Check.reply hash ask entry ⟨verdict, output, knownBy tried⟩))
        else pure (.failed (Fvapi.Store.DevRender.runtimeError (.busy "time")) true)
      | .stale => pure (.failed (Fvapi.Store.DevRender.runtimeError (.busy "catalog")) false)
      | .failed outcome => pure outcome) turn
      (show settling ask entry draft later = .ok (draft.sources, draft.over later.state) by
        rw [settling, has]
        exact ite_eq_left rfl) fine fun log => ?_
    refine leaves_bind.mpr (leaves_still.mpr ?_)
    rw [good.still, ite_eq_left rfl]
    exact ⟨_, _, rfl⟩

end

/-! ## A course that goes well -/

theorem seen_split {log : List Event} {last : SealedRoot} (is : (seen log).getLast? = some last) :
    ∃ before after, log = before ++ .looked last :: after ∧ seen log = seen before ++ [last] := by
  obtain ⟨init, all⟩ := List.getLast?_eq_some_iff.mp is
  obtain ⟨first, rest, rfl, before, there⟩ := List.filterMap_eq_append_iff.mp all
  obtain ⟨more, event, after, rfl, none_, some_, -⟩ := List.filterMap_eq_cons_iff.mp there
  cases event with
  | looked root =>
    cases some_
    refine ⟨first ++ more, after, by simp, ?_⟩
    rw [all, seen, List.filterMap_append, before, List.filterMap_eq_nil_iff.mpr none_,
      List.append_nil]
  | still | worked | submitted => cases some_

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {ask : Ask} {calm : Nat}

/-- The root that was looked at last goes on; before any look this one does. -/
theorem last_goes {log : List Event} {root : SealedRoot} (past : Passed hash dir ask calm log)
    (shown : Shown hash dir root) : Shown hash dir ((seen log).getLast?.getD root) ∧
      Later ask calm log ((seen log).getLast?.getD root) := by
  cases is : (seen log).getLast? with
  | none =>
    refine ⟨shown, fun before inside => ?_, fun last _ there => ?_⟩
    · rw [List.getLast?_eq_none_iff.mp is] at inside
      cases inside
    · rw [is] at there
      cases there
  | some last =>
    obtain ⟨before, after, split_, all⟩ := seen_split is
    obtain ⟨shown', behind⟩ := past before last after split_
    refine ⟨shown', fun one inside entry there => ?_, fun other _ there entry _ => ?_⟩
    · rw [all] at inside
      rcases List.mem_append.mp inside with inside | inside
      · exact behind.1 one inside entry there
      · cases List.mem_singleton.mp inside
        exact there
    · rw [is] at there
      cases there
      exact Iff.rfl

/-- The line of a program that says yes + nothing more. -/
def plainLine : ByteArray :=
  ⟨(FvapiSpec.Json.canonical (said .null .accept) ++ [0x0A]).toArray⟩

theorem plain_line : Line .accept .null plainLine :=
  ⟨by rw [FvapiSpec.Json.Valid]; decide, by simp [plainLine]⟩

open Classical in
/-- Nothing changes in the store, whoever asks; every program says yes. -/
noncomputable def steady (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (ask : Ask)
    (calm : Nat) (root : SealedRoot) : Course :=
  let now := fun log : List Event =>
    if Passed hash dir ask calm log then (seen log).getLast?.getD root else root
  { still := fun _ => true
    look := fun log => .ok (now log)
    work := fun _ _ _ => .ran ⟨none, plainLine.size, 0⟩ plainLine none
    turn := fun log => .over (now log) (some (.settled (.obj []) 0)) }

open Classical in
theorem steady_good {root : SealedRoot} (shown : Shown hash dir root) :
    (steady hash dir ask calm root).Honest hash dir ∧
      (steady hash dir ask calm root).Good hash dir ask calm ∧
        (steady hash dir ask calm root).look [] = .ok root := by
  have now (log : List Event) : Shown hash dir (if Passed hash dir ask calm log then
      (seen log).getLast?.getD root else root) := by
    split
    · rename_i past
      exact (last_goes past shown).1
    · exact shown
  refine ⟨fun log => ⟨fun other is => ?_, fun other answer is => ?_⟩, {
    still := fun _ => rfl
    look := fun log past => ⟨_, rfl, now log, ?_⟩
    turn := fun log past => ⟨_, _, _, rfl, rfl, now log, ?_⟩
    work := fun _ _ _ => ⟨_, _, _, .accept, .null, rfl, rfl, plain_line, ?_⟩ }, ?_⟩
  · cases is
    exact now log
  · cases is
    exact now log
  · dsimp only
    rw [ite_eq_left past]
    exact (last_goes past shown).2
  · dsimp only
    rw [ite_eq_left past]
    exact (last_goes past shown).2
  · decide
  · simp [steady, seen]

theorem answers : FvapiSelf.Check.Answers := by
  refine ⟨?_, fun hash dir ask calm root shown => ⟨_, steady_good shown⟩⟩
  intro hash dir limits engine budget ask attempts calm ground _ enough course good
  suffices ends : ∀ attempts start, Passed hash dir ask calm start →
      calm < (seen start).length + attempts + 1 →
      Leaves (check hash (scripted course) budget ask (attempts + 1)) start
        fun _ outcome => ∃ status value, outcome = .told status value by
    obtain ⟨attempts, rfl⟩ : ∃ n, attempts = n + 1 := ⟨attempts - 1, by omega⟩
    obtain ⟨status, value, is⟩ := ends attempts [] passed_nil (by simpa [seen] using enough)
    exact ⟨status, value, _, Prod.ext is rfl⟩
  intro attempts
  induction attempts with
  | zero =>
    exact fun start past few => answer_step ground good past fun log _ count most => by omega
  | succ attempts ih =>
    exact fun start past few => answer_step ground good past fun log past count most =>
      ih log past (by omega)

end FvapiProof.Check
