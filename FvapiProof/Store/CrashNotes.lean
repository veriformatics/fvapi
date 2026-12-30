import FvapiProof.Store.CrashDoors
import FvapiProof.Store.CrashDrains

/-! U4B, B5: what the record + the disk say of one another around a call (contract
`docs/contracts/U4B-native.md` § 4, O3, O4): what a run's notes make of the record, + that whatever
a power loss leaves behind the call is a store that this record allows. -/
namespace FvapiProof.Store.CrashNotes

open Fvapi.Store Fvapi.Store.DevRuntime
open FvapiSpec.Store (Acknowledgments AllowedRecoveredState HistoryPrefix)
open FvapiSpec.StoreNative (Kernel Call Reply adoptedAt begun durable acknowledged after changes
  selects)
open FvapiSpec.StoreModel (toState toBytes)
open FvapiSpec.Store.Formats
open FvapiSpec.StoreHistory (Run anchored)
open FvapiProof.Store.WriterInstalled (Installed)
open FvapiProof.Store.NativeKernel (Whole)
open FvapiProof.Store.CrashClosure (closureOf)
open FvapiProof.Store.G4Step (DataGrows)
open FvapiProof.Store.CrashStands FvapiProof.Store.CrashStill FvapiProof.Store.CrashUnborn
  FvapiProof.Store.CrashShape FvapiProof.Store.CrashTurn FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashRecord FvapiProof.Store.CrashWorld FvapiProof.Store.CrashInit
  FvapiProof.Store.CrashPublication

variable {hash : Hash} {record : Acknowledgments} {name : String} {met : Prop} {p : Disk}

/-- Two roots of one store under the same CURRENT have done as many operations. -/
theorem current_once {before next : SealedRoot} (one : Installed hash before)
    (two : Installed hash next) (grows : DataGrows before.data next.data)
    (same : before.current = next.current) :
    before.state.counters.operation = next.state.counters.operation := by
  obtain ⟨value, encoding, selects, _⟩ := one.control
  obtain ⟨value', encoding', selects', _⟩ := two.control
  rw [same] at encoding
  have values : value = value' := by
    have first := (FvapiProof.Store.Formats.current_decoded encoding).1
    rw [(FvapiProof.Store.Formats.current_decoded encoding').1] at first
    exact (Except.ok.inj first).symm
  subst values
  obtain ⟨kind, g, found, names⟩ := one.recorded.selected
  obtain ⟨kind', g', found', names'⟩ := two.recorded.selected
  have erased := FvapiProof.Store.StartupViews.ref_value_injective (selects.symm.trans selects')
  rw [FvapiProof.Store.WriterRepresent.generationRef_erase kind,
    FvapiProof.Store.WriterRepresent.generationRef_erase kind'] at erased
  have reference : before.reference = next.reference := by
    simpa only [FvapiProof.Store.Formats.record_roundtrip_prod] using
      congrArg Convert.recordBack erased
  have kept := FvapiProof.Store.F2Seal.keeps_records grows.1 found
  rw [reference, found'] at kept
  cases kept
  exact names.operation.symm.trans names'.operation

section Records

/-- A disk that fits a record fits one that allows as much. -/
theorem shape_record {law : FvapiSpec.Store.Hash} {record' : Acknowledgments}
    (same : record'.initialized = record.initialized)
    (wider : ∀ state, AllowedRecoveredState record state → AllowedRecoveredState record' state)
    (shape : Shape law record name met p) : Shape law record' name met p := by
  have fit : ∀ {c : Choice}, Fit law record c → Fit law record' c := fun fit =>
    ⟨fit.sound, let ⟨state, allowed, means⟩ := fit.means; ⟨state, wider state allowed, means⟩⟩
  cases shape with
  | unborn fresh unborn => exact .unborn (same.trans fresh) unborn
  | young fresh sound named c young => exact .young (same.trans fresh) sound named (fit c) young
  | stands sound named each stands =>
    exact .stands sound named (fun c inside => fit (each c inside)) stands
  | foreign fresh there still leads => exact .foreign (same.trans fresh) there still leads

/-- What readers see is safe: it was told last. -/
theorem allowed_shown {shown state : FvapiSpec.Store.State}
    (last : record.acknowledged.getLast? = some shown)
    (allowed : AllowedRecoveredState record state) :
    AllowedRecoveredState { record with lastDurableBarrier := some shown } state := by
  refine ⟨allowed.1, allowed.2.1, fun safe is => ?_⟩
  cases is
  have more := allowed.2.1 shown (List.mem_of_getLast? last)
  exact ⟨more.2.1, more⟩

/-- A process that has the store in hand told what it found, whether or not one before had. -/
theorem adopted_known {state : FvapiSpec.Store.State}
    (fresh : record.initialized = false → record.acknowledged = [])
    (allowed : record.initialized = true → AllowedRecoveredState record state) :
    Follows (adoptedAt record state) state := by
  cases known : record.initialized with
  | true => exact adopted_follows (allowed known)
  | false =>
    have none' := fresh known
    refine ⟨rfl, ?_, fun earlier inside => ?_, fun earlier is => ?_⟩
    · simp only [adoptedAt, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    · simp only [adoptedAt, none', List.nil_append, List.mem_singleton] at inside
      exact inside ▸ prefix_refl _
    · cases is
      exact prefix_refl _

end Records

section Notes

variable {run : Run} {call : Call} {disk : Disk} {state : FvapiSpec.Store.State}
  {sealed : SealedRoot}

/-- The record of a run: as it was, or, from the call on that gives a file the name CURRENT, with
the state that it selects on its way. -/
inductive Noted (before : Acknowledgments) (next : Option FvapiSpec.Store.State) (picked : Bool)
    (record : Acknowledgments) : Prop
  | as : picked = false → record = before → Noted before next picked record
  | begun {state : FvapiSpec.Store.State} : picked = true → next = some state →
      record = begun before state → Noted before next picked record
  | durable {state : FvapiSpec.Store.State} : picked = true → next = some state →
      record = durable (begun before state) → Noted before next picked record

/-- No such call yet: the record stays. -/
theorem notes_out (out : selects call = false)
    (none' : (run.heard.any fun call => selects call.1) = false) :
    run.notes call disk record = record := by
  unfold Run.notes
  rw [out, none']
  split <;> rfl

theorem notes_silent (silent : run.leaves = none) : run.notes call disk record = record := by
  unfold Run.notes
  rw [silent]

theorem notes_in (leaves : run.leaves = some state) (target : run.target = some sealed)
    (here : selects call = true ∨ (run.heard.any fun call => selects call.1) = true) :
    run.notes call disk record =
      if record.initialized && anchored disk sealed.current then durable (begun record state)
      else begun record state := by
  unfold Run.notes
  rw [leaves, target]
  have : (selects call || run.heard.any fun call => selects call.1) = true :=
    (Bool.or_eq_true _ _).mpr here
  simp only [this, ↓reduceIte]
  rfl

/-- What the notes of a call make of a run's record. -/
theorem noted_step {before : Acknowledgments} {next next' : Option FvapiSpec.Store.State}
    (noted : Noted before next (run.heard.any fun call => selects call.1) record)
    (same : next ≠ none → next' = next)
    (here : (selects call || run.heard.any fun call => selects call.1) = true → ∃ state sealed,
      next = some state ∧ run.leaves = some state ∧ run.target = some sealed) :
    Noted before next' (selects call || run.heard.any fun call => selects call.1)
      (run.notes call disk record) := by
  cases picked : (selects call || run.heard.any fun call => selects call.1) with
  | false =>
    obtain ⟨out, none'⟩ := (Bool.or_eq_false_iff ..).mp picked
    rw [notes_out out none']
    cases noted with
    | as _ is => exact .as rfl is
    | begun some' => rw [none'] at some'; cases some'
    | durable some' => rw [none'] at some'; cases some'
  | true =>
    obtain ⟨state, sealed, nextIs, leaves, target⟩ := here picked
    have nextIs' : next' = some state := (same (by rw [nextIs]; exact Option.some_ne_none _)).trans
      nextIs
    rw [notes_in leaves target ((Bool.or_eq_true _ _).mp picked)]
    have ends : ∀ {r : Acknowledgments}, begun r state = begun before state ∨
        begun r state = durable (begun before state) → ∀ b : Bool, Noted before next' true
          (if b then durable (begun r state) else begun r state) := by
      intro r is b
      cases b <;> rcases is with is | is <;> simp only [is, Bool.false_eq_true, ↓reduceIte]
      · exact .begun rfl nextIs' rfl
      · exact .durable rfl nextIs' rfl
      · exact .durable rfl nextIs' rfl
      · exact .durable rfl nextIs' durable_again
    refine ends ?_ _
    cases noted with
    | as _ is => subst is; exact .inl rfl
    | begun _ nextIs'' is =>
      rw [nextIs] at nextIs''
      cases nextIs''
      subst is
      exact .inl begun_again
    | durable _ nextIs'' is =>
      rw [nextIs] at nextIs''
      cases nextIs''
      subst is
      exact .inr begun_durable

theorem notes_fresh (fresh : record.initialized = false →
      record.acknowledged = [] ∧ record.lastDurableBarrier = none)
    (first : (run.notes call disk record).initialized = false) :
    (run.notes call disk record).acknowledged = [] ∧
      (run.notes call disk record).lastDurableBarrier = none := by
  cases picked : (selects call || run.heard.any fun call => selects call.1) with
  | false =>
    obtain ⟨out, none'⟩ := (Bool.or_eq_false_iff ..).mp picked
    rw [notes_out out none'] at first ⊢
    exact fresh first
  | true =>
    cases leaves : run.leaves with
    | none => rw [notes_silent leaves] at first ⊢; exact fresh first
    | some state =>
      cases target : run.target with
      | none =>
        have : run.notes call disk record = record := by
          unfold Run.notes
          rw [leaves, target]
        rw [this] at first ⊢
        exact fresh first
      | some sealed =>
        rw [notes_in leaves target ((Bool.or_eq_true _ _).mp picked)] at first ⊢
        cases known : record.initialized with
        | true =>
          split at first
          · exact absurd (known.symm.trans first) (by decide)
          · exact absurd (known.symm.trans first) (by decide)
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact fresh known

end Notes

section Shapes

variable {kernel k : Kernel} {call : Call} {answer : Reply}

/-- Once the store has answered, whatever a run may ask for but CURRENT leaves it as the record
says. -/
theorem fine_shape {law : FvapiSpec.Store.Hash} {ask : Kernel → Call → Prop}
    (known : record.initialized = true) (whole : Whole k.disk k.next) (fine : Fine ask name k call)
    (inside : kernel ∈ after k call answer) (shape : Shape law record name met k.disk) :
    Shape law record name met kernel.disk := by
  rcases fine.careful with careful | ⟨directory, is, beside⟩
  · exact known_shape known whole careful inside shape
  · refine barred_shape whole ?_ (.inr ⟨directory, is, beside⟩) inside shape
    cases shape with
    | stands sound named _ stands =>
      rw [stands.frame.parent, ← named, stands.frame.named]
      rfl
    | unborn fresh => rw [known] at fresh; cases fresh
    | young fresh => rw [known] at fresh; cases fresh
    | foreign fresh => rw [known] at fresh; cases fresh

/-- What CURRENT's replacement may leave on the disk, as the notes have it. -/
theorem publishing_shape {before sealed : SealedRoot} {s : Site} {inode : Nat} (sound : s.Sound)
    (called : s.name = name) (one : Installed hash before) (two : Installed hash sealed)
    (grows : DataGrows before.data sealed.data)
    (other : before.state.counters.operation ≠ sealed.state.counters.operation)
    (follows : Follows record (toState before.state))
    (more : HistoryPrefix (toState before.state) (toState sealed.state)) (latest : Latest p)
    (behind : Publishing True s [⟨inode, before.current.data.toList, closureOf before⟩]
      sealed.current (closureOf sealed) p) :
    Shape (Convert.hash hash)
      (if record.initialized && anchored p sealed.current then
        durable (begun record (toState sealed.state)) else begun record (toState sealed.state))
          name met p := by
  obtain ⟨picks, stands, each⟩ : ∃ picks, Stands True s picks p ∧ ∀ c ∈ picks,
      c = ⟨inode, before.current.data.toList, closureOf before⟩ ∨
        ∃ inode', c = ⟨inode', sealed.current.data.toList, closureOf sealed⟩ := by
    cases behind with
    | old stands => exact ⟨_, stands, fun c inside => .inl (List.mem_singleton.mp inside)⟩
    | both stands =>
      refine ⟨_, stands, fun c inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | inside
      · exact .inr ⟨_, rfl⟩
      · exact .inl (List.mem_singleton.mp inside)
    | new stands => exact ⟨_, stands, fun c inside => .inr ⟨_, List.mem_singleton.mp inside⟩⟩
  rw [follows.known, Bool.true_and]
  split
  · next is =>
    obtain ⟨c, inside, bytes, stands⟩ := stands.anchored sound latest is
    rcases each c inside with rfl | ⟨inode', rfl⟩
    · exact absurd (current_once one two grows (FvapiProof.Bytes.toList_inj.mp bytes)) other
    · exact .stands sound called (fun c' inside => List.mem_singleton.mp inside ▸
        fit_installed two (follows.held more) _) stands
  · refine .stands sound called (fun c inside => ?_) stands
    rcases each c inside with rfl | ⟨inode', rfl⟩
    · exact fit_installed one follows.old _
    · exact fit_installed two (follows.new more) _

/-- What an init may leave from CURRENT's name on. -/
theorem founding_shape {sealed : SealedRoot} (installed : Installed hash sealed)
    (fresh : record.initialized = false) (none' : record.acknowledged = [])
    (none'' : record.lastDurableBarrier = none)
    (founding : Founding True name sealed.current (closureOf sealed) p) :
    Shape (Convert.hash hash) (begun record (toState sealed.state)) name met p := by
  have allowed : AllowedRecoveredState (begun record (toState sealed.state))
      (toState sealed.state) := by
    refine ⟨.inr rfl, fun earlier inside => ?_, fun earlier inside => ?_⟩
    · simp only [begun, none', List.not_mem_nil] at inside
    · simp only [begun, none'', Option.mem_def, reduceCtorEq] at inside
  cases founding with
  | unborn unborn => exact .unborn fresh unborn
  | young sound called young =>
    exact .young fresh sound called (fit_installed installed allowed _) young
  | stands sound called stands =>
    exact .stands sound called (fun c inside => List.mem_singleton.mp inside ▸
      fit_installed installed allowed _) stands

end Shapes

/-- An init's state is the empty store that it was asked for. -/
theorem genesis_state {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder hash store now = .ok root) :
    toState root.state = { store, generation := 0, counters := {}, founder } := by
  unfold sealGenesisLive at sealed
  rw [FvapiProof.Store.N6Seal.finishLive_state sealed]
  rfl

end FvapiProof.Store.CrashNotes
