import FvapiProof.Store.CrashStill
import FvapiProof.Store.WriterLoop
import FvapiSpec.StoreHistory

/-! U4B, B5: the record of what was told (contract `docs/contracts/U4B-native.md` § 4, O3, O4), from
one answer of the store to the next. A batch only adds to a state (`batch_follows`), so while it
runs both the state before it + the one it is to leave are allowed, + the former no more once a
barrier holds the new CURRENT: then the disk has that CURRENT alone (`Stands.anchored`). -/
namespace FvapiProof.Store.CrashRecord

open Fvapi.Store FvapiSpec.StoreModel
open FvapiSpec.Store (Acknowledgments AllowedRecoveredState HistoryPrefix)
open FvapiSpec.StoreNative (adoptedAt begun durable acknowledged content)
open FvapiProof.Store.CrashStands FvapiProof.Store.CrashStill

section Prefix

variable {a b c : FvapiSpec.Store.State}

theorem prefix_refl (a : FvapiSpec.Store.State) : HistoryPrefix a a :=
  ⟨rfl, Nat.le_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _⟩

theorem prefix_trans (one : HistoryPrefix a b) (two : HistoryPrefix b c) : HistoryPrefix a c := by
  obtain ⟨store, generation, authority, entries, origins, revisions, audits, answers, admissions,
    deliveries, descriptors⟩ := one
  obtain ⟨store', generation', authority', entries', origins', revisions', audits', answers',
    admissions', deliveries', descriptors'⟩ := two
  exact ⟨store.trans store', Nat.le_trans generation generation', authority.trans authority',
    entries.trans entries', origins.trans origins', revisions.trans revisions',
    audits.trans audits', answers.trans answers', admissions.trans admissions',
    deliveries.trans deliveries', descriptors.trans descriptors'⟩

theorem prefix_grows (store : a.store = b.store) (generation : a.generation ≤ b.generation)
    (grows : StartupStep.Grows a b) : HistoryPrefix a b := by
  obtain ⟨audits, origins, revisions, entries, answers, admissions, deliveries, descriptors,
    authority⟩ := grows
  exact ⟨store, generation, authority, entries, origins, revisions, audits, answers, admissions,
    deliveries, descriptors⟩

end Prefix

section Batch

open FvapiProof.Store.G4Step FvapiProof.Store.K2Clean FvapiProof.Store.LiveSeal
open FvapiProof.Store.WriterLoop FvapiProof.Store.N6Index

/-- A batch adds to the state it starts from, whatever its commands are. -/
theorem frozen_follows (implementation : OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) {ρ ε : Type} {before : State}
    {staged : CandidateData} {hash : Hash} {now : Nat} {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {readHead : HeadReader} {founder : String} {batch : PreparedBatch}
    (valid : (toState before).Valid) (bound : RootsBound before staged)
    (ran : decideBatchPrepared implementation hash before now entropy staged inputs parse
      (prepareRecords readHead founder hash) = .ok batch) :
    HistoryPrefix (toState before) (toState batch.state) := by
  unfold decideBatchPrepared at ran
  have start : SerialFrom before before := ⟨[], [], .nil, by simp, by simp⟩
  rcases preparedLoop_carries implementation policy bridge
    (fun _ _ _ _ _ built => prepareRecords_grows built)
    (serial_loop implementation policy bridge hash before) valid bound start inputs before staged
    entropy [] [] batch valid bound (dataGrows_refl staged) start ran with
    ⟨same, _⟩ | ⟨last, ⟨kept, oks, run, good, _⟩, _, _, _, _, same⟩
  · rw [same]
    exact prefix_refl _
  · rw [same]
    exact prefix_grows (WriterReplay.serial_store run).symm (Nat.le_succ _)
      ((StartupGroups.serial_grows run good).trans (StartupStep.grows_publish _ _))

/-- The driver's batch, over the ids it draws. -/
theorem batch_follows (implementation : OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) {ρ ε : Type} {root : SealedRoot}
    {staged : CandidateData} {hash : Hash} {now : Nat} {ids tape rest : List Entropy}
    {inputs : List ρ} {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {founder : String} {batch : DemandBatch} (genExact : GenExact root.gens root.state)
    (rowExact : RowExact root.rows root.state) (valid : (toState root.state).Valid)
    (bound : RootsBound root.state root.data) (stagedGrows : DataGrows root.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx root.gens root.rows root.state)
      implementation hash root.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx root.gens root.rows root.state founder hash)).run tape =
        (.ok batch, rest)) : HistoryPrefix (toState root.state) (toState batch.state) := by
  rw [N6Loop.decideBatchPreparedDemandWith_eq genExact rowExact] at ran
  have agree := ModelDemand.decideBatchPreparedDemand_run implementation hash root.state now ids
    tape staged inputs parse (prepareRecords historyHead? founder hash) hids htape
  rw [ran] at agree
  cases frozen : decideBatchPrepared implementation hash root.state now tape staged inputs parse
      (prepareRecords historyHead? founder hash) with
  | error e =>
    rw [frozen] at agree
    exact agree.elim
  | ok prepared =>
    rw [frozen] at agree
    rw [agree.1]
    exact frozen_follows implementation policy bridge valid (rootsBound_keeps bound stagedGrows)
      frozen

end Batch

/-! The record. -/

/-- The store told of `state` last, + of nothing that this one does not hold. -/
structure Follows (record : Acknowledgments) (state : FvapiSpec.Store.State) : Prop where
  known : record.initialized = true
  last : record.acknowledged.getLast? = some state
  told : ∀ earlier ∈ record.acknowledged, HistoryPrefix earlier state
  safe : ∀ earlier ∈ record.lastDurableBarrier, HistoryPrefix earlier state

section Record

variable {record : Acknowledgments} {state next : FvapiSpec.Store.State}

theorem Follows.allowed (follows : Follows record state) : AllowedRecoveredState record state :=
  ⟨.inl follows.last, follows.told, fun earlier is =>
    ⟨(follows.safe earlier is).2.1, follows.safe earlier is⟩⟩

/-- A batch's CURRENT may be on the disk or not. -/
theorem Follows.old (follows : Follows record state) :
    AllowedRecoveredState (begun record next) state :=
  ⟨.inl follows.last, follows.told, fun earlier is =>
    ⟨(follows.safe earlier is).2.1, follows.safe earlier is⟩⟩

theorem Follows.new (follows : Follows record state) (more : HistoryPrefix state next) :
    AllowedRecoveredState (begun record next) next :=
  ⟨.inr rfl, fun earlier inside => prefix_trans (follows.told earlier inside) more,
    fun earlier is =>
      have := prefix_trans (follows.safe earlier is) more
      ⟨this.2.1, this⟩⟩

/-- It is there for good. -/
theorem Follows.held (follows : Follows record state) (more : HistoryPrefix state next) :
    AllowedRecoveredState (durable (begun record next)) next :=
  ⟨.inr rfl, fun earlier inside => prefix_trans (follows.told earlier inside) more,
    fun earlier is => by
      cases is
      exact ⟨Nat.le_refl _, prefix_refl _⟩⟩

theorem begun_again : begun (begun record next) next = begun record next := rfl

theorem durable_again : durable (durable (begun record next)) = durable (begun record next) := rfl

theorem begun_durable : begun (durable (begun record next)) next = durable (begun record next) :=
  rfl

/-- A process that opened the store told what it found. -/
theorem adopted_follows (allowed : AllowedRecoveredState record state) :
    Follows (adoptedAt record state) state where
  known := rfl
  last := by simp only [adoptedAt, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  told := fun earlier inside => by
    rcases List.mem_append.mp inside with inside | inside
    · exact allowed.2.1 earlier inside
    · cases List.mem_singleton.mp inside
      exact prefix_refl _
  safe := fun earlier is => by
    cases is
    exact prefix_refl _

/-- A batch's answers are out: its state is the one that was told last. -/
theorem answered_follows (follows : Follows record state) (more : HistoryPrefix state next) :
    Follows (acknowledged { begun record next with lastDurableBarrier := some next }) next where
  known := follows.known
  last := by
    simp only [acknowledged, begun, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  told := fun earlier inside => by
    rcases List.mem_append.mp inside with inside | inside
    · exact prefix_trans (follows.told earlier inside) more
    · cases List.mem_singleton.mp inside
      exact prefix_refl _
  safe := fun earlier is => by
    cases is
    exact prefix_refl _

/-- Whatever readers see is what they were told already. -/
theorem shown_follows (follows : Follows record state) :
    Follows { record with lastDurableBarrier := some state } state where
  known := follows.known
  last := follows.last
  told := follows.told
  safe := fun earlier is => by
    cases is
    exact prefix_refl _

end Record

/-! The disk. -/

/-- Once no name of the store's directory waits for a barrier, one CURRENT is left. -/
theorem _root_.FvapiProof.Store.CrashStands.Stands.anchored {honest : Prop} {s : Site}
    {picks : List Choice} {p : CrashMoves.Disk} {current : Bytes} (sound : s.Sound)
    (latest : Latest p) (stands : Stands honest s picks p)
      (is : FvapiSpec.StoreHistory.anchored p current = true) :
    ∃ c ∈ picks, c.bytes = toBytes current ∧ Stands honest s [c] p := by
  obtain ⟨c, picked, bound, live⟩ := stands.live
  have root := stands.frame.root
  simp only [FvapiSpec.StoreHistory.anchored, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, List.isEmpty_iff, decide_eq_true_eq] at is
  obtain ⟨clean, content'⟩ := is
  have found : content p.live p.root ["CURRENT"] = .bytes c.bytes := by
    simp only [content, FvapiSpec.Store.Image.resolve, root, stands.frame.live, sound.root, bound,
      live, Option.bind_some, ↓reduceIte]
  refine ⟨c, picked, ?_, stands.frame, ⟨c, List.mem_singleton.mpr rfl, bound, live⟩, ?_, ?_⟩
  · rw [found] at content'
    injection content'
  · intro good
    have stays := stands.stays good
    exact latest.stays stays.window (fun window inside here =>
      (clean window inside).resolve_left fun other => other (here.trans root.symm)) bound
      ⟨c, List.mem_singleton.mpr rfl, rfl⟩
  · intro other inside
    cases List.mem_singleton.mp inside
    exact stands.chosen c picked

end FvapiProof.Store.CrashRecord
