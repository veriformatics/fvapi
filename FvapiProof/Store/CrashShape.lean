import FvapiProof.Store.CrashInit
import FvapiProof.Store.CrashStill
import FvapiProof.Store.StartupExact
import FvapiProof.Store.WriterInstalled

/-! U4B, B5: what the disk holds between any two calls of any process, in the words of the record
(contract `docs/contracts/U4B-native.md` § 4, O3 + O4). `Shape`: no store yet, or one whose CURRENT
selects states that the record lets a recovery bring back, or what stood there before the history,
untouched; a power loss leaves a `Shape`
(`shape_lost`), a `Shape` recovers (`shape_recovers`). -/
namespace FvapiProof.Store.CrashShape

open FvapiSpec.Store (Inode Image CrashImage Acknowledgments AllowedRecoveredState HealthyRecovery
  Limits Hash State ReadError)
open FvapiSpec.StoreNative (Kernel Call Reply started PowerLoss Opens after changes)
open FvapiProof.Store.NativeKernel (Whole)
open FvapiProof.Store.CrashCalls (Careful after_change change_root)
open FvapiProof.Store.CrashDisk FvapiProof.Store.CrashMoves FvapiProof.Store.CrashPublish
  FvapiProof.Store.CrashStore FvapiProof.Store.CrashObjects FvapiProof.Store.CrashStands
  FvapiProof.Store.CrashUnborn FvapiProof.Store.CrashImage FvapiProof.Store.CrashStill
open FvapiProof.Store.WriterInstalled (ceilings)

/-! What a power loss leaves of a store. -/

section Lost

variable {p : Disk} {image : Image} {next : Nat} {s : Site} {c : Choice} {picks : List Choice}

theorem ground_lost (ground : Ground p) (crash : CrashImage p image) :
    Ground (started p.parent p.root next image).disk := by
  obtain ⟨node, id, kind, safe⟩ := ground.above
  exact ⟨⟨node, id, kind, started_safe (safe.crash crash)⟩, fun directory name =>
    started_may fun inode is => (ground.apart directory name).crash crash is⟩

theorem unborn_lost {name : String} (unborn : Unborn name p) (crash : CrashImage p image) :
    Unborn name (started p.parent p.root next image).disk :=
  started_may fun _ there => started_may fun _ bad => (unborn.crash crash there).crash crash bad

theorem seat_lost {root node : Inode} {name : String} (kind : root.kind = .directory)
    (above : image.inode root.id = some root) (seat : Seat True root name node p)
    (crash : CrashImage p image) :
    Seat True root name node (started p.parent p.root next image).disk := by
  obtain ⟨inode, is, same⟩ := (seat.stays trivial).crash crash
  have live := (seat.safe trivial).crash crash
  subst same
  exact ⟨is, live, fun _ => started_stays above kind is rfl, fun _ => started_safe live⟩

/-- The same store for a process that starts over this image. -/
def Site.meets (s : Site) (image : Image) : Site := { s with found := image }

theorem Site.meets_sound (sound : s.Sound) : (Site.meets s image).Sound :=
  ⟨sound.root, sound.space, sound.tmp, sound.lock⟩

theorem _root_.FvapiProof.Store.CrashStands.Chosen.meets {honest : Prop}
    (chosen : Chosen honest s c p) : Chosen honest (Site.meets s image) c p :=
  ⟨chosen.file, chosen.objects⟩

theorem frame_lost (sound : s.Sound) (ground : Ground p) (frame : Frame True s p)
    (crash : CrashImage p image) :
    Frame True (Site.meets s image) (started p.parent p.root next image).disk := by
  obtain ⟨parent, id, kind, safe⟩ := ground.above
  have above := safe.crash crash
  rw [id, frame.parent] at above
  have root := (frame.safe trivial).crash crash
  obtain ⟨inode, is, same⟩ := (frame.stays trivial).crash crash
  subst same
  exact ⟨(ground_lost ground crash).tree, frame.parent, frame.root, is,
    fun _ => started_stays above kind is rfl, root, fun _ => started_safe root,
    fun space => seat_lost sound.root root (frame.space space) crash,
    seat_lost sound.root root frame.tmp crash, seat_lost sound.root root frame.lock crash,
    fun _ known => known⟩

theorem chosen_lost (sound : s.Sound)
    (spaces : ∀ space, image.inode (s.space space).id = some (s.space space))
    (chosen : Chosen True s c p) (crash : CrashImage p image) :
    Chosen True s c (started p.parent p.root next image).disk := by
  refine ⟨fun _ => started_safe ((chosen.file trivial).crash crash), fun key bytes is => ?_⟩
  obtain ⟨folder, inode, lasts⟩ := chosen.objects key bytes is
  have live := (lasts.safe trivial).crash crash
  obtain ⟨_, named, same⟩ := (lasts.shard trivial).crash crash
  subst same
  obtain ⟨_, filed, same⟩ := (lasts.stays trivial).crash crash
  subst same
  have file := (lasts.file.safe trivial).crash crash
  exact ⟨folder, _, named, live, lasts.kind, lasts.device,
    ⟨filed, file, fun _ => started_safe file⟩,
    fun _ => started_stays (spaces key.space) (sound.space key.space).1 named rfl,
    fun _ => started_safe live, fun _ => started_stays live lasts.kind filed rfl⟩

theorem spaces_lost (frame : Frame True s p) (crash : CrashImage p image) (space) :
    image.inode (s.space space).id = some (s.space space) :=
  ((frame.space space).safe trivial).crash crash

theorem stands_lost (sound : s.Sound) (ground : Ground p) (stands : Stands True s picks p)
    (crash : CrashImage p image) :
    ∃ c ∈ picks, Stands True (Site.meets s image) [c]
      (started p.parent p.root next image).disk := by
  have frame := frame_lost (next := next) sound ground stands.frame crash
  obtain ⟨inode, is, c, picked, same⟩ := (stands.stays trivial).crash crash
  subst same
  have chosen := stands.chosen c picked
  exact ⟨c, picked, frame, ⟨c, List.mem_singleton.mpr rfl, is, (chosen.file trivial).crash crash⟩,
    fun _ => started_stays frame.live sound.root is ⟨c, List.mem_singleton.mpr rfl, rfl⟩,
    fun other inside => List.mem_singleton.mp inside ▸
      (chosen_lost (s := s) sound (spaces_lost stands.frame crash) chosen crash).meets⟩

/-- CURRENT's first name may be lost, never what it leads to. -/
theorem young_lost (sound : s.Sound) (ground : Ground p) (young : Young True s c p)
    (crash : CrashImage p image) :
    Unborn s.name (started p.parent p.root next image).disk ∨
      Stands True (Site.meets s image) [c] (started p.parent p.root next image).disk := by
  have frame := frame_lost (next := next) sound ground young.frame crash
  cases is : image.binding s.root.id "CURRENT" with
  | none =>
    refine .inl (started_may fun root there => started_may fun inode bad => ?_)
    have named : image.binding s.parent s.name = some s.root.id := frame.named
    rw [← young.frame.parent] at named
    rw [Option.some.inj (there.symm.trans named), is] at bad
    cases bad
  | some inode =>
    have same := young.may.crash crash is
    subst same
    exact .inr ⟨frame, ⟨c, List.mem_singleton.mpr rfl, is,
      (young.chosen.file trivial).crash crash⟩,
      fun _ => started_stays frame.live sound.root is ⟨c, List.mem_singleton.mpr rfl, rfl⟩,
      fun other inside => List.mem_singleton.mp inside ▸
        (chosen_lost (s := s) sound (spaces_lost young.frame crash) young.chosen crash).meets⟩

end Lost

/-! In the words of the record. -/

/-- A CURRENT + what it selects: a state that a recovery may bring back, for a reader with any
limits. -/
structure Fit (hash : Hash) (record : Acknowledgments) (c : Choice) : Prop where
  sound : c.Sound
  means : ∃ state, AllowedRecoveredState record state ∧ ∀ limits : Limits, limits.Valid →
    Means hash (ceilings limits) c state

/-- `met` = something stood under the store's name as the history began. -/
inductive Shape (hash : Hash) (record : Acknowledgments) (name : String) (met : Prop) (p : Disk) :
    Prop
  | unborn : record.initialized = false → Unborn name p → Shape hash record name met p
  | young {s : Site} {c : Choice} : record.initialized = false → s.Sound → s.name = name →
      Fit hash record c → Young True s c p → Shape hash record name met p
  | stands {s : Site} {picks : List Choice} : s.Sound → s.name = name →
      (∀ c ∈ picks, Fit hash record c) → Stands True s picks p → Shape hash record name met p
  /-- That is there as it was, no process has taken it in hand. -/
  | foreign {store : Nat} : record.initialized = false → met → Still p →
      p.live.binding p.parent name = some store → Shape hash record name met p

section Shape

variable {hash : Hash} {record : Acknowledgments} {name : String} {met : Prop}

/-- An opening + a close leave a disk as it is, a barrier or two apart. -/
theorem quiet_shape {k next : Kernel} {call : Call} {answer : Reply} (whole : Whole k.disk k.next)
    (quiet : changes call = false) (inside : next ∈ after k call answer)
    (shape : Shape hash record name met k.disk) : Shape hash record name met next.disk := by
  have careful : Careful k call := by cases call <;> first | trivial | cases quiet
  cases shape with
  | unborn first unborn => exact .unborn first (kept_unborn whole careful inside unborn)
  | young first sound is fit young =>
    exact .young first sound is fit (kept_young sound fit.sound whole careful inside young)
  | stands sound is fit stands =>
    exact .stands sound is fit
      (kept_stands sound (fun c picked => (fit c picked).sound) whole careful inside stands)
  | foreign first before still named =>
    have change := after_change inside
    exact .foreign first before (quiet_still quiet change still)
      (by rw [(change_root careful change).2, quiet_live quiet change]; exact named)

theorem shape_lost {k next : Kernel} (whole : Whole k.disk k.next) (latest : Latest k.disk)
    (ground : Ground k.disk) (shape : Shape hash record name met k.disk)
    (lost : PowerLoss k next) : Ground next.disk ∧ Shape hash record name met next.disk := by
  obtain ⟨image, crash, _, rfl⟩ := lost
  refine ⟨ground_lost (next := k.next) ground crash, ?_⟩
  cases shape with
  | unborn first unborn => exact .unborn first (unborn_lost (next := k.next) unborn crash)
  | young first sound is fit young =>
    rcases young_lost (next := k.next) sound ground young crash with unborn | stands
    · exact .unborn first (is ▸ unborn)
    · exact .stands (s := Site.meets _ image) (Site.meets_sound sound) is
        (fun c inside => List.mem_singleton.mp inside ▸ fit) stands
  | stands sound is fit stands =>
    obtain ⟨c, picked, stands⟩ := stands_lost (next := k.next) sound ground stands crash
    exact .stands (s := Site.meets _ image) (Site.meets_sound sound) is
      (fun c inside => List.mem_singleton.mp inside ▸ fit _ picked) stands
  | foreign first before still named =>
    obtain ⟨parent, id, kind, safe⟩ := ground.above
    obtain ⟨_, is, rfl⟩ := (still.stays whole latest safe.live kind (id ▸ named)
      (among := (· = _)) rfl).crash crash
    exact .foreign first before (started_still (next := k.next)) (id ▸ is)

theorem ceilings_valid {limits : Limits} (valid : limits.Valid) : (ceilings limits).Valid := by
  obtain ⟨each, commands, bytes⟩ := valid
  refine ⟨fun n inside => ?_, commands, bytes⟩
  simp only [ceilings, List.mem_cons, List.not_mem_nil, or_false] at inside each
  rcases inside with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (rw [h]; decide)
    | exact each n (by simp only [h, true_or, or_true])

/-- The reviewed opening is a function: the reference startup over what the image offers. -/
theorem opens_function (hash : Hash) {limits : Limits} (valid : limits.Valid) (root : Nat) :
    ∃ openImage : Image → Except ReadError State,
      ∀ image result, Opens hash limits root image result ↔ openImage image = result := by
  refine ⟨fun image => (FvapiProof.Store.Startup.run hash limits
    (FvapiSpec.StoreNative.offered root image)).1, fun image result => ⟨?_, ?_⟩⟩
  · rintro ⟨events, outcome⟩
    exact congrArg Prod.fst ((FvapiProof.Store.Startup.run_exact
      FvapiProof.Store.StartupExact.reconstruction_exact hash limits _ result events valid).mpr
        outcome)
  · rintro rfl
    exact ⟨_, (FvapiProof.Store.Startup.run_exact FvapiProof.Store.StartupExact.reconstruction_exact
      hash limits _ _ _ valid).mp rfl⟩

/-- Whatever a power loss leaves of such a disk opens with a state that the record allows. -/
theorem shape_recovers {limits : Limits} (valid : limits.Valid) {p : Disk}
    (shape : Shape hash record name met p) :
    ∃ openImage, (∀ image, Opens hash (ceilings limits) p.root image (openImage image)) ∧
      HealthyRecovery hash (ceilings limits) openImage record p := by
  obtain ⟨openImage, exact'⟩ := opens_function hash (ceilings_valid valid) p.root
  refine ⟨openImage, fun image => (exact' image _).mpr rfl, fun known => ?_⟩
  cases shape with
  | unborn first _ => rw [first] at known; cases known
  | young first _ _ _ _ => rw [first] at known; cases known
  | foreign first _ _ _ => rw [first] at known; cases known
  | stands sound is fit stands =>
    refine stands_recover (fun image result => (exact' image result).mp) sound stands trivial
      (fun c picked => ?_) known
    obtain ⟨state, allowed, means⟩ := (fit c picked).means
    exact ⟨state, means limits valid, allowed⟩

end Shape

end FvapiProof.Store.CrashShape
