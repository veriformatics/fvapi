import FvapiProof.Store.CrashSteps
import FvapiSelf.StoreNative

/-! U4B, B5: what the store promises on a disk, proved (contract `docs/contracts/U4B-native.md` § 4,
O3–O6, O8; statements `FvapiSelf/StoreNative.lean`): read off the invariant that every reachable
world keeps (`CrashHistory.Holds`). -/
namespace FvapiProof.Store.CrashClaims

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime
open Fvapi.Store.Session (SessionOf)
open FvapiSpec.StoreNative (Guarded)
open FvapiSpec.Store.Formats (HashShape)
open FvapiSpec.StoreHistory (Process)
open FvapiProof.Store.CrashStands FvapiProof.Store.CrashMoves FvapiProof.Store.CrashShape
  FvapiProof.Store.CrashSettle FvapiProof.Store.CrashHistory

theorem recovers : FvapiSelf.StoreNative.Recovers := by
  intro hash root limits w shape component valid reached trusted
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  have fits := holds.sure.shape trusted
  obtain ⟨_, left, crash, -⟩ := NativeKernel.powerLoss_some holds.sure.solid.whole
  refine ⟨⟨left, crash⟩, fun known image crash => ?_,
    shape_recovers (limits := FvapiSpec.StoreModel.toLimits limits)
    valid fits⟩
  have known : (view w).record.initialized = true := known
  cases fits with
  | stands sound called _ stands =>
    obtain ⟨inode, named, rfl⟩ := (stands.frame.stays trivial).crash crash
    rw [show w.kernel.disk.parent = _ from stands.frame.parent,
      show w.kernel.disk.root = _ from stands.frame.root, ← called]
    exact named
  | unborn fresh => rw [known] at fresh; cases fresh
  | young fresh => rw [known] at fresh; cases fresh
  | foreign fresh => rw [known] at fresh; cases fresh

theorem adopts : FvapiSelf.StoreNative.Adopts := by
  intro hash root w shape component reached a inside
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  have gained := holds.gained a inside
  rw [← show w.kernel.disk.parent = parent from holds.sure.solid.parent] at gained
  obtain ⟨named, same⟩ := gained
  refine ⟨named, fun wall store founder is => ?_, fun other => ?_⟩
  · rw [is] at same
    exact same
  · cases is : a.operation with
    | creates wall store founder => exact absurd is (other wall store founder)
    | opens | drains | closes =>
      rw [is] at same
      exact same

/-- Files that hold what a root's CURRENT selects hold the root. -/
theorem held_files {hash : Hash} {sealed : SealedRoot} {store inode : Nat}
    {image : FvapiSpec.Store.Image} (installed : WriterInstalled.Installed hash sealed)
    (held : CrashImage.Held store
      ⟨inode, sealed.current.data.toList, CrashClosure.closureOf sealed⟩ image) :
    FvapiSpec.StoreHistory.OnDisk image store sealed := by
  have says : ∀ {path : List String} {bytes : Bytes},
      (∃ node, image.resolve store path = some node ∧ node.kind = .regular ∧
        node.bytes = bytes.data.toList) →
      FvapiSpec.StoreNative.content image store path =
        .bytes (FvapiSpec.StoreModel.toBytes bytes) := by
    rintro path bytes ⟨node, found, regular, same⟩
    simp only [FvapiSpec.StoreNative.content, found, regular, ↓reduceIte, same]
    rfl
  refine ⟨says held.current, fun reference reached => ?_⟩
  have law := WriterLogical.data_source_world sealed.data
  obtain ⟨-, bytes, found, -⟩ := (CrashClosure.walk_reaches installed.live).2 reference reached
  rw [law.bytes reference] at found
  cases seen : sealed.data.observe
    (FvapiSpec.Store.Formats.Convert.keyBack (FvapiSpec.Store.objectKey reference)) with
  | bytes value =>
    have there := held.objects _ value ⟨⟨reference, reached, rfl⟩, seen⟩
    rw [FvapiProof.Store.Formats.key_roundtrip_spec] at there
    exact ⟨value, rfl, says there⟩
  | _ => simp [seen, FvapiSpec.Store.Formats.Convert.source] at found

theorem shows : FvapiSelf.StoreNative.Shows := by
  intro hash root w p shape component reached is rest
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  have hand := holds.hand
  rw [is] at hand
  obtain ⟨_, hand⟩ := hand
  rw [rest] at hand
  cases hand with
  | clean clean inHand _ _ idle =>
    refine ⟨_, inHand.seated.rooted, ?_⟩
    rw [clean]
    have stands := inHand.at'.holds
    refine ⟨inHand.last, idle, ?_, fun trusted image crash => ?_⟩
    · obtain ⟨_, only, named, live⟩ := stands.live
      obtain rfl := List.mem_singleton.mp only
      exact held_files inHand.seated.installed (CrashAdopt.live_held inHand.sound stands.frame named
        live (stands.chosen _ (List.mem_singleton.mpr rfl)))
    · obtain ⟨_, only, held⟩ := CrashImage.stands_crash inHand.sound stands trusted crash
      obtain rfl := List.mem_singleton.mp only
      exact held_files inHand.seated.installed held
  | closed closed inHand =>
    refine ⟨_, inHand.seated.rooted, ?_⟩
    rw [closed]
    exact .inl inHand.last

/-- A poisoned store takes nothing on. -/
theorem closed_refuses {hash : Hash} {p : Process} (closed : p.session.state.poisoned = true)
    (sources : List Session.Source) (command : Value) :
    p.submits hash sources command = .ok (.error
      (.object [("tag", .str "busy"), ("resource", .str "poisoned")])) := by
  unfold FvapiSpec.StoreHistory.Process.submits SessionOf.submit
  simp only [closed, ↓reduceIte]
  rfl

theorem stops : FvapiSelf.StoreNative.Stops := by
  intro hash root w shape component reached
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  refine ⟨fun run inside => (holds.past run inside).1, fun run inside => (holds.past run inside).2,
    fun p is rest closed => ⟨closed_refuses closed, ?_⟩⟩
  have hand := holds.hand
  rw [is] at hand
  obtain ⟨owns, hand⟩ := hand
  rw [rest] at hand
  cases hand with
  | clean clean => rw [closed] at clean; cases clean
  | closed _ inHand =>
    obtain ⟨response, next, answers, ran, over, published, seated, _, parted, closed', _, some',
      _⟩ :=
      closed_drain inHand.seated owns.valid closed
    refine ⟨response, next, answers, ran, over, published, closed', ?_, parted.carried, some'⟩
    rw [seated.rooted, inHand.seated.rooted]
    rfl

/-- The descriptors of a store in hand hold its lock. -/
theorem hand_guarded {hash : Hash} {v : View} {settings : Engine.Settings}
    {met : FvapiSpec.StoreHistory.Met} {session : SessionOf Held} {sealed : SealedRoot}
    {m : ModelIO.MachineOf Held} {s : Site} {picks : List Choice}
    {t : List FvapiProof.Store.CrashTable.Open}
    (inHand : InHand hash v settings met session sealed m s picks t) : Guarded v.kernel := by
  obtain ⟨o, inside, latched, own⟩ := inHand.latch
  refine Guard.guarded (device := s.root.device) ⟨⟨o, inside, latched, fun p stands => ?_⟩,
    fun p stands => ?_⟩ inHand.at'
  · rw [stands.frame.root, own]
    exact ⟨stands.frame.lock.named, _, stands.frame.lock.live⟩
  · rw [stands.frame.root]
    exact ⟨_, stands.frame.live, rfl⟩

theorem handles : FvapiSelf.StoreNative.Handles := by
  intro hash root w shape component reached
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  have hand := holds.hand
  refine ⟨fun is => ?_, fun p is => ?_⟩
  · rw [is] at hand
    exact hand
  · rw [is] at hand
    obtain ⟨owns, hand⟩ := hand
    refine ⟨fun rest => ?_, fun under rest => ?_⟩
    · rw [rest] at hand
      cases hand with
      | clean _ inHand => exact hand_guarded inHand
      | closed _ inHand => exact hand_guarded inHand
    · rw [rest] at hand
      obtain ⟨before, same, pending, phase⟩ := hand
      obtain ⟨stopped, waiting, run, asks⟩ := asking phase (by rw [same]; exact pending)
      rw [same] at run
      have own := asks.own
      refine ⟨stopped, waiting, run, asks.legal, ?_, asks.mine, ?_, asks.shut,
        fun wall of => ?_, fun of => ?_⟩
      · rw [← owns.root]
        exact asks.proper
      · rw [← owns.root]
        exact asks.path
      · rw [of] at own
        exact own
      · rw [of] at own
        exact own

theorem effects : FvapiSelf.StoreNative.Effects := by
  intro hash root w shape component reached call reply next inside
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  exact (NativeKernel.after_steps holds.sure.solid.whole inside).1

end FvapiProof.Store.CrashClaims
