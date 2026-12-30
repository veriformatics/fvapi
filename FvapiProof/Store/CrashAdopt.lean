import FvapiProof.Store.CrashClosure
import FvapiProof.Store.CrashOpening
import FvapiProof.Store.CrashShape

/-! U4B, B5: a store that an opening has taken in hand (contract `docs/contracts/U4B-native.md` § 4,
O3 + O4). Whatever stood under its name, all that the root selects stands there now
(`found_stands`); where the record speaks about it, or nothing waits for a barrier, it does so for
good (`adopted`), with a state that the record allows (`adopted_allowed`). -/
namespace FvapiProof.Store.CrashAdopt

open FvapiSpec.Store (Inode Image)
open FvapiSpec.StoreNative (Kernel content furnished keyComponents offered)
open FvapiSpec.StoreModel (toBytes toState)
open FvapiSpec.Store.Formats (Convert.key Convert.keyBack Convert.hash Convert.object Convert.world)
open FvapiProof.Store.NativeKernel (Whole inode_some)
open FvapiProof.Store.CrashDisk FvapiProof.Store.CrashMoves FvapiProof.Store.CrashPublish
  FvapiProof.Store.CrashStore FvapiProof.Store.CrashObjects FvapiProof.Store.CrashStands
  FvapiProof.Store.CrashUnborn FvapiProof.Store.CrashImage FvapiProof.Store.CrashStill
  FvapiProof.Store.CrashShape FvapiProof.Store.CrashClosure FvapiProof.Store.CrashSuspended

/-! What an opened root selects is what its files say. -/

section Closure

open Fvapi.Store (startup SealedRoot ObjectKey cacheSource)

variable {hash : Fvapi.Store.Hash} {limits : Fvapi.Store.Limits} {current : Fvapi.Store.Bytes}
  {objects : Fvapi.Store.ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}

/-- The root's data hold what the opening read; every selected object is among it. -/
theorem startup_closure (opened : startup hash limits current objects = (.ok sealed, reads))
    {key : ObjectKey} {bytes : Fvapi.Store.Bytes} (selected : closureOf sealed key bytes) :
    objects key = .bytes bytes := by
  obtain ⟨value, generation, cache, visited, all⟩ :=
    FvapiProof.Store.K2Covered.startup_opened opened
  obtain ⟨values, initial, -, retainedAt, replayed⟩ :=
    (FvapiProof.Store.StartupSound.reconstruct_ok all.reconstructed).replay
  have physical := FvapiProof.Store.LiveStartup.replayGroups_physical _ _ _ _ _ _ _ replayed
  have observes : sealed.data.observe = cacheSource cache := by
    funext key
    rw [physical.1, FvapiProof.Store.LiveStartup.visit_retained all.visit retainedAt key,
      FvapiProof.Store.LiveStartup.cacheObserve_source]
  have replay := FvapiProof.Store.LiveClosure.visit_replay all.visit
  have inside := (closure_reads (FvapiProof.Store.WriterInstalled.startup_installed opened).live
    (key := key)).mpr ⟨bytes, selected⟩
  have : key ∈ visited := by
    unfold FvapiProof.Store.LivePin.frozenReads at inside
    rwa [observes, replay.1] at inside
  rw [← replay.2 key this, ← observes]
  exact selected.2

/-- Another reading of the same CURRENT over the same files selects all that the root selects. -/
theorem closure_within {live : Image} {root : Nat} {lim : FvapiSpec.Store.Limits} {c : Choice}
    {state : FvapiSpec.Store.State}
    (opened : startup hash limits current (seen live root) = (.ok sealed, reads))
    (means : Means (Convert.hash hash) lim c state) (same : c.bytes = toBytes current)
    (there : ∀ key bytes, c.objects key bytes →
      content live root (keyComponents (Convert.key key)) = .bytes (toBytes bytes))
    {key : ObjectKey} {bytes : Fvapi.Store.Bytes} (selected : closureOf sealed key bytes) :
    c.objects key bytes := by
  obtain ⟨address, world, reference, value, represents, encoding, selects, number, records,
    objects⟩ := means
  let observed : FvapiSpec.Store.ObjectObservations := (offered root live).objects
  have law := source_world observed
  have bytesAt : ∀ ref, FvapiSpec.Store.Reachable world [.record reference.erase] ref →
      world.bytes ref = (worldOf observed).bytes ref := by
    intro ref reached
    obtain ⟨bytes, is, selected⟩ := objects ref reached
    have found := there _ bytes selected
    rw [FvapiProof.Store.Formats.key_roundtrip_spec] at found
    rw [is, law.bytes ref]
    simp only [observed, offered, found]
  have agree : FvapiProof.Store.SnapshotLocal.Agree world (worldOf observed)
      (FvapiSpec.Store.Reachable world [.record reference.erase]) := by
    refine ⟨bytesAt, fun ref reached => Option.ext fun payload => ?_⟩
    rw [records ref payload, law.records ref payload, bytesAt _ reached]
  obtain ⟨value', generation, cache, visited, all⟩ :=
    FvapiProof.Store.K2Covered.startup_opened opened
  have values : value' = value := by
    have decoded := (FvapiProof.Store.Formats.decode_current_exact (toBytes current)
      (.ok value)).mpr (.ok (same ▸ encoding))
    rw [FvapiSpec.StoreModel.bytesRoundTrip, all.decoded] at decoded
    exact Except.ok.inj decoded
  have roots : Convert.object (.record sealed.reference) = .record reference.erase := by
    have chosen := all.chosen
    rw [values, ← FvapiProof.Store.Formats.field_equal, selects,
      FvapiProof.Store.Startup.generation_reference] at chosen
    injection Option.some.inj chosen with is
    rw [← is]
    cases reference
    rfl
  obtain ⟨_, visit⟩ := FvapiProof.Store.LiveClosure.spec_visit all.visit
  have reading : (fun key => FvapiSpec.Store.Formats.Convert.source
      (seen live root (Convert.keyBack key))) = observed := by
    funext key
    simp only [seen, FvapiProof.Store.Formats.source_roundtrip_spec,
      FvapiProof.Store.Formats.key_roundtrip_spec, observed, offered]
  rw [reading, roots] at visit
  have whole := (visit_agree law visit).2
  rw [FvapiProof.Store.Formats.cache_roundtrip_prod, ← all.world] at whole
  obtain ⟨⟨ref, reached, rfl⟩, held⟩ := selected
  rw [roots] at reached
  have reached' := FvapiProof.Store.SnapshotLocal.reach_backward agree
    (FvapiProof.Store.SnapshotLocal.reach_backward whole reached)
  obtain ⟨bytes', _, inside⟩ := objects ref reached'
  have says := there _ bytes' inside
  have read := startup_closure opened ⟨⟨ref, roots ▸ reached, rfl⟩, held⟩
  unfold seen at read
  rw [says] at read
  have : bytes' = bytes := by
    have := Fvapi.Store.SourceRead.bytes.inj read
    rwa [FvapiSpec.StoreModel.bytesRoundTrip] at this
  exact this ▸ inside

end Closure

/-! The store as its files stand now. -/

section Found

open Fvapi.Store (SealedRoot ObjectKey Space startup)

variable {p : Disk} {name : String} {root : Inode} {s : Site} {c : Choice} {honest : Prop}

/-- What an object's file says. -/
theorem holds_content (sound : s.Sound) (frame : Frame honest s p) {key : ObjectKey}
    {bytes : Fvapi.Store.Bytes} (holds : Holds honest s.space key bytes p) :
    content p.live s.root.id (keyComponents (Convert.key key)) = .bytes (toBytes bytes) := by
  obtain ⟨folder, inode, lasts⟩ := holds
  have above := frame.space key.space
  have kinds := sound.space key.space
  exact FvapiProof.Store.CrashShelf.content_object (file := ⟨inode, _, .regular, bytes.data.toList⟩)
    frame.live sound.root above.named above.live kinds.1 kinds.2 lasts.named lasts.live lasts.kind
    (lasts.device.trans kinds.2) lasts.file.named lasts.file.node rfl kinds.2

/-- The live files of a standing store hold what CURRENT selects. -/
theorem live_held (sound : s.Sound) (frame : Frame honest s p)
    (named : p.live.binding s.root.id "CURRENT" = some c.inode)
    (live : p.live.inode c.inode = some ⟨c.inode, s.root.device, .regular, c.bytes⟩)
    (chosen : Chosen honest s c p) : Held p.root c p.live := by
  have seat : ∀ {name : String} {node : Inode}, Seat honest s.root name node p →
      node.device = s.root.device → p.live.resolve s.root.id [name] = some node :=
    fun seat device => resolve_one frame.live sound.root seat.named seat.live device
  rw [frame.root]
  refine ⟨?_, ⟨_, seat frame.lock sound.lock.2, sound.lock.1⟩, ?_, fun key bytes selected =>
    content_inv (holds_content sound frame (chosen.objects key bytes selected))⟩
  · intro name inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact ⟨_, seat (frame.space .record) (sound.space .record).2, (sound.space .record).1⟩
    · exact ⟨_, seat (frame.space .blob) (sound.space .blob).2, (sound.space .blob).1⟩
    · exact ⟨_, seat frame.tmp sound.tmp.2, sound.tmp.1⟩
  · exact ⟨_, resolve_one (node := ⟨c.inode, s.root.device, .regular, c.bytes⟩) frame.live
      sound.root named live rfl, rfl, rfl⟩

/-- A furnished directory under the store's name. -/
theorem found_site (tree : Tree p) (own : p.root = root.id)
    (live : p.live.inode root.id = some root) (named : p.live.binding p.parent name = some root.id)
    (there : furnished p.live root.id = true) : ∃ s : Site, s.Sound ∧ s.parent = p.parent ∧
      s.name = name ∧ s.root = root ∧ s.found = p.live ∧ Frame False s p := by
  obtain ⟨folders, lock, locked, regular⟩ := furnished_inv there
  have seat : ∀ {label : String} {node : Inode}, p.live.resolve root.id [label] = some node →
      root.kind = .directory ∧ node.device = root.device ∧ Seat False root label node p := by
    intro label node is
    obtain ⟨above, child, here, kind, bound, alive, device, last⟩ := resolve_inv is
    obtain rfl := Option.some.inj (here.symm.trans live)
    obtain rfl := Option.some.inj (alive.symm.trans last)
    exact ⟨kind, device, bound, alive, False.elim, False.elim⟩
  obtain ⟨records, recordsAt, recordsKind⟩ := folders "records" (by simp)
  obtain ⟨blobs, blobsAt, blobsKind⟩ := folders "blobs" (by simp)
  obtain ⟨tmp, tmpAt, tmpKind⟩ := folders "tmp" (by simp)
  let space : Spaces := fun
    | .blob => blobs
    | .record => records
  exact ⟨⟨p.parent, name, root, space, tmp, lock, p.live⟩,
    ⟨(seat tmpAt).1, fun which => by
      cases which
      · exact ⟨blobsKind, (seat blobsAt).2.1⟩
      · exact ⟨recordsKind, (seat recordsAt).2.1⟩,
      ⟨tmpKind, (seat tmpAt).2.1⟩, regular, (seat locked).2.1⟩, rfl, rfl, rfl, rfl,
    ⟨tree, rfl, own, named, False.elim, live, False.elim, fun which => by
      cases which
      · exact (seat blobsAt).2.2
      · exact (seat recordsAt).2.2,
      (seat tmpAt).2.2, (seat locked).2.2, fun _ known => known⟩⟩

/-- An object by what its file says. -/
theorem content_holds {above : Spaces} (rootLive : p.live.inode root.id = some root)
    (seats : ∀ space, Seat False root (spaceName space) (above space) p) {key : ObjectKey}
    {bytes : Fvapi.Store.Bytes}
    (says : content p.live root.id (keyComponents (Convert.key key)) = .bytes (toBytes bytes)) :
    Holds False above key bytes p := by
  obtain ⟨file, found, regular, same⟩ := content_inv says
  rw [components_key] at found
  obtain ⟨top, space, here, _, spaced, spaceLive, spaceDevice, found⟩ := resolve_inv found
  obtain rfl := Option.some.inj (here.symm.trans rootLive)
  obtain rfl : space = above key.space := by
    have seat := seats key.space
    have ids := Option.some.inj (spaced.symm.trans seat.named)
    rw [ids] at spaceLive
    exact Option.some.inj (spaceLive.symm.trans seat.live)
  obtain ⟨up, folder, here, _, sharded, folderLive, folderDevice, found⟩ := resolve_inv found
  obtain rfl := Option.some.inj (here.symm.trans spaceLive)
  obtain ⟨up, child, here, kind, filed, childLive, fileDevice, last⟩ := resolve_inv found
  obtain rfl := Option.some.inj (here.symm.trans folderLive)
  obtain rfl := Option.some.inj (childLive.symm.trans last)
  refine ⟨up, child.id, sharded, folderLive, kind, folderDevice, ⟨filed, ?_, False.elim⟩,
    False.elim, False.elim, False.elim⟩
  rw [childLive, ← folderDevice, ← fileDevice, ← regular,
    show bytes.data.toList = child.bytes from same.symm]

/-- What an opening has found: a store whose CURRENT selects the root it has built. -/
theorem found_stands {hash : Fvapi.Store.Hash} {limits : Fvapi.Store.Limits}
    {current : Fvapi.Store.Bytes} {sealed : SealedRoot} {reads : List ObjectKey} (tree : Tree p)
    (own : p.root = root.id) (live : p.live.inode root.id = some root)
    (named : p.live.binding p.parent name = some root.id) (there : furnished p.live root.id = true)
    (says : content p.live root.id ["CURRENT"] = .bytes (toBytes current))
    (opened : startup hash limits current (seen p.live root.id) = (.ok sealed, reads)) :
    ∃ (s : Site) (inode : Nat), s.Sound ∧ s.parent = p.parent ∧ s.name = name ∧ s.root = root ∧
      s.found = p.live ∧
        Stands False s [⟨inode, sealed.current.data.toList, closureOf sealed⟩] p := by
  obtain ⟨s, sound, parent, name, rfl, found, frame⟩ := found_site tree own live named there
  obtain ⟨file, resolved, regular, same⟩ := content_inv says
  obtain ⟨above, child, here, _, bound, alive, device, last⟩ := resolve_inv resolved
  obtain rfl := Option.some.inj (here.symm.trans live)
  obtain rfl := Option.some.inj (alive.symm.trans last)
  rw [(FvapiProof.Store.WriterInstalled.startup_current opened).1]
  refine ⟨s, child.id, sound, parent, name, rfl, found, frame,
    ⟨_, List.mem_singleton.mpr rfl, bound, ?_⟩, False.elim, fun other inside => ?_⟩
  · rw [alive, ← device, ← regular, show current.data.toList = child.bytes from same.symm]
  · obtain rfl := List.mem_singleton.mp inside
    refine ⟨False.elim, fun key bytes selected => content_holds live frame.space ?_⟩
    have read := startup_closure opened selected
    unfold seen at read
    cases is : content p.live s.root.id (keyComponents (Convert.key key)) with
    | bytes other =>
      rw [is] at read
      have := Fvapi.Store.SourceRead.bytes.inj read
      rw [← this]
      rfl
    | _ => rw [is] at read; cases read

end Found

/-! The store for good. -/

section Trust

variable {p : Disk} {s s' : Site} {c c' : Choice} {honest : Prop} {picks : List Choice}

/-- Live facts alone, + the rest while no barrier has failed. -/
theorem _root_.FvapiProof.Store.CrashStands.Stands.when (now : Stands False s picks p)
    (good : honest → Stands True s picks p) : Stands honest s picks p :=
  have seat : ∀ {label : String} {node : Inode}, Seat False s.root label node p →
      (honest → Seat True s.root label node p) → Seat honest s.root label node p :=
    fun now good => ⟨now.named, now.live, fun h => (good h).stays trivial,
      fun h => (good h).safe trivial⟩
  { frame :=
      { tree := now.frame.tree, parent := now.frame.parent, root := now.frame.root
        named := now.frame.named, stays := fun h => (good h).frame.stays trivial
        live := now.frame.live, safe := fun h => (good h).frame.safe trivial
        space := fun which => seat (now.frame.space which) fun h => (good h).frame.space which
        tmp := seat now.frame.tmp fun h => (good h).frame.tmp
        lock := seat now.frame.lock fun h => (good h).frame.lock
        met := now.frame.met }
    live := now.live
    stays := fun h => (good h).stays trivial
    chosen := fun c picked => ⟨fun h => ((good h).chosen c picked).file trivial,
      fun key bytes selected => by
        obtain ⟨folder, inode, lasts⟩ := (now.chosen c picked).objects key bytes selected
        have better : honest → Lasts True (s.space key.space) (shardName key) (fileName key)
            bytes.data.toList folder inode p := by
          intro h
          obtain ⟨folder', inode', lasts'⟩ := ((good h).chosen c picked).objects key bytes selected
          have same := Option.some.inj (lasts'.named.symm.trans lasts.named)
          have live := lasts'.live
          rw [same, lasts.live] at live
          obtain rfl := Option.some.inj live
          obtain rfl := Option.some.inj (lasts'.file.named.symm.trans lasts.file.named)
          exact lasts'
        exact ⟨folder, inode, lasts.named, lasts.live, lasts.kind, lasts.device,
          ⟨lasts.file.named, lasts.file.node, fun h => (better h).file.safe trivial⟩,
          fun h => (better h).shard trivial, fun h => (better h).safe trivial,
          fun h => (better h).stays trivial⟩⟩ }

/-- Two views of one store's files: what one of them knows to be there for good, is. -/
theorem _root_.FvapiProof.Store.CrashStands.Stands.trust (old : Stands True s' [c'] p)
    (now : Stands False s [c] p) (name : s'.name = s.name)
      (within : ∀ key bytes, c.objects key bytes → c'.objects key bytes) :
    Stands True s [c] p := by
  obtain ⟨parent, name', root, space, tmp, lock, found⟩ := s
  obtain ⟨parent', _, root', space', tmp', lock', found'⟩ := s'
  dsimp only at name
  subst name
  obtain rfl : parent' = parent := old.frame.parent.symm.trans now.frame.parent
  obtain rfl : root' = root := by
    have ids : root'.id = root.id := old.frame.root.symm.trans now.frame.root
    have live := old.frame.live
    dsimp only at live
    rw [ids] at live
    exact Option.some.inj (live.symm.trans now.frame.live)
  have seat : ∀ {label : String} {node' node : Inode}, Seat True root' label node' p →
      Seat False root' label node p → node' = node := by
    intro label node' node one other
    have ids := Option.some.inj (one.named.symm.trans other.named)
    have live := one.live
    rw [ids] at live
    exact Option.some.inj (live.symm.trans other.live)
  obtain rfl : space' = space := funext fun which => seat (old.frame.space which)
    (now.frame.space which)
  obtain rfl := seat old.frame.tmp now.frame.tmp
  obtain rfl := seat old.frame.lock now.frame.lock
  have frame := old.frame
  obtain ⟨_, only, named', live'⟩ := old.live
  obtain rfl := List.mem_singleton.mp only
  obtain ⟨_, only, named, live⟩ := now.live
  obtain rfl := List.mem_singleton.mp only
  have inodes := Option.some.inj (named'.symm.trans named)
  have files := live'
  rw [inodes, live] at files
  have bytes := congrArg Inode.bytes (Option.some.inj files)
  dsimp only at bytes
  refine ⟨⟨frame.tree, frame.parent, frame.root, frame.named, frame.stays, frame.live, frame.safe,
    frame.space, frame.tmp, frame.lock, now.frame.met⟩, now.live, fun _ => ?_,
    fun other inside => ?_⟩
  · refine (old.stays trivial).wider ?_
    rintro inode ⟨_, only, rfl⟩
    obtain rfl := List.mem_singleton.mp only
    exact ⟨_, List.mem_singleton.mpr rfl, inodes.symm⟩
  · obtain rfl := List.mem_singleton.mp inside
    have chosen := old.chosen _ (List.mem_singleton.mpr rfl)
    exact ⟨fun _ => by have := chosen.file trivial; rwa [inodes, ← bytes] at this,
      fun key bytes selected => chosen.objects key bytes (within key bytes selected)⟩

/-- Where nothing waits for a barrier, what is there now is there for good. -/
theorem _root_.FvapiProof.Store.CrashStands.Stands.still {next : Nat} (whole : Whole p next)
    (latest : Latest p) (ground : Ground p) (still : Still p) (sound : s.Sound)
    (now : Stands False s [c] p) : Stands True s [c] p := by
  have frame := now.frame
  obtain ⟨above, id, kind, safe⟩ := ground.above
  have root := frame.live
  have seat : ∀ {label : String} {node : Inode}, Seat False s.root label node p →
      Seat True s.root label node p := fun seat => ⟨seat.named, seat.live,
    fun _ => still.stays whole latest root sound.root seat.named rfl, fun _ => still.safe seat.live⟩
  refine ⟨⟨frame.tree, frame.parent, frame.root, frame.named, fun _ => ?_, root,
    fun _ => still.safe root, fun which => seat (frame.space which), seat frame.tmp,
    seat frame.lock, frame.met⟩, now.live, fun _ => ?_, fun other picked => ?_⟩
  · rw [← frame.parent, ← id]
    exact still.stays whole latest safe.live kind (by rw [id, frame.parent]; exact frame.named) rfl
  · obtain ⟨c, picked, named, _⟩ := now.live
    exact still.stays whole latest root sound.root named ⟨c, picked, rfl⟩
  · obtain rfl := List.mem_singleton.mp picked
    obtain ⟨_, only, _, live⟩ := now.live
    obtain rfl := List.mem_singleton.mp only
    refine ⟨fun _ => still.safe live, fun key bytes selected => ?_⟩
    obtain ⟨folder, inode, lasts⟩ := (now.chosen _ picked).objects key bytes selected
    have above := frame.space key.space
    exact ⟨folder, inode, lasts.named, lasts.live, lasts.kind, lasts.device,
      ⟨lasts.file.named, lasts.file.node, fun _ => still.safe lasts.file.node⟩,
      fun _ => still.stays whole latest above.live (sound.space key.space).1 lasts.named rfl,
      fun _ => still.safe lasts.live,
      fun _ => still.stays whole latest lasts.live lasts.kind lasts.file.named rfl⟩

end Trust

section Adopted

open Fvapi.Store (SealedRoot ObjectKey startup)
open FvapiProof.Store.CrashCalls (Kept)
open FvapiProof.Store.WriterInstalled (ceilings)
open FvapiSpec.Store (Acknowledgments AllowedRecoveredState)
open FvapiSpec.StoreModel (toLimits)

variable {hash : Fvapi.Store.Hash} {limits : Fvapi.Store.Limits} {current : Fvapi.Store.Bytes}
  {sealed : SealedRoot} {reads : List ObjectKey} {k : Kernel} {name : String} {root : Inode}
  {record : Acknowledgments} {met : Prop} {honest : Prop}

theorem opened_valid {objects : Fvapi.Store.ObjectObservations}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    (toLimits limits).Valid := by
  obtain ⟨_, _, _, _, all⟩ := FvapiProof.Store.K2Covered.startup_opened opened
  exact (FvapiProof.Store.StartupSound.reconstruct_ok all.reconstructed).limitsValid

/-- The store that an opening takes in hand: what it has found, behind the root's barrier. -/
theorem adopted (whole : Whole k.disk k.next) (latest : Latest k.disk) (ground : Ground k.disk)
    (own : k.disk.root = root.id) (live : k.disk.live.inode root.id = some root)
    (named : k.disk.live.binding k.disk.parent name = some root.id)
    (there : furnished k.disk.live root.id = true)
    (says : content k.disk.live root.id ["CURRENT"] = .bytes (toBytes current))
    (opened : startup hash limits current (seen k.disk.live root.id) = (.ok sealed, reads))
    (trust : honest → k.honest = true ∧ Shape (Convert.hash hash) record name met k.disk) :
    ∃ (s : Site) (inode : Nat), s.Sound ∧ s.name = name ∧ s.root = root ∧ s.found = k.disk.live ∧
      Stands honest s [⟨inode, sealed.current.data.toList, closureOf sealed⟩]
        (synced k root).disk := by
  obtain ⟨s, inode, sound, parent, called, same, found, stands⟩ :=
    found_stands ground.tree own live named there says opened
  have digests : (⟨inode, sealed.current.data.toList, closureOf sealed⟩ : Choice).Sound :=
    closure_named (FvapiProof.Store.WriterInstalled.startup_installed opened).live
  have closed : Kept (Stands False s [⟨inode, sealed.current.data.toList, closureOf sealed⟩]) :=
    kept_stands sound fun c picked => List.mem_singleton.mp picked ▸ digests
  have now := kept_synced closed whole live stands
  refine ⟨s, inode, sound, called, same, found, Stands.when now fun h => ?_⟩
  obtain ⟨is, shape⟩ := trust h
  have means : ∀ {s' : Site} {c : Choice}, s'.name = name → s'.Sound →
      Fit (Convert.hash hash) record c → Stands True s' [c] (synced k root).disk →
        Stands True s [⟨inode, sealed.current.data.toList, closureOf sealed⟩]
          (synced k root).disk := by
    intro s' c is' sound' fit old
    obtain ⟨state, _, means⟩ := fit.means
    obtain ⟨_, only, named', live'⟩ := old.live
    obtain rfl := List.mem_singleton.mp only
    obtain ⟨_, only, bound, file⟩ := now.live
    obtain rfl := List.mem_singleton.mp only
    have roots : s'.root.id = root.id := by
      rw [← same]; exact old.frame.root.symm.trans now.frame.root
    refine old.trust now (is'.trans called.symm) fun key bytes selected =>
      closure_within opened (means _ (opened_valid opened)) ?_ ?_ selected
    · rw [roots] at named'
      rw [same] at bound
      have inodes := Option.some.inj (named'.symm.trans bound)
      rw [inodes, file] at live'
      have bytes := congrArg Inode.bytes (Option.some.inj live')
      dsimp only at bytes
      rw [← bytes, (FvapiProof.Store.WriterInstalled.startup_current opened).1]
      rfl
    · intro key bytes selected
      have holds := (old.chosen _ (List.mem_singleton.mpr rfl)).objects key bytes selected
      have := holds_content sound' old.frame holds
      rwa [roots, synced_live] at this
  cases shape with
  | unborn _ unborn =>
    obtain ⟨_, only, bound, _⟩ := stands.live
    rw [same] at bound
    exact ((unborn.live _ named).live _ bound).elim
  | @young s' c _ sound' is' fit young =>
    have young := kept_synced (kept_young sound' fit.sound) whole live young
    have roots : s'.root = root := by
      have ids : s'.root.id = root.id := by
        rw [← same]; exact young.frame.root.symm.trans now.frame.root
      have there := young.frame.live
      rw [ids, synced_live, live] at there
      exact (Option.some.inj there).symm
    subst roots
    exact means is' sound' fit (young.covered sound'.root fun _ => is)
  | @stands s' picks sound' is' fit old =>
    have old := kept_synced (kept_stands sound' fun c picked => (fit c picked).sound) whole live old
    have roots : s'.root = root := by
      have ids : s'.root.id = root.id := by
        rw [← same]; exact old.frame.root.symm.trans now.frame.root
      have there := old.frame.live
      rw [ids, synced_live, live] at there
      exact (Option.some.inj there).symm
    subst roots
    obtain ⟨c, picked, bound, file⟩ := old.live
    rw [synced_live] at bound file
    exact means is' sound' (fit c picked)
      (old.covered sound'.root picked (fun _ => is) bound file)
  | foreign _ _ still _ =>
    exact kept_synced (kept_stands sound fun c picked => List.mem_singleton.mp picked ▸ digests)
      whole live (Stands.still whole latest ground still sound stands)

/-- Its state is one that the record lets a recovery bring back, but for a store that no process of
the history has made. -/
theorem adopted_allowed {p : Disk} (own : p.root = root.id)
    (named : p.live.binding p.parent name = some root.id)
    (there : furnished p.live root.id = true)
    (says : content p.live root.id ["CURRENT"] = .bytes (toBytes current))
    (opened : startup hash limits current (seen p.live root.id) = (.ok sealed, reads))
    (full : ceilings (toLimits limits) = toLimits limits)
    (shape : Shape (Convert.hash hash) record name met p)
    (known : record.initialized = true ∨ ¬ met) :
    AllowedRecoveredState record (toState sealed.state) := by
  have opens := opens_startup there says opened
  obtain ⟨openImage, exact'⟩ := opens_function (Convert.hash hash) (opened_valid opened) root.id
  have means : ∀ {s : Site} {c : Choice} {honest : Prop}, s.Sound → Frame honest s p →
      Fit (Convert.hash hash) record c → p.live.binding s.root.id "CURRENT" = some c.inode →
      p.live.inode c.inode = some ⟨c.inode, s.root.device, .regular, c.bytes⟩ →
      Chosen honest s c p → AllowedRecoveredState record (toState sealed.state) := by
    intro s c honest sound frame fit bound file chosen
    obtain ⟨state, allowed, means⟩ := fit.means
    have held := live_held sound frame bound file chosen
    rw [own] at held
    have other := (held_opens held (full ▸ means _ (opened_valid opened))).1
    have := ((exact' _ _).mp opens).symm.trans ((exact' _ _).mp other)
    rw [Except.ok.inj this]
    exact allowed
  cases shape with
  | unborn _ unborn =>
    obtain ⟨file, resolved, _⟩ := content_inv says
    obtain ⟨above, child, _, _, bound, _⟩ := resolve_inv resolved
    exact ((unborn.live _ named).live _ bound).elim
  | young _ sound _ fit young =>
    exact means sound young.frame fit young.named young.live young.chosen
  | stands sound _ fit stands =>
    obtain ⟨c, picked, bound, file⟩ := stands.live
    exact means sound stands.frame (fit c picked) bound file (stands.chosen c picked)
  | foreign first before _ _ =>
    rcases known with known | known
    · rw [first] at known; cases known
    · exact absurd before known

end Adopted

end FvapiProof.Store.CrashAdopt
