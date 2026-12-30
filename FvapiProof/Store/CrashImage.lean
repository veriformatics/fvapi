import FvapiSpec.StoreRecovery
import FvapiProof.Store.CrashStands
import FvapiProof.Store.SnapshotLocal
import FvapiProof.Store.SnapshotReadSource
import FvapiProof.Store.StartupWrapper

/-! U4B, B5: a store on whatever a power loss leaves opens with a state that was there (contract
`docs/contracts/U4B-native.md` § 4, O4). `Means`: what a CURRENT + the objects it selects stand for;
`Held`: an image that has them; `Stands.crash`: every image of a standing store has one of its
choices; `held_opens`: the reviewed opening of such an image. -/
namespace FvapiProof.Store.CrashImage

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreNative
open FvapiProof.Store.Formats FvapiProof.Store.Traversal
open FvapiSpec.StoreModel (toBytes fromBytes)
open FvapiProof.Store.CrashDisk FvapiProof.Store.CrashMoves FvapiProof.Store.CrashPublish
  FvapiProof.Store.CrashStore FvapiProof.Store.CrashObjects FvapiProof.Store.CrashStands

section Worlds

theorem payload_unique {kind : Kind} {one other : Fvapi.Json.Value} {bytes : Bytes}
    (first : RecordEncoding kind one bytes) (second : RecordEncoding kind other bytes) :
    one = other := by
  obtain ⟨_, left, _, is, _⟩ := first
  obtain ⟨_, right, _, also, _⟩ := second
  have same := json_decode_unique left.1 right.1
  subst same
  exact is.symm.trans also

open Classical in
/-- The world of whatever is read under each key. -/
noncomputable def worldOf (observed : ObjectObservations) : World where
  bytes := fun reference => match observed (objectKey reference) with
    | .bytes bytes => some bytes
    | _ => none
  records := fun reference => match observed (objectKey (.record reference)) with
    | .bytes bytes => if found : ∃ payload, RecordEncoding reference.kind payload bytes then
        some found.choose else none
    | _ => none

theorem source_world (observed : ObjectObservations) : SourceWorld observed (worldOf observed) where
  bytes := fun reference => by
    simp only [worldOf]
    cases observed (objectKey reference) <;> rfl
  records := fun reference payload => by
    simp only [worldOf]
    cases observed (objectKey (.record reference)) with
    | bytes bytes =>
      dsimp only
      constructor
      · intro is
        split at is
        · next found =>
          cases is
          exact ⟨bytes, rfl, found.choose_spec⟩
        · cases is
      · rintro ⟨_, same, encoding⟩
        cases same
        have found : ∃ payload, RecordEncoding reference.kind payload bytes := ⟨_, encoding⟩
        rw [dite_eq_left found]
        exact congrArg some (payload_unique found.choose_spec encoding)
    | _ => exact ⟨fun is => (by cases is), fun ⟨_, same, _⟩ => (by cases same)⟩

/-- A visit's cache agrees with the world that it visited on all it reached. -/
theorem visit_agree {hash : Hash} {observed : ObjectObservations} {world : World}
    (law : SourceWorld observed world) {root : ObjectRef} {cache : ReadCache} {value : ObjectValue}
    {reads : List ObjectKey} (visited : Visit hash observed [] root (.ok (cache, value)) reads) :
    CacheWorld cache (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache))) ∧
      SnapshotLocal.Agree world
        (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache)))
        (Reachable world [root]) := by
  obtain ⟨rank, bound, good, selected⟩ := visit_list_closed hash observed world law [root] []
    (fun _ => 0) 0 (closed_cache_empty hash _ _ [root]) [root]
    (fun reference member => Reachable.root member) cache reads
    (visit_as_list hash _ [] root _ reads visited)
  have cacheWorld : CacheWorld cache
      (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache))) := by
    simpa only [cache_roundtrip_spec] using cache_world_exact (Convert.cacheBack cache)
  have bytesAt : ∀ reference, Reachable world [root] reference → world.bytes reference =
      (Convert.world (Fvapi.Store.cacheWorld (Convert.cacheBack cache))).bytes reference := by
    intro reference reached
    obtain ⟨_, entry, found, _⟩ := closed_reachable hash observed world [root] cache rank bound
      good selected reference reached
    have aligned := good.aligned entry (cached_member cache _ entry found)
    rw [cached_some_key cache _ entry found] at aligned
    rw [law.bytes reference, aligned, cacheWorld.1 reference, found]
    rfl
  refine ⟨cacheWorld, bytesAt, fun reference reached => Option.ext fun payload => ?_⟩
  rw [law.records reference payload, cacheWorld.2 reference payload, bytesAt _ reached]
  exact exists_congr fun bytes => and_congr_right fun _ =>
    (envelope_success_exact reference.kind payload bytes).symm

/-- The reviewed opening of what a representation is read from. -/
theorem opens_ok {hash : Hash} {limits : Limits} {observed : StartupObservations} {state : State}
    {address : AddressMap} {world : World} {root : RecordRef .generation}
    {value : Fvapi.Json.Value} {bytes : Bytes} (before : observed.beforeRead = .ok ())
    (adoption : observed.adoption = .ok ()) (current : observed.current = .bytes bytes)
    (encoding : CurrentEncoding value bytes)
    (selects : field value "generation" = refValue root.erase)
    (number : numberAt value "number" = state.generation)
    (law : SourceWorld observed.objects world)
    (represents : Representation hash limits state address world root) :
    ∃ events, StartupOutcome hash limits observed (.ok state) events := by
  obtain ⟨cache, reads, listed⟩ := closure_success hash observed.objects world law _
    represents.2.2.2.2.1
  obtain ⟨_, visited⟩ := Startup.visit_list_success_single hash _ _ cache reads listed
  obtain ⟨generation, rfl⟩ := Startup.visit_record_value hash _ _ cache _ reads visited
  have agree := visit_agree law visited
  exact ⟨_, .ok before (current ▸ .bytes (.ok encoding)) selects visited
    ⟨number, address, _, agree.1, SnapshotLocal.representation_local agree.2 represents⟩ adoption⟩

end Worlds

/-- What a CURRENT + the objects it selects stand for. -/
def Means (hash : Hash) (limits : Limits) (c : Choice) (state : State) : Prop :=
  ∃ (address : AddressMap) (world : World) (root : RecordRef .generation)
    (value : Fvapi.Json.Value), Representation hash limits state address world root ∧
      CurrentEncoding value c.bytes ∧ field value "generation" = refValue root.erase ∧
      numberAt value "number" = state.generation ∧
      (∀ reference payload, world.records reference = some payload ↔
        ∃ bytes, world.bytes (.record reference) = some bytes ∧
          RecordEncoding reference.kind payload bytes) ∧
      ∀ reference, Reachable world [.record root.erase] reference → ∃ bytes,
        world.bytes reference = some (toBytes bytes) ∧
          c.objects (Convert.keyBack (objectKey reference)) bytes

/-- A file system that holds a store with this CURRENT. -/
structure Held (root : Nat) (c : Choice) (image : Image) : Prop where
  folders : ∀ name ∈ ["records", "blobs", "tmp"], ∃ node,
    image.resolve root [name] = some node ∧ node.kind = .directory
  lock : ∃ node, image.resolve root ["LOCK"] = some node ∧ node.kind = .regular
  current : ∃ node, image.resolve root ["CURRENT"] = some node ∧ node.kind = .regular ∧
    node.bytes = c.bytes
  objects : ∀ key bytes, c.objects key bytes → ∃ node,
    image.resolve root (keyComponents (Convert.key key)) = some node ∧ node.kind = .regular ∧
      node.bytes = toBytes bytes

section Resolve

variable {image : Image} {above node : Inode} {name : String}

theorem resolve_step (rest : List String) (live : image.inode above.id = some above)
    (kind : above.kind = .directory) (named : image.binding above.id name = some node.id)
    (there : image.inode node.id = some node) (device : node.device = above.device) :
    image.resolve above.id (name :: rest) = image.resolve node.id rest := by
  simp only [Image.resolve, live, kind, ↓reduceIte, named, Option.bind_some, there, device]

theorem resolve_one (live : image.inode above.id = some above) (kind : above.kind = .directory)
    (named : image.binding above.id name = some node.id) (there : image.inode node.id = some node)
    (device : node.device = above.device) : image.resolve above.id [name] = some node := by
  rw [resolve_step [] live kind named there device]
  exact there

end Resolve

theorem components_key (key : Fvapi.Store.ObjectKey) :
    keyComponents (Convert.key key) = [spaceName key.space, shardName key, fileName key] := by
  obtain ⟨space, digest⟩ := key
  cases space <;> rfl

/-! What stands on the way to a file. -/

section Paths

variable {image : Image} {root : Nat} {above node : Inode}

theorem resolve_inv {name : String} {rest : List String}
    (is : image.resolve root (name :: rest) = some node) : ∃ above child,
      image.inode root = some above ∧ above.kind = .directory ∧
      image.binding root name = some child.id ∧ image.inode child.id = some child ∧
      child.device = above.device ∧ image.resolve child.id rest = some node := by
  unfold FvapiSpec.Store.Image.resolve at is
  cases live : image.inode root with
  | none => rw [live] at is; cases is
  | some above =>
    rw [live] at is
    dsimp only at is
    split at is
    · next kind =>
      obtain ⟨id, named, is⟩ := Option.bind_eq_some_iff.mp is
      obtain ⟨child, there, is⟩ := Option.bind_eq_some_iff.mp is
      split at is
      · next device =>
        obtain rfl := (NativeKernel.inode_some there).2
        exact ⟨above, child, rfl, kind, named, there, device, is⟩
      · cases is
    · cases is

theorem content_inv {path : List String} {bytes : FvapiSpec.Store.Bytes}
    (is : content image root path = .bytes bytes) : ∃ node, image.resolve root path = some node ∧
      node.kind = .regular ∧ node.bytes = bytes := by
  unfold content at is
  cases found : image.resolve root path with
  | none => rw [found] at is; cases is
  | some node =>
    rw [found] at is
    dsimp only at is
    split at is
    · next kind => exact ⟨node, rfl, kind, by injection is⟩
    · cases is

theorem furnished_inv (is : furnished image root = true) :
    (∀ name ∈ ["records", "blobs", "tmp"], ∃ node, image.resolve root [name] = some node ∧
      node.kind = .directory) ∧
    ∃ lock, image.resolve root ["LOCK"] = some lock ∧ lock.kind = .regular := by
  have some' : ∀ {node : Option Inode} {kind : FvapiSpec.Store.NodeKind},
      (node.any fun node => node.kind == kind) = true →
        ∃ one, node = some one ∧ one.kind = kind := by
    intro node kind is
    cases node with
    | none => cases is
    | some one => exact ⟨one, rfl, by simpa using is⟩
  unfold furnished at is
  rw [Bool.and_eq_true, List.all_eq_true] at is
  exact ⟨fun name inside => some' (is.1 name inside), some' is.2⟩

/-- The one name below a directory. -/
theorem below_inv {name : String} (live : image.inode above.id = some above)
    (is : image.resolve above.id [name] = some node) : image.binding above.id name = some node.id ∧
      image.inode node.id = some node ∧ node.device = above.device := by
  obtain ⟨_, child, here, _, named, there, device, last⟩ := resolve_inv is
  rw [live] at here
  cases here
  have last : image.inode child.id = some node := last
  rw [there] at last
  cases last
  exact ⟨named, there, device⟩

/-- An object's shard + its file, below its space. -/
theorem object_inv {top : Inode} {key : Fvapi.Store.ObjectKey} {bytes : FvapiSpec.Store.Bytes}
    (named : image.binding top.id (spaceName key.space) = some above.id)
    (live : image.inode above.id = some above)
    (is : FvapiSpec.StoreNative.content image top.id (keyComponents (Convert.key key)) =
      .bytes bytes) : ∃ shard file : Inode,
      (image.binding above.id (shardName key) = some shard.id ∧
        image.inode shard.id = some shard ∧ shard.kind = .directory ∧
          shard.device = above.device) ∧
      image.binding shard.id (fileName key) = some file.id ∧ image.inode file.id = some file ∧
        file.kind = .regular ∧ file.device = shard.device ∧ file.bytes = bytes := by
  rw [components_key] at is
  obtain ⟨file, found, regular, same⟩ := content_inv is
  obtain ⟨_, space, _, _, spaced, spaceLive, _, found⟩ := resolve_inv found
  rw [named] at spaced
  rw [← Option.some.inj spaced] at spaceLive found
  obtain ⟨_, shard, here, _, sharded, shardLive, shardDevice, found⟩ := resolve_inv found
  rw [live] at here
  cases here
  obtain ⟨_, child, here, kind, filed, childLive, fileDevice, last⟩ := resolve_inv found
  rw [shardLive] at here
  cases here
  have last : image.inode child.id = some file := last
  rw [childLive] at last
  cases last
  exact ⟨shard, _, ⟨sharded, shardLive, kind, shardDevice⟩, filed, childLive, regular, fileDevice,
    same⟩

end Paths

/-- Whatever a power loss leaves of a standing store: one of its CURRENTs + all that it selects. -/
theorem stands_crash {honest : Prop} {s : Site} {picks : List Choice} {p : Disk} {image : Image}
    (sound : s.Sound) (stands : Stands honest s picks p) (yes : honest)
    (crash : CrashImage p image) : ∃ c ∈ picks, Held p.root c image := by
  have frame := stands.frame
  have live := (frame.safe yes).crash crash
  have seat : ∀ {name : String} {node : Inode}, Seat honest s.root name node p →
      node.device = s.root.device → image.resolve s.root.id [name] = some node := by
    intro name node seat device
    obtain ⟨_, named, rfl⟩ := (seat.stays yes).crash crash
    exact resolve_one live sound.root named ((seat.safe yes).crash crash) device
  obtain ⟨_, named, c, picked, rfl⟩ := (stands.stays yes).crash crash
  refine ⟨c, picked, ?_⟩
  rw [frame.root]
  refine ⟨?_, ⟨_, seat frame.lock sound.lock.2, sound.lock.1⟩, ?_, ?_⟩
  · intro name inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact ⟨_, seat (frame.space .record) (sound.space .record).2, (sound.space .record).1⟩
    · exact ⟨_, seat (frame.space .blob) (sound.space .blob).2, (sound.space .blob).1⟩
    · exact ⟨_, seat frame.tmp sound.tmp.2, sound.tmp.1⟩
  · exact ⟨_, resolve_one live sound.root named
      (((stands.chosen c picked).file yes).crash crash) rfl, rfl, rfl⟩
  · intro key bytes selected
    obtain ⟨folder, inode, lasts⟩ := (stands.chosen c picked).objects key bytes selected
    have space : image.resolve s.root.id [spaceName key.space, shardName key, fileName key] =
        some ⟨inode, (s.space key.space).device, .regular, bytes.data.toList⟩ := by
      obtain ⟨_, spaced, rfl⟩ := ((frame.space key.space).stays yes).crash crash
      have above := ((frame.space key.space).safe yes).crash crash
      rw [resolve_step _ live sound.root spaced above (sound.space key.space).2]
      obtain ⟨_, sharded, rfl⟩ := (lasts.shard yes).crash crash
      have shard := (lasts.safe yes).crash crash
      rw [resolve_step _ above (sound.space key.space).1 sharded shard lasts.device]
      obtain ⟨_, filed, rfl⟩ := (lasts.stays yes).crash crash
      exact resolve_one (node := ⟨_, _, .regular, _⟩) shard lasts.kind filed
        ((lasts.file.safe yes).crash crash) lasts.device.symm
    refine ⟨⟨inode, (s.space key.space).device, .regular, bytes.data.toList⟩, ?_, rfl, rfl⟩
    exact components_key key ▸ space

/-- The reviewed opening of a file system that holds a store: the state it stands for. -/
theorem held_opens {hash : Hash} {limits : Limits} {root : Nat} {c : Choice} {image : Image}
    {state : State} (held : Held root c image) (means : Means hash limits c state) :
    Opens hash limits root image (.ok state) ∧ SelectedImageState hash limits root image state ∧
      CommittedState state := by
  obtain ⟨address, world, reference, value, represents, encoding, selects, number, records,
    objects⟩ := means
  obtain ⟨current, resolved, regular, same⟩ := held.current
  let observed := offered root image
  have law := source_world observed.objects
  have bytesAt : ∀ ref, Reachable world [.record reference.erase] ref →
      world.bytes ref = (worldOf observed.objects).bytes ref := by
    intro ref reached
    obtain ⟨bytes, is, selected⟩ := objects ref reached
    obtain ⟨node, there, kind, content⟩ := held.objects _ bytes selected
    have key : Convert.key (Convert.keyBack (objectKey ref)) = objectKey ref := by
      cases ref <;> rfl
    rw [key] at there
    rw [is, law.bytes ref]
    simp only [observed, offered, FvapiSpec.StoreNative.content, there, kind, ↓reduceIte, content]
  have agree : SnapshotLocal.Agree world (worldOf observed.objects)
      (Reachable world [.record reference.erase]) := by
    refine ⟨bytesAt, fun ref reached => Option.ext fun payload => ?_⟩
    rw [records ref payload, law.records ref payload, bytesAt _ reached]
  have represents := SnapshotLocal.representation_local agree represents
  have before : observed.beforeRead = .ok () := by
    have there : furnished image root = true := by
      obtain ⟨lock, locked, file⟩ := held.lock
      simp only [furnished, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun name inside => ?_, by simp only [locked, Option.any_some, file, beq_self_eq_true]⟩
      obtain ⟨node, found, kind⟩ := held.folders name inside
      simp only [found, Option.any_some, kind, beq_self_eq_true]
    simp only [observed, offered, there, ↓reduceIte]
  have read : observed.current = .bytes c.bytes := by
    simp only [observed, offered, FvapiSpec.StoreNative.content, resolved, regular, ↓reduceIte,
      same]
  refine ⟨opens_ok before rfl read encoding selects number law represents,
    ⟨held.folders, held.lock, current, value, reference, address, worldOf observed.objects,
      resolved, regular, same ▸ encoding, selects, number, ⟨?_, ?_⟩, represents⟩, represents.2.1⟩
  · intro ref _
    rw [law.bytes ref]
    have path : keyComponents (objectKey ref) = objectComponents ref := by cases ref <;> rfl
    simp only [observed, offered, FvapiSpec.StoreNative.content, path]
    cases image.resolve root (objectComponents ref) with
    | none => rfl
    | some node =>
      by_cases kind : node.kind = .regular <;> simp only [Option.bind_some, kind, ↓reduceIte]
  · intro ref payload
    rw [law.records ref payload]
    exact exists_congr fun bytes => and_congr_right fun _ =>
      (envelope_success_exact ref.kind payload bytes).symm

/-- A standing store recovers from every power loss, with a state that its record allows. -/
theorem stands_recover {hash : Hash} {limits : Limits} {honest : Prop} {s : Site}
    {picks : List Choice} {p : Disk} {record : Acknowledgments}
    {openImage : Image → Except ReadError State}
    (opens : ∀ image result, Opens hash limits p.root image result → openImage image = result)
    (sound : s.Sound) (stands : Stands honest s picks p) (yes : honest)
    (means : ∀ c ∈ picks, ∃ state, Means hash limits c state ∧ AllowedRecoveredState record state) :
    HealthyRecovery hash limits openImage record p := by
  intro _ image crash
  obtain ⟨c, picked, held⟩ := stands_crash sound stands yes crash
  obtain ⟨state, means, allowed⟩ := means c picked
  obtain ⟨opened, selected, committed⟩ := held_opens held means
  exact ⟨state, opens image _ opened, selected, committed, allowed⟩

end FvapiProof.Store.CrashImage
