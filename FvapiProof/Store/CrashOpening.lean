import FvapiProof.Store.CrashReplace
import FvapiProof.Store.CrashShelf

open private Fvapi.Store.ModelIO.joined Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.calls
  from Fvapi.Store.ModelIO
open private Fvapi.Store.Held.longest Fvapi.Store.Held.unfit from Fvapi.Store.Held

/-! U4B, B5: an opening of the store from its first call to its last (contract
`docs/contracts/U4B-native.md` § 4, O4 + O6): it changes no name, and a root that it opens is the
one the reviewed opening finds in the files as they stand. -/
namespace FvapiProof.Store.CrashOpening

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel content keyComponents)
open FvapiSpec.Store.Formats (Convert.key Convert.sourceBack)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashPath FvapiProof.Store.CrashTemp FvapiProof.Store.CrashObjects
  FvapiProof.Store.CrashReach FvapiProof.Store.CrashSuspended FvapiProof.Store.CrashShelf

/-- One of the root's directories opened + told apart. -/
def entered (name : String) : List Instruction :=
  [.before (.openDirectory name name name), .before (.stat name .directory)]

section Directories

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  [Quiet ask] {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {root : FvapiSpec.Store.Inode} {top : Open}

theorem space_keeps {t : List Open} {k : Kernel} (closed : Kept I)
    (footing : Footing I t root) (shelf : Shelf k.disk.live root top t) {name : String}
    (inside : name ∈ spaces)
    (there : sick ∨ Roomy k.disk.live root name)
    {m : MachineOf Held} (at' : At I m k t) (first : m.primaryError = none)
    (head : m.program = entered name ++ rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (o : Open)
      (node : FvapiSpec.Store.Inode), k'.disk = k.disk → k'.honest = k.honest →
      work m' = work m → m'.program = rest → o.slot = name →
      Folder k.disk.live (t ++ [o]) name o node →
      k.disk.live.binding root.id name = some node.id → node.device = root.device →
      Shelf k.disk.live root top (t ++ [o]) → At I m' k' (t ++ [o]) →
      Keeps hash sick ask (Good I) done m' k') : Keeps hash sick ask (Good I) done m k := by
  obtain ⟨component, dollar, some', plain, alone⟩ := spaces_plain inside
  have up : name ≠ "$parent" := alone ▸ (joined_plain (parent := "") dollar component.1).2.2
  have asks := shelf.above.asks_directory (slot := name) (role := name) at'.table component dollar
  rw [alone] at asks
  have other : name ≠ "lock" := by
    rintro rfl
    exact absurd inside (by decide)
  refine reach_keeps closed (.inl rfl) (shelf.above.below at') (component_iff.mpr component)
    (mode := .directory) (.plain other other) (.inl (footing.guard.inner at' (shelf.above.below at')
      (footing.inner _ at'.holds) rfl)) (by
        rcases there with ill | ⟨node, named, live, kind, near⟩
        · exact .inl ill
        · exact .inr ⟨node, named, live, kind, by rw [kind]; decide, by rw [kind]; rfl,
            fun id file facts told => .inr (.inr (by
              rw [told, near]; exact shelf.device.more (by rw [plain]; exact some')))⟩) at' head
    first asks ?_
  intro m1 id file node facts named live kind device _ onside work1 program1 at1
  have nodeDevice : node.device = root.device := device.symm.trans
    (onside_device onside (by rw [plain]; exact some') (by rw [plain]; exact up) shelf.device)
  exact next m1 _ _ node rfl rfl work1 program1 rfl ⟨by simp, rfl, kind, live⟩ named
    nodeDevice (shelf.more inside rfl plain rfl kind live named nodeDevice) at1

/-- Such directories as are not open yet. -/
theorem spaces_keeps (closed : Kept I) : ∀ (names : List String) {m : MachineOf Held}
    {k : Kernel} {t : List Open}, (∀ name ∈ names, name ∈ spaces) → Footing I t root →
    Shelf k.disk.live root top t → sick ∨ (∀ name ∈ names, Roomy k.disk.live root name) →
    At I m k t →
    m.primaryError = none → m.program = names.flatMap entered ++ rest →
    (∀ (m' : MachineOf Held) (k' : Kernel) (t' : List Open), k'.disk = k.disk →
      k'.honest = k.honest → Shelf k.disk.live root top t' → Grown k.disk.live root.id t t' →
      (∀ name, name ∈ names ∨ (t.reverse.find? (·.slot == name)).isSome →
        (t'.reverse.find? (·.slot == name)).isSome) →
      (∀ path, path ∉ spaces →
        t'.reverse.find? (·.path == path) = t.reverse.find? (·.path == path)) →
      work m' = work m → m'.program = rest → At I m' k' t' → Keeps hash sick ask
        (Good I) done m' k') →
    Keeps hash sick ask (Good I) done m k
  | [], m, k, t, _, _, shelf, _, at', _, head, next =>
    next m k t rfl rfl shelf .none
      (fun _ has => has.resolve_left List.not_mem_nil) (fun _ _ => rfl) rfl head at'
  | name :: names, m, k, t, inside, footing, shelf, there, at', first, head, next => by
    refine space_keeps closed footing shelf (inside name List.mem_cons_self)
      (there.imp_right fun there => there name List.mem_cons_self) at' first
      (rest := names.flatMap entered ++ rest) (by rw [head]; simp) ?_
    intro m1 k1 o node disk1 honest1 work1 program1 slot1 folder1 named1 _ shelf1 at1
    have found1 := List.find?_some folder1.latest
    have path1 : o.path = name := (beq_iff_eq.mp found1).trans
      (spaces_plain (inside name List.mem_cons_self)).2.2.2.1
    refine spaces_keeps closed names (fun name inner => inside name (List.mem_cons_of_mem _ inner))
      (footing.more fun _ => List.mem_append_left _) (by rw [disk1]; exact shelf1)
      (by rw [disk1]; exact there.imp_right fun there name inner =>
        there name (List.mem_cons_of_mem _ inner)) at1
      ((work_of work1 MachineOf.primaryError fun _ => rfl).trans first) program1 ?_
    intro m2 k2 t2 disk2 honest2 shelf2 grown2 has beside work2 program2 at2
    refine next m2 k2 t2 (disk2.trans disk1) (honest2.trans honest1)
      (by rw [disk1] at shelf2; exact shelf2) ((Grown.one (inside name List.mem_cons_self)
        (by rw [folder1.inode]; exact named1)).trans (by rw [disk1] at grown2; exact grown2))
      (fun other was => ?_)
      (fun path other => (beside path other).trans (by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons,
          show (o.path == path) = false by
            rw [path1, beq_eq_false_iff_ne]
            exact fun same => other (same ▸ inside name List.mem_cons_self)]))
      (work2.trans work1) program2 at2
    refine has other ?_
    rcases was with inner | known
    · rcases List.mem_cons.mp inner with rfl | inner
      · exact .inr (by simp [slot1])
      · exact .inl inner
    · refine .inr ?_
      rw [List.reverse_append]
      show (([o] ++ t.reverse).find? _).isSome
      rw [List.find?_append]
      cases ([o].find? _) with
      | some => rfl
      | none => exact known

end Directories

/-! The loop over the objects that the opening asks for. -/

/-- An opening that has read `index` of what there is to read, on its way to the whole of it. -/
structure Tracks (hash : Hash) (limits : Limits) (current : Bytes)
    (index : Std.HashMap ObjectKey SourceRead) (suspended : Option StartupSuspended)
    (observed : ObjectObservations) : Prop where
  agrees : Agrees (fun key => index[key]?) observed
  follows : ∀ s, suspended = some s → s.root.kind = .generation ∧
    s.target hash limits observed = startup hash limits current observed

/-- An object's file read through its shard. -/
def fetched (key : ObjectKey) : List Instruction :=
  [.before (.openDirectory (Fvapi.Store.ModelIO.joined (spaceName key.space) (shardName key))
      "read_shard" (if key.space = .record then "record_shard" else "blob_shard")),
    .before (.stat "read_shard" .directory),
    .before (.openRead (objectPath key) "selected" "object_final"),
    .before (.stat "selected" .regular), .before (.read "selected"), .captureObject key,
    .before (.close "selected"), .before (.close "read_shard")]

/-- What is left once the root is known. -/
def adopting (sealed : SealedRoot) : List Instruction :=
  [.phase "open.validated", .before (.syncDirectory "$root" "root"),
    .adopt ⟨sealed.reference.digest, sealed.reference.bytes⟩ sealed.state.generation,
    .phase "open.adopted"]

section Startup

variable {hash : Hash} {m m' : MachineOf Held} {limits : Limits} {current : Bytes}
  {index : Std.HashMap ObjectKey SourceRead} {suspended : Option StartupSuspended}
  {observed : ObjectObservations}

theorem shard_path {key : ObjectKey} (named : Named key) : parentPath (objectPath key) =
    Fvapi.Store.ModelIO.joined (spaceName key.space) (shardName key) := by
  have component := hex_component named.file (by decide)
  rw [objectPath_joined, parentPath_joined component.2.2.2.1 component.1]

theorem waits_named {acquired : ObjectKey → Option SourceRead} {key : ObjectKey}
    {state : TraversalState} (waits : Waits acquired key state) : Named key := by
  obtain ⟨reference, _, _, valid, rfl, _⟩ := waits
  cases reference <;> exact valid.1

/-- One turn of the loop: the next object to read, or the root. -/
theorem startup_ran (tracks : Tracks hash limits current index suspended observed)
    (is : m.acquisition = some ⟨limits, current, index, suspended⟩)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m .startupNext = .ok m') :
    (∃ key s, Waits (fun key => index[key]?) key s.traversal ∧
      Tracks hash limits current index (some s) observed ∧ m' = { m with
        program := (if (description m (spaceName key.space)).isOk then []
            else entered (spaceName key.space)) ++ fetched key ++ .startupNext :: m.program
        acquisition := some ⟨limits, current, index, some s⟩ }) ∨
    ∃ sealed reads, startup hash limits current observed = (.ok sealed, reads) ∧ m' = { m with
      openedRoot := some sealed
      acquisition := none
      program := (spaces.filter fun name => ¬ (description m name).isOk).flatMap entered ++
        adopting sealed ++ m.program } := by
  unfold Fvapi.Store.ModelIO.action at ran
  dsimp only at ran
  rw [is] at ran
  dsimp only at ran
  rw [show @World.hash Held (Held.world hash) = hash from rfl] at ran
  have need : ∀ {key s}, Waits (fun key => index[key]?) key s.traversal →
      s.root.kind = .generation →
      s.target hash limits observed = startup hash limits current observed →
      ∀ {made : MachineOf Held}, m' = made → made = { m with
        program := (if (description m (spaceName key.space)).isOk then []
            else entered (spaceName key.space)) ++ fetched key ++ .startupNext :: m.program
        acquisition := some ⟨limits, current, index, some s⟩ } →
      ∃ key s, Waits (fun key => index[key]?) key s.traversal ∧
        Tracks hash limits current index (some s) observed ∧ m' = { m with
          program := (if (description m (spaceName key.space)).isOk then []
              else entered (spaceName key.space)) ++ fetched key ++ .startupNext :: m.program
          acquisition := some ⟨limits, current, index, some s⟩ } := by
    intro key s waits kind same made out here
    exact ⟨key, s, waits, ⟨tracks.agrees, fun s' found => by cases found; exact ⟨kind, same⟩⟩,
      out.trans here⟩
  cases sus : suspended with
  | none =>
    rw [sus] at ran
    dsimp only at ran
    rw [FvapiProof.Store.Opening.openingBegin_eq] at ran
    have sound := startupBegin_sound hash limits current (fun key => index[key]?) observed
      tracks.agrees
    cases step : startupBegin hash limits current (fun key => index[key]?) with
    | need key s =>
      rw [step] at ran sound
      dsimp only at ran
      have waits := begin_waits step
      refine .inl (need waits (FvapiProof.Store.Opening.begin_root step) sound.2
        (Except.ok.inj ran).symm ?_)
      rw [shard_path (waits_named waits)]
      obtain ⟨space, digest⟩ := key
      cases space <;> exact congrArg (fun program : List Instruction => ({ m with
        program, acquisition := some ⟨limits, current, index, some s⟩ } : MachineOf Held))
        (by simp only [List.append_assoc]; rfl)
    | done result =>
      obtain ⟨out, reads⟩ := result
      rw [step] at ran sound
      dsimp only at ran
      cases out with
      | error => cases ran
      | ok sealed => exact .inr ⟨sealed, reads, sound.symm, (Except.ok.inj ran).symm⟩
  | some s0 =>
    rw [sus] at ran
    dsimp only at ran
    obtain ⟨kind, follows⟩ := tracks.follows s0 sus
    rw [FvapiProof.Store.Opening.openingResume_eq hash limits _ kind] at ran
    have sound := startupResume_sound hash limits (fun key => index[key]?) observed
      tracks.agrees s0
    cases step : startupResume hash limits (fun key => index[key]?) s0 with
    | need key s =>
      rw [step] at ran sound
      dsimp only at ran
      have waits := resume_waits step
      refine .inl (need waits (FvapiProof.Store.Opening.resume_root step ▸ kind)
        (sound.2.trans follows) (Except.ok.inj ran).symm ?_)
      rw [shard_path (waits_named waits)]
      obtain ⟨space, digest⟩ := key
      cases space <;> exact congrArg (fun program : List Instruction => ({ m with
        program, acquisition := some ⟨limits, current, index, some s⟩ } : MachineOf Held))
        (by simp only [List.append_assoc]; rfl)
    | done result =>
      obtain ⟨out, reads⟩ := result
      rw [step] at ran sound
      dsimp only at ran
      cases out with
      | error => cases ran
      | ok sealed =>
        exact .inr ⟨sealed, reads, (sound.trans follows).symm, (Except.ok.inj ran).symm⟩

/-- Over the files of a store that opens, a turn does not fail. -/
theorem startup_runs {sealed : SealedRoot} {reads : List ObjectKey} {error : FailureOf Held}
    (tracks : Tracks hash limits current index suspended observed)
    (is : m.acquisition = some ⟨limits, current, index, suspended⟩)
    (opens : startup hash limits current observed = (.ok sealed, reads)) :
    @Fvapi.Store.ModelIO.action Held (Held.world hash) m .startupNext ≠ .error error := by
  intro broke
  unfold Fvapi.Store.ModelIO.action at broke
  dsimp only at broke
  rw [is] at broke
  dsimp only at broke
  rw [show @World.hash Held (Held.world hash) = hash from rfl] at broke
  cases sus : suspended with
  | none =>
    rw [sus] at broke
    dsimp only at broke
    rw [FvapiProof.Store.Opening.openingBegin_eq] at broke
    have sound := startupBegin_sound hash limits current (fun key => index[key]?) observed
      tracks.agrees
    cases step : startupBegin hash limits current (fun key => index[key]?) with
    | need key s =>
      rw [step] at broke
      cases broke
    | done result =>
      rw [step] at broke sound
      have sound : result = startup hash limits current observed := sound
      rw [sound, opens] at broke
      cases broke
  | some s0 =>
    rw [sus] at broke
    dsimp only at broke
    obtain ⟨kind, follows⟩ := tracks.follows s0 sus
    rw [FvapiProof.Store.Opening.openingResume_eq hash limits _ kind] at broke
    have sound := startupResume_sound hash limits (fun key => index[key]?) observed
      tracks.agrees s0
    cases step : startupResume hash limits (fun key => index[key]?) s0 with
    | need key s =>
      rw [step] at broke
      cases broke
    | done result =>
      rw [step] at broke sound
      have sound : result = s0.target hash limits observed := sound
      rw [sound, follows, opens] at broke
      cases broke

/-- An object that is too long for its reference ends the opening at the next turn. -/
theorem object_doomed {s : StartupSuspended} {reference : ObjectRef} {tasks : List VisitTask}
    {bytes : Bytes} (is : m.acquisition = some ⟨limits, current, index, some s⟩)
    (stands : s.traversal.tasks = .enter reference :: tasks) (valid : reference.Valid)
    (new : s.traversal.cache.find? (objectKey reference) = none)
    (has : index[objectKey reference]? = some (.bytes bytes))
    (wrong : bytes.size ≠ reference.bytes) :
    @Fvapi.Store.ModelIO.action Held (Held.world hash) m .startupNext ≠ .ok m' := by
  intro ran
  unfold Fvapi.Store.ModelIO.action at ran
  dsimp only at ran
  rw [is] at ran
  dsimp only at ran
  obtain ⟨error, reads, ends⟩ := wrong_length (hash := hash) (limits := limits)
    (acquired := fun key => index[key]?) stands valid new has wrong
  rw [show @World.hash Held (Held.world hash) = hash from rfl, ends] at ran
  cases ran

/-- So does a CURRENT that is too long. -/
theorem current_doomed (is : m.acquisition = some ⟨limits, .empty, index, none⟩) :
    @Fvapi.Store.ModelIO.action Held (Held.world hash) m .startupNext ≠ .ok m' := by
  intro ran
  unfold Fvapi.Store.ModelIO.action at ran
  dsimp only at ran
  rw [is] at ran
  dsimp only at ran
  obtain ⟨error, ends⟩ := no_current (hash := hash) (limits := limits)
    (acquired := fun key => index[key]?)
  rw [show @World.hash Held (Held.world hash) = hash from rfl, ends] at ran
  cases ran

end Startup

/-! How many objects there are to read. -/

section Unread

variable {live : FvapiSpec.Store.Image} {root : Nat} {key : ObjectKey}
  {index : Std.HashMap ObjectKey SourceRead}

theorem seen_bytes {bytes : Bytes} (is : seen live root key = .bytes bytes) :
    content live root (keyComponents (Convert.key key)) =
      .bytes (FvapiSpec.StoreModel.toBytes bytes) :=
  (FvapiProof.Store.Formats.source_roundtrip_spec _).symm.trans
    (congrArg FvapiSpec.Store.Formats.Convert.source is)

/-- Every object that two of the image's names spell. -/
def shelved (live : FvapiSpec.Store.Image) : List ObjectKey :=
  live.bindings.flatMap fun one => live.bindings.flatMap fun two =>
    [⟨.record, ⟨one.name ++ two.name⟩⟩, ⟨.blob, ⟨one.name ++ two.name⟩⟩]

private theorem spelled {parent id : Nat} {name : String}
    (named : live.binding parent name = some id) : ∃ one ∈ live.bindings, one.name = name := by
  obtain ⟨one, there, _⟩ := Option.map_eq_some_iff.mp named
  have is := List.find?_some there
  simp only [Bool.and_eq_true, beq_iff_eq] at is
  exact ⟨one, List.mem_of_find?_eq_some there, is.2⟩

/-- One that is there is one of them. -/
theorem shelved_object {bytes : FvapiSpec.Store.Bytes}
    (says : content live root (keyComponents (Convert.key key)) = .bytes bytes) :
    key ∈ shelved live := by
  rw [CrashImage.components_key] at says
  obtain ⟨_, found, _⟩ := CrashImage.content_inv says
  obtain ⟨_, _, _, _, _, _, _, found⟩ := CrashImage.resolve_inv found
  obtain ⟨_, _, _, _, first, _, _, found⟩ := CrashImage.resolve_inv found
  obtain ⟨_, _, _, _, second, _⟩ := CrashImage.resolve_inv found
  obtain ⟨one, first, head⟩ := spelled first
  obtain ⟨two, second, tail⟩ := spelled second
  have whole : one.name ++ two.name = key.digest.hex := by
    rw [head, tail]
    unfold shardName fileName
    rw [← String.ofList_append, List.take_append_drop, String.ofList_toList]
  refine List.mem_flatMap.mpr ⟨one, first, List.mem_flatMap.mpr ⟨two, second, ?_⟩⟩
  rw [whole]
  obtain ⟨space, digest⟩ := key
  cases space
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

/-- As many as an opening has not read yet. -/
def unread (live : FvapiSpec.Store.Image) (index : Std.HashMap ObjectKey SourceRead) : Nat :=
  (shelved live).countP fun key => !index.contains key

theorem unread_less {source : SourceRead} (inside : key ∈ shelved live)
    (new : index.contains key = false) :
    unread live (index.insert key source) < unread live index := by
  obtain ⟨before, after, is⟩ := List.append_of_mem inside
  have less : ∀ keys : List ObjectKey,
      (keys.countP fun other => !(index.insert key source).contains other) ≤
        keys.countP fun other => !index.contains other := fun keys =>
    List.countP_mono_left fun other _ left => by
      simp only [Std.HashMap.contains_insert, Bool.not_eq_true', Bool.or_eq_false_iff] at left ⊢
      exact left.2
  have one := less before
  have two := less after
  unfold unread
  rw [is, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons]
  simp only [Std.HashMap.contains_insert_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, new,
    Bool.not_false]
  omega

end Unread

/-- A store that the shipped opening opens: its directories + its lock, its CURRENT, all that this
one selects. -/
structure Openable (hash : Hash) (limits : Limits) (live : FvapiSpec.Store.Image) (root : Nat)
    (current : Bytes) : Prop where
  furnished : FvapiSpec.StoreNative.furnished live root = true
  says : content live root ["CURRENT"] = .bytes (FvapiSpec.StoreModel.toBytes current)
  opens : ∃ sealed reads, startup hash limits current (seen live root) = (.ok sealed, reads)

section Loop

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  [Quiet ask] {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {root : FvapiSpec.Store.Inode} {top : Open} {limits : Limits}
  {current : Bytes}

/-- An object read whole takes the opening one step further. -/
theorem Tracks.reads {index : Std.HashMap ObjectKey SourceRead} {s : StartupSuspended}
    {live : FvapiSpec.Store.Image} {key : ObjectKey} {buffer : Bytes}
    {file : List UInt8} (tracks : Tracks hash limits current index (some s) (seen live root.id))
    (says : content live root.id (keyComponents (Convert.key key)) = .bytes file)
    (whole : buffer.data.toList = file) :
    Tracks hash limits current (index.insert key (.bytes buffer)) (some s) (seen live root.id) := by
  refine ⟨fun other source found => ?_, tracks.follows⟩
  dsimp only at found
  rw [Std.HashMap.getElem?_insert] at found
  split at found
  · next same =>
    cases found
    rw [← eq_of_beq same]
    unfold seen
    rw [says, ← whole]
    exact congrArg SourceRead.bytes (FvapiSpec.StoreModel.bytesRoundTrip buffer)
  · exact tracks.agrees other source found

/-- The loop, to the root or to the end of the run. -/
theorem loop_keeps (closed : Kept I) {m : MachineOf Held} {k : Kernel} {t : List Open}
    {index : Std.HashMap ObjectKey SourceRead} {suspended : Option StartupSuspended}
    (footing : Footing I t root) (shelf : Shelf k.disk.live root top t)
    (ready : sick ∨ Openable hash limits k.disk.live root.id current) (at' : At I m k t)
    (idle : Idle m) (is : m.acquisition = some ⟨limits, current, index, suspended⟩)
    (tracks : Tracks hash limits current index suspended (seen k.disk.live root.id))
    (head : m.program = .startupNext :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (t' : List Open) (sealed : SealedRoot)
      (reads : List ObjectKey), k'.disk = k.disk → k'.honest = k.honest →
      Shelf k.disk.live root top t' → Grown k.disk.live root.id t t' →
      startup hash limits current (seen k.disk.live root.id) = (.ok sealed, reads) →
      bare m' = bare { m with openedRoot := some sealed } → Idle m' → m'.acquisition = none →
      m'.program = (spaces.filter fun name => ¬ (description m' name).isOk).flatMap entered ++
        adopting sealed ++ rest → At I m' k' t' → Keeps hash sick ask (Good I) done m' k') :
    Keeps hash sick ask (Good I) done m k := by
  obtain ⟨left, few⟩ : ∃ left, unread k.disk.live index ≤ left := ⟨_, Nat.le_refl _⟩
  induction left using Nat.strongRecOn generalizing m k t index suspended with
  | ind left ih =>
  refine inner_keeps head (fun _ _ _ _ h => by cases h) ⟨_, at'⟩ (fun _ _ broke =>
    ready.elim (fun h => h) fun ready =>
      let ⟨_, _, opens⟩ := ready.opens
      absurd broke (startup_runs (m := { m with program := rest }) tracks is opens)) fun m1 ran =>
        ?_
  rcases startup_ran (m := { m with program := rest }) tracks is ran with
    ⟨key, s, waits, tracks1, made⟩ | ⟨sealed, reads, opened, made⟩
  · have named := waits_named waits
    obtain ⟨reference, tasks, stands, valid, same, new, unasked⟩ := waits
    have new' : index.contains key = false := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, show index[key]? = none from unasked]
      rfl
    have there : sick ∨ ∃ bytes : Bytes, content k.disk.live root.id
        (keyComponents (Convert.key key)) = .bytes (FvapiSpec.StoreModel.toBytes bytes) ∧
          bytes.size = reference.bytes := ready.imp_right fun ready => by
      obtain ⟨_, _, opens⟩ := ready.opens
      obtain ⟨bytes, is, size⟩ := wanted_there stands valid (by rw [same]; exact new)
        ((tracks1.follows s rfl).2.trans opens)
      rw [same] at is
      exact ⟨bytes, seen_bytes is, size⟩
    have at1 : At I m1 k t := ⟨at'.whole, at'.holds, by
      rw [made]; exact at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩
    have idle1 : Idle m1 := by
      rw [made]; exact ⟨⟨idle.free.first, idle.free.drawing, idle.free.single⟩, idle.single⟩
    have bare1 : bare m1 = bare m := by rw [made]; rfl
    have is1 : m1.acquisition = some ⟨limits, current, index, some s⟩ := by rw [made]
    have go : ∀ (m2 : MachineOf Held) (k2 : Kernel) (t2 : List Open) (o : Open)
        (above : FvapiSpec.Store.Inode), k2.disk = k.disk → k2.honest = k.honest →
        Grown k.disk.live root.id t t2 → Shelf k.disk.live root top t2 →
        Folder k.disk.live t2 (spaceName key.space) o above →
        k.disk.live.binding root.id (spaceName key.space) = some above.id →
        above.device = root.device → work m2 = work m1 →
        m2.program = fetched key ++ .startupNext :: rest → At I m2 k2 t2 →
        Keeps hash sick ask (Good I) done m2 k2 := by
      intro m2 k2 t2 o above disk2 honest2 grown2 shelf2 folder named2 device work2 program2 at2
      have footing2 := footing.more grown2.old
      have is2 : m2.acquisition = some ⟨limits, current, index, some s⟩ :=
        (work_of work2 MachineOf.acquisition fun _ => rfl).trans is1
      have long : Fvapi.Store.Held.longest m2 "selected" = some reference.bytes := by
        unfold Fvapi.Store.Held.longest
        simp [is2, stands]
      refine object_keeps closed (by rw [disk2]; exact shelf2) named (by rw [disk2]; exact folder)
        (by rw [disk2]; exact named2) device footing2 (by split <;> decide) at2 (idle1.work work2)
        is2 long new' (there.imp_right fun ⟨_, says, _⟩ => ⟨_, by rw [disk2]; exact says⟩)
        program2 ?_
      intro m3 k3 buffer file disk3 honest3 says took bare3 idle3 is3 program3 at3
      rw [disk2] at disk3 says
      have bare30 : bare m3 = bare m :=
        bare3.trans ((bare_core (core_work work2)).trans bare1)
      rcases took with whole | ⟨wrong, long3⟩
      · have fewer : unread k3.disk.live (index.insert key (.bytes buffer)) < left := by
          rw [disk3]
          exact Nat.lt_of_lt_of_le (unread_less (shelved_object says) new') few
        refine ih _ fewer footing2 (by rw [disk3]; exact shelf2) (by rw [disk3]; exact ready) at3
          idle3 is3 (by rw [disk3]; exact tracks1.reads says whole) program3 ?_ (Nat.le_refl _)
        intro m4 k4 t4 sealed reads disk4 honest4 shelf4 grown4 opened4 bare4 idle4 none4
          program4 at4
        rw [disk3] at disk4 shelf4 grown4 opened4
        exact next m4 k4 t4 sealed reads disk4
          (honest4.trans (honest3.trans honest2)) shelf4 (grown2.trans grown4) opened4
          (bare4.trans (congrArg (fun m : MachineOf Held =>
            { m with openedRoot := some sealed }) bare30)) idle4 none4 program4 at4
      · refine inner_keeps program3 (fun _ _ _ _ h => by cases h) ⟨_, at3⟩ (fun _ _ _ => ?_)
          fun m4 ran4 => absurd ran4 (object_doomed (reference := reference) (m := { m3 with
            program := rest }) is3 stands valid (by rw [same]; exact new) (by
              rw [same]; exact Std.HashMap.getElem?_insert_self) wrong)
        rcases there with ill | ⟨bytes, also, size⟩
        · exact ill
        · rw [says] at also
          have same : file.bytes = FvapiSpec.StoreModel.toBytes bytes := by injection also
          have length : (FvapiSpec.StoreModel.toBytes bytes).length = bytes.size :=
            Array.length_toList
          rw [same] at long3
          omega
    have program1 := congrArg MachineOf.program made
    dsimp only at program1
    rcases shelf.known _ (spaceName_spaces key.space) with none' | ⟨o, above, found, folder,
      named2, device⟩
    · have shut : (description { m with program := rest } (spaceName key.space)).isOk = false :=
        (Shelf.told (m := m) at'.table _).trans (by rw [none']; rfl)
      rw [shut] at program1
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] at program1
      refine space_keeps closed footing shelf (spaceName_spaces _) (ready.imp_right fun ready =>
        shelf.there ready.furnished (spaceName_spaces _)) at1 idle1.free.first program1 ?_
      intro m2 k2 o above disk2 honest2 work2 program2 _ folder2 named2 device2 shelf2 at2
      exact go m2 k2 _ o above disk2 honest2 (.one (spaceName_spaces _)
        (by rw [folder2.inode]; exact named2)) shelf2 folder2 named2 device2 work2 program2 at2
    · have open' : (description { m with program := rest } (spaceName key.space)).isOk = true :=
        (Shelf.told (m := m) at'.table _).trans (by rw [found]; rfl)
      rw [open'] at program1
      simp only [↓reduceIte, List.nil_append] at program1
      exact go m1 k t o above rfl rfl .none shelf folder named2 device rfl program1 at1
  · refine next m1 k t sealed reads rfl rfl shelf .none opened
      (by rw [made]; rfl) ?_ (by rw [made]) (by rw [made]; rfl) ⟨at'.whole, at'.holds, ?_⟩
    · rw [made]; exact ⟨⟨idle.free.first, idle.free.drawing, idle.free.single⟩, idle.single⟩
    · rw [made]; exact at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl

/-- From the root to the run's end: the directories not open yet, the root's barrier, the
adoption. -/
theorem adopt_keeps (closed : Kept I) {k : Kernel} {t : List Open} (footing : Footing I t root)
    (shelf : Shelf k.disk.live root top t)
    (whole : sick ∨ FvapiSpec.StoreNative.furnished k.disk.live root.id = true)
    {sealed : SealedRoot} {m : MachineOf Held} (at' : At I m k t) (idle : Idle m)
    (head : m.program = (spaces.filter fun name => ¬ (description m name).isOk).flatMap entered ++
      adopting sealed ++ rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (t' : List Open),
      k'.disk = (synced k root).disk → k'.honest = k.honest → Shelf k.disk.live root top t' →
      Grown k.disk.live root.id t t' →
      (∀ name ∈ spaces, (t'.reverse.find? (·.slot == name)).isSome) →
      core m' = core { m with installed := true } → Idle m' → m'.program = rest → At I m' k' t' →
      Keeps hash sick ask (Good I) done m' k') : Keeps hash sick ask (Good I) done m k := by
  refine spaces_keeps closed _ (fun name inner => (List.mem_filter.mp inner).1) footing shelf
    (whole.imp_right fun whole name inner => shelf.there whole (List.mem_filter.mp inner).1) at'
    idle.free.first (rest := adopting sealed ++ rest) (by rw [head, List.append_assoc]) ?_
  intro m1 k1 t1 disk1 honest1 shelf1 grown1 has _ work1 program1 at1
  have all : ∀ name ∈ spaces, (t1.reverse.find? (·.slot == name)).isSome := by
    intro name inside
    refine has name ?_
    cases known : (description m name).isOk with
    | true => exact .inr (by rw [← Shelf.told at'.table name]; exact known)
    | false => exact .inl (List.mem_filter.mpr ⟨inside, by simp [known]⟩)
  have idle1 := idle.work work1
  refine hook_keeps (.phase (by decide)) program1 ⟨_, at1⟩ fun m2 plain2 program2 _ => ?_
  have at2 := at1.same plain2
  have idle2 := idle1.plain plain2
  have inside : top ∈ t1 :=
    List.mem_reverse.mp (List.mem_of_find?_eq_some shelf1.above.latest)
  have there : k1.node top.file = some root :=
    at1.node inside (by rw [disk1, shelf1.above.inode]; exact shelf1.above.live)
  refine sync_keeps closed (.inr ⟨_, _, rfl⟩) there (.inr shelf1.above.kind)
    (.inl ((footing.guard.more grown1.old).guarded at2)) at2 program2
    idle2.free.first (CrashReplace.ask_root at2 shelf1.above.latest) ?_
  intro m3 plain3 program3 at3
  have idle3 := idle2.plain plain3
  refine step_keeps program3 (fun _ _ _ _ h => by cases h) ⟨_, at3⟩
    (m' := { m3 with program := .phase "open.adopted" :: rest, installed := true }) rfl ?_
  generalize is : ({ m3 with program := .phase "open.adopted" :: rest, installed := true } :
    MachineOf Held) = m4
  have made := is.symm
  have at4 : At I m4 _ t1 := ⟨at3.whole, at3.holds, by
    rw [made]; exact at3.table.keeps rfl rfl rfl rfl at3.table.buffers rfl rfl⟩
  have idle4 : Idle m4 := by
    rw [made]; exact ⟨⟨idle3.free.first, idle3.free.drawing, idle3.free.single⟩, idle3.single⟩
  have core3 : core m3 = core m :=
    (core_plain (plain3.trans plain2)).trans (core_work work1)
  refine hook_keeps (.phase (name := "open.adopted") (by decide)) (by rw [made]) ⟨_, at4⟩
    fun m5 plain5 program5 _ => ?_
  refine next m5 _ t1 ?_ honest1 shelf1 grown1 all ?_ (idle4.plain plain5) program5
    (at4.same plain5)
  · unfold synced
    rw [disk1, honest1]
  · refine (core_plain plain5).trans ?_
    rw [made]
    exact congrArg (fun m : MachineOf Held => { m with installed := true }) core3

end Loop

/-! The opening from its first call. -/

section Whole

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  [Quiet ask] {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {root : FvapiSpec.Store.Inode} {top : Open} {limits : Limits}
  {t : List Open} {k : Kernel}

/-- The store's own directory, by its name in its parent's. -/
theorem asks_store {live : FvapiSpec.Store.Image} {m : MachineOf Held} {o : Open}
    {parent : FvapiSpec.Store.Inode} (folder : Folder live t "$parent" o parent)
    (table : Table m k t) (component : Files.Component m.persistence.root.name)
    {slot role : String} : Held.request m (.openDirectory "$root" slot role) =
      some (.openAt o.file m.persistence.root.name .directory) := by
  obtain ⟨d, holder, seen⟩ := table.holder folder.latest
  have file : d.fd = o.file := (Prod.mk.inj (congrArg (fun v => (v.1, v.2.1)) seen)).2
  show (if "$root" = "$parent" then _ else (Held.place m "$root").map _) = _
  rw [ite_eq_right (by decide)]
  unfold Held.place
  simp only [↓reduceIte, component, not_true_eq_false, holder]
  rw [← file]
  rfl

/-- The store's three directories are there + its lock. -/
theorem Shelf.furnished {live : FvapiSpec.Store.Image} (shelf : Shelf live root top t)
    (all : ∀ name ∈ spaces, (t.reverse.find? (·.slot == name)).isSome)
    {lock : FvapiSpec.Store.Inode} (locks : live.resolve root.id ["LOCK"] = some lock)
    (regular : lock.kind = .regular) : FvapiSpec.StoreNative.furnished live root.id = true := by
  unfold FvapiSpec.StoreNative.furnished
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun name inside => ?_, by simp [locks, regular]⟩
  rcases shelf.known name inside with none' | ⟨o, node, _, folder, named, device⟩
  · have := all name inside
    rw [none'] at this
    cases this
  · rw [CrashImage.resolve_one shelf.above.live shelf.above.kind named folder.live device]
    simp [folder.kind]

/-- What an opening has found: the store's directory + its lock's file. -/
structure Homed (parent : Nat) (root lock : FvapiSpec.Store.Inode) (p : Disk) : Prop where
  roots : p.root = root.id ∧ p.parent = parent
  live : Firm p root ∧ p.live.inode root.id = some root
  named : p.live.binding root.id "LOCK" = some lock.id
  lock : Firm p lock ∧ p.live.inode lock.id = some lock

theorem kept_homed {parent : Nat} {root lock : FvapiSpec.Store.Inode} :
    Kept (Homed parent root lock) := by
  intro k next call answer whole careful inside homed
  exact ⟨kept_root _ _ whole careful inside homed.roots, kept_node whole careful inside homed.live,
    kept_binding (CrashStands.plain_lasting (by decide)) whole careful inside homed.named,
    kept_node whole careful inside homed.lock⟩

/-- An opening from its first call to its last. -/
theorem opening_keeps (closed : Kept I) (tree : ∀ p, I p → CrashStore.Tree p)
    {parent : FvapiSpec.Store.Inode}
    (parentLive : k.disk.live.inode k.disk.parent = some parent) {m : MachineOf Held}
    (component : Files.Component m.persistence.root.name)
    (rooted : ∀ id, k.disk.live.binding k.disk.parent m.persistence.root.name = some id →
      id = k.disk.root)
    (there : sick ∨ k.disk.live.binding k.disk.parent m.persistence.root.name = some k.disk.root ∧
      parent.kind = .directory ∧ ∃ current, Openable hash limits k.disk.live k.disk.root current)
    (at' : At I m k []) (idle : Idle m)
    (is : m.acquisition = some { limits })
    (head : m.program = Fvapi.Store.ModelIO.calls [
        .openDirectory "$parent" "parent" "root_parent", .stat "parent" .directory,
        .openDirectory "$root" "root" "root", .stat "root" .directory,
        .openRead "LOCK" "lock" "lock", .stat "lock" .regular, .lock,
        .openRead "CURRENT" "current" "current", .stat "current" .regular, .read "current"] ++
      [.captureCurrent] ++ Fvapi.Store.ModelIO.calls [.close "current"] ++ [.startupNext] ++ rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (t' : List Open)
      (root : FvapiSpec.Store.Inode) (top : Open) (current : Bytes) (sealed : SealedRoot)
      (reads : List ObjectKey),
      k.disk.live.binding k.disk.parent m.persistence.root.name = some root.id →
      k'.disk = (synced k root).disk → k'.honest = k.honest → Shelf k.disk.live root top t' →
      Crew k.disk.live k.disk.parent root.id t' →
      (∀ name ∈ spaces, (t'.reverse.find? (·.slot == name)).isSome) →
      FvapiSpec.StoreNative.furnished k.disk.live root.id = true →
      content k.disk.live root.id ["CURRENT"] = .bytes (FvapiSpec.StoreModel.toBytes current) →
      startup hash limits current (seen k.disk.live root.id) = (.ok sealed, reads) →
      core m' = core { m with openedRoot := some sealed, acquisition := none, installed := true } →
      Idle m' → m'.program = rest → At I m' k' t' → Keeps hash sick ask (Good I) done m' k') :
    Keeps hash sick ask (Good I) done m k := by
  have unlocked : k.locked = none := by
    rcases at'.table.lock with ⟨_, free, _⟩ | ⟨_, inside, _⟩
    · exact free
    · cases inside
  have parentId := (NativeKernel.inode_some parentLive).2
  refine parent_keeps closed parentLive at'.table.nothing (there.imp_right fun known => known.2.1)
    at' head idle.free.first ?_
  intro m1 id1 file1 facts1 kind1 work1 program1 at1
  have idle1 := idle.work work1
  have root1 : m1.persistence.root = m.persistence.root :=
    work_of work1 (fun m => m.persistence.root) fun _ => rfl
  have folder1 : Folder k.disk.live ([] ++ [⟨id1, file1, "parent", "root_parent", "$parent",
      parent.id, 0, some facts1, false⟩]) "$parent" ⟨id1, file1, "parent", "root_parent", "$parent",
      parent.id, 0, some facts1, false⟩ parent :=
    ⟨by simp [own], rfl, kind1, by rw [parentId]; exact parentLive⟩
  have below1 := Folder.below (k := { k with held := k.held ++ [⟨file1, parent.id, 0⟩] })
    folder1 at1
  have asks1 := asks_store (slot := "root") (role := "root") folder1 at1.table
    (by rw [root1]; exact component)
  rw [root1] at asks1
  refine reach_keeps closed (.inl rfl) below1 (component_iff.mpr component)
    (mode := .directory) (.plain (by decide) (by decide))
      (.inr ⟨⟨parent, below1, parentId⟩, by rw [root1]⟩) (by
        rcases there with ill | ⟨bound, _, _, ready⟩
        · exact .inl ill
        · obtain ⟨_, resolved, _⟩ := CrashImage.content_inv ready.says
          obtain ⟨up, _, live, kind, _⟩ := CrashImage.resolve_inv resolved
          have same := (NativeKernel.inode_some live).2
          exact .inr ⟨up, by rw [parentId, same]; exact bound, by rw [same]; exact live, kind,
            by rw [kind]; decide, by rw [kind]; rfl, fun _ _ _ _ => .inl (by decide)⟩)
    at1 program1 idle1.free.first asks1 ?_
  intro m2 id2 file2 root facts2 named2 live2 rootKind device2 _ _ work2 program2 at2
  have idle2 := idle1.work work2
  have rootIs : root.id = k.disk.root := rooted _ (parentId ▸ named2)
  have rootApart : root.id ≠ k.disk.parent := fun same =>
    (tree _ at'.holds).apart _ _ (named2.trans (congrArg some same))
  let t2 : List Open := ([] ++ [⟨id1, file1, "parent", "root_parent", "$parent", parent.id, 0,
    some facts1, false⟩]) ++ [⟨id2, file2, "root", "root", own "$root", root.id, 0, some facts2,
      false⟩]
  have shelf2 : Shelf k.disk.live root ⟨id2, file2, "root", "root", own "$root", root.id, 0,
      some facts2, false⟩ t2 := by
    refine ⟨⟨by simp [t2, own], rfl, rootKind, live2⟩, ⟨_, facts2, by simp [t2, own]; rfl, rfl,
      device2⟩, fun name inside => .inl ?_⟩
    simp only [spaces, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl <;> rfl
  have lockC : Files.Component "LOCK" := by decide
  have currentC : Files.Component "CURRENT" := by decide
  -- The lock's file.
  have below2 := Folder.below (k := { k with
      held := k.held ++ [⟨file1, parent.id, 0⟩] ++ [⟨file2, root.id, 0⟩] }) shelf2.above at2
  have asks2 := shelf2.above.asks_read (name := "LOCK") (slot := "lock") (role := "lock") at2.table
    lockC (by decide)
  rw [ite_eq_left rfl] at asks2
  refine reach_keeps closed (.inr rfl) below2 (component_iff.mpr lockC)
    ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ o inside => ?_⟩ (mode := .lock)
    ⟨⟨root, below2, rootIs, rootApart⟩, rfl⟩ (by
      rcases there with ill | ⟨_, _, _, ready⟩
      · exact .inl ill
      · obtain ⟨_, lock, locks, kind⟩ := CrashImage.furnished_inv ready.furnished
        rw [← rootIs] at locks
        obtain ⟨named, live, near⟩ := CrashImage.below_inv live2 locks
        exact .inr ⟨lock, named, live, kind, by rw [kind]; decide, by rw [kind]; rfl,
          fun _ _ _ told => .inr (.inr (by
            rw [told, near]; exact shelf2.device.more (by show own "LOCK" ≠ ""; decide)))⟩)
    at2 program2 idle2.free.first asks2 ?_
  · simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at inside
    rcases inside with rfl | rfl
    · exact (by decide : "parent" ≠ "lock")
    · exact (by decide : "root" ≠ "lock")
  intro m3 id3 file3 lock facts3 named3 live3 lockKind device3 _ onside3 work3 program3
    at3
  have idle3 := idle2.work work3
  have lockDevice : lock.device = root.device := device3.symm.trans
    (onside_device onside3 (show own "LOCK" ≠ "" by decide) (show own "LOCK" ≠ "$parent" by decide)
      shelf2.device)
  have there3 := at3.node (List.mem_append_right _ List.mem_cons_self) live3
  refine lock_keeps closed rfl there3 lockKind ⟨lock, there3, by
    show k.disk.live.binding k.disk.root "LOCK" = _
    rw [← rootIs]
    exact named3⟩ unlocked at3 program3 idle3.free.first ?_
  intro m4 work4 program4 at4
  have idle4 := idle3.work work4
  let t3 : List Open := t2 ++ [⟨id3, file3, "lock", "lock", own "LOCK", lock.id, 0, some facts3,
    true⟩]
  have shelf3 : Shelf k.disk.live root _ t3 := shelf2.beside (show "lock" ∉ spaces by decide)
    (show own "LOCK" ∉ "" :: spaces by decide)
  have crew3 : Crew k.disk.live k.disk.parent root.id t3 := by
    refine ⟨⟨_, List.mem_append_right _ List.mem_cons_self, rfl, named3⟩, fun o inside => ?_⟩
    simp only [t3, t2, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact .inl parentId
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨"LOCK", List.mem_cons_self, named3⟩)
  -- From here on the lock is a part of what every step keeps.
  let J : Disk → Prop := fun p => I p ∧ Homed k.disk.parent root lock p
  have closedJ : Kept J := kept_and closed kept_homed
  have footing3 : Footing J t3 root := by
    refine ⟨⟨⟨_, List.mem_append_right _ List.mem_cons_self, rfl, fun p holds => ⟨?_, lock,
      holds.2.lock.2⟩⟩, fun p holds => ⟨root, ?_, rfl⟩⟩, fun p holds => ?_,
      fun p holds => tree p holds.1⟩
    · rw [holds.2.roots.1]
      exact holds.2.named
    · rw [holds.2.roots.1]
      exact holds.2.live.2
    · rw [holds.2.roots.2]
      exact rootApart
  refine CrashPublish.stronger (J := J)
    (reached := fun m' k' => ∃ (t' : List Open) (current : Bytes)
      (sealed : SealedRoot) (reads : List ObjectKey), k'.disk = (synced k root).disk ∧
      k'.honest = k.honest ∧ Shelf k.disk.live root ⟨id2, file2, "root", "root", own "$root",
        root.id, 0, some facts2, false⟩ t' ∧ Crew k.disk.live k.disk.parent root.id t' ∧
      (∀ name ∈ spaces, (t'.reverse.find? (·.slot == name)).isSome) ∧
      content k.disk.live root.id ["CURRENT"] = .bytes (FvapiSpec.StoreModel.toBytes current) ∧
      startup hash limits current (seen k.disk.live root.id) = (.ok sealed, reads) ∧
      core m' = core { m with openedRoot := some sealed, acquisition := none, installed := true } ∧
      Idle m' ∧ m'.program = rest ∧ At J m' k' t') (fun _ both => both.1) ?_ ?_
  rotate_left
  · rintro m' k' ⟨t', current, sealed, reads, disk, honest, shelf, crew, all, says, opened,
      core', idle', program', at''⟩
    exact next m' k' t' root _ current sealed reads (parentId ▸ named2) disk honest
      shelf crew all (Shelf.furnished shelf all (CrashImage.resolve_one live2 rootKind named3
        live3 lockDevice) lockKind) says opened core' idle' program'
      ⟨at''.whole, at''.holds.1, at''.table⟩
  have at4 : At J m4 _ t3 := ⟨at4.whole, ⟨at4.holds, ⟨rootIs.symm, rfl⟩, ⟨.inl rootKind, live2⟩,
    named3, ⟨.inr ⟨root.id, "LOCK", CrashStands.plain_lasting (by decide), named3⟩, live3⟩⟩,
    at4.table⟩
  -- CURRENT, read to its end.
  have below4 := Folder.below (k := { k with
      held := k.held ++ [⟨file1, parent.id, 0⟩] ++ [⟨file2, root.id, 0⟩] ++ [⟨file3, lock.id, 0⟩]
      locked := some file3 }) shelf3.above at4
  have asks4 := shelf3.above.asks_read (name := "CURRENT") (slot := "current") (role := "current")
    at4.table currentC (by decide)
  rw [ite_eq_right (show "current" ≠ "lock" by decide)] at asks4
  refine reach_keeps closedJ (.inr rfl) below4 (component_iff.mpr currentC)
    (.plain (by decide) (by decide)) (mode := .read)
    ⟨footing3.guard.inner at4 below4 rootApart rfl, footing3.guard.guarded at4,
      CrashStands.current_lasting⟩ (by
      rcases there with ill | ⟨_, _, _, ready⟩
      · exact .inl ill
      · obtain ⟨file, resolved, kind, _⟩ := CrashImage.content_inv ready.says
        rw [← rootIs] at resolved
        obtain ⟨named, live, near⟩ := CrashImage.below_inv live2 resolved
        exact .inr ⟨file, named, live, kind, by rw [kind]; decide, by rw [kind]; rfl,
          fun _ _ _ told => .inr (.inr (by
            rw [told, near]; exact shelf3.device.more (by show own "CURRENT" ≠ ""; decide)))⟩)
    at4 program4 idle4.free.first asks4 ?_
  intro m5 id5 file5 file facts5 named5 live5 regular device5 size5 onside5 work5 program5
    at5
  have idle5 := idle4.work work5
  have work15 := work5.trans (work4.trans (work3.trans (work2.trans work1)))
  have is5 : m5.acquisition = some { limits } :=
    (work_of work15 MachineOf.acquisition fun _ => rfl).trans is
  have fileDevice : file.device = root.device := device5.symm.trans
    (onside_device onside5 (show own "CURRENT" ≠ "" by decide)
      (show own "CURRENT" ≠ "$parent" by decide) shelf3.device)
  -- On a machine that works it is the CURRENT that the store opens with.
  have known : sick ∨ ∃ current, Openable hash limits k.disk.live root.id current ∧
      file.bytes = FvapiSpec.StoreModel.toBytes current := there.imp_right fun ⟨_, _, _, ready⟩ =>
        by
    rw [← rootIs] at ready
    obtain ⟨other, resolved, _, same⟩ := CrashImage.content_inv ready.says
    obtain ⟨named, live, _⟩ := CrashImage.below_inv live2 resolved
    rw [← Option.some.inj (named5.symm.trans named), live5] at live
    cases live
    exact ⟨_, ready, same⟩
  refine load_keeps closedJ footing3.guard fileDevice regular (size5 regular)
    (at5.node (List.mem_append_right _ List.mem_cons_self) live5) at5 idle5.single
    (Nat.zero_le _) (fun _ => ?_) program5 idle5.free.first ?_
  · rw [List.take_zero, work_of work5 MachineOf.readBuffers fun _ => rfl]
    rw [fresh_buffer (o := ⟨id5, file5, "current", "current", own "CURRENT", file.id, 0,
      some facts5, false⟩) at4.table]
    · rfl
    · intro other inside same
      have once := at5.table.once
      rw [List.map_append] at once
      exact (List.nodup_append.mp once).2.2 _ (List.mem_map_of_mem inside) _
        (List.mem_map_of_mem List.mem_cons_self) same
  intro m6 k6 position buffer work6 program6 disk6 honest6 _ there6 all6 at6 has6 taken
  have idle6 := idle5.read work6
  have is6 : m6.acquisition = some { limits } :=
    (work_of work6 MachineOf.acquisition fun _ => rfl).trans is5
  have table6 := at6.table.keeps (m' := { m6 with
    program := .before (.close "current") :: .startupNext :: rest })
    rfl rfl rfl rfl at6.table.buffers rfl rfl
  refine inner_keeps program6 (fun _ _ _ _ h => by cases h) ⟨_, at6⟩ (fun _ _ broke =>
    all6.elim (fun h => h) fun all => nomatch
      (current_runs (hash := hash) table6 rfl rfl all has6 is6).symm.trans broke) fun m7 ran => ?_
  obtain ⟨full, ran'⟩ := current_ran (hash := hash) table6 rfl rfl has6 is6 ran
  have idle7 : Idle m7 := by
    rw [ran']; exact ⟨⟨idle6.free.first, idle6.free.drawing, idle6.free.single⟩, idle6.single⟩
  have at7 : At J m7 k6 _ := ⟨at6.whole, at6.holds, by
    rw [ran']; exact at6.table.keeps rfl rfl rfl rfl at6.table.buffers rfl rfl⟩
  have bare7 : bare m7 = bare m := by
    rw [ran']
    exact (bare_core (core_work work6)).trans (bare_core (core_work work15))
  refine close_keeps rfl rfl (by rw [there6]; rfl) at7 (by rw [ran']) idle7.free.first ?_
  intro m8 work8 program8 at8
  have idle8 := idle7.read work8
  have is8 : m8.acquisition = some ⟨limits, buffer, {}, none⟩ := by
    rw [show m8.acquisition = m7.acquisition from
      work_of work8 MachineOf.acquisition fun _ => rfl, ran']
  have size : facts5.size = file.bytes.length := size5 regular
  have position' : facts5.size = position := full
  rw [show Fvapi.Store.Held.longest m5 "current" = some currentBound from rfl, ← position', size]
    at taken
  rcases taken_ways taken with whole | ⟨unfit, long⟩
  case inr =>
    -- Too long to be a CURRENT: the next turn ends the run.
    refine inner_keeps program8 (fun _ _ _ _ h => by cases h) ⟨_, at8⟩ (fun _ _ _ => ?_)
      fun m9 ran9 => absurd ran9 (current_doomed (limits := limits) (index := {}) (m := { m8 with
        program := rest }) ?_)
    · rcases known with ill | ⟨current, ready, same⟩
      · exact ill
      · obtain ⟨_, _, opens⟩ := ready.opens
        have length : (FvapiSpec.StoreModel.toBytes current).length = current.size :=
          Array.length_toList
        rw [same, length] at long
        unfold startup at opens
        cases decoded : decodeCurrent current with
        | error => rw [decoded] at opens; cases opens
        | ok value => exact absurd (current_fits decoded) (Nat.not_le_of_gt long)
    · rw [show ({ m8 with program := rest } : MachineOf Held).acquisition = m8.acquisition from rfl,
        is8, unfit]
      unfold Fvapi.Store.Held.unfit
      rw [ite_eq_right (by decide)]
  have ready : sick ∨ Openable hash limits k.disk.live root.id buffer :=
    known.imp_right fun ⟨current, ready, same⟩ => by
      have is : buffer = current := (FvapiSpec.StoreModel.bytesRoundTrip buffer).symm.trans
        ((congrArg FvapiSpec.StoreModel.fromBytes (whole.trans same)).trans
          (FvapiSpec.StoreModel.bytesRoundTrip current))
      rw [is]
      exact ready
  refine loop_keeps closedJ footing3
    (by rw [show (Kernel.disk _) = k.disk from disk6]; exact shelf3)
    (by rw [show (Kernel.disk _) = k.disk from disk6]; exact ready) at8
    idle8 is8 ⟨fun key source found => by simp at found, fun _ none' => by cases none'⟩ program8 ?_
  intro m9 k9 t9 sealed reads disk9 honest9 shelf9 grown9 opened bare9 idle9 none9 program9
    at9
  have disk9 : k9.disk = k.disk := disk9.trans disk6
  have honest9 : k9.honest = k.honest := honest9.trans honest6
  rw [show (Kernel.disk _) = k.disk from disk6] at shelf9 opened grown9
  refine adopt_keeps closedJ (footing3.more grown9.old) (by rw [disk9]; exact shelf9)
    (by rw [disk9]; exact ready.imp_right Openable.furnished) at9 idle9 program9 ?_
  intro m10 k10 t10 disk10 honest10 shelf10 grown10 all core10 idle10 program10 at10
  rw [disk9] at shelf10 grown10
  refine .reach ⟨t10, buffer, sealed, reads, ?_, honest10.trans honest9, shelf10,
    crew3.grown (grown9.trans grown10), all, ?_, opened, ?_, idle10, program10, at10⟩
  · rw [disk10]
    unfold synced
    rw [disk9, honest9]
  · unfold content
    rw [CrashImage.resolve_one live2 rootKind named5 live5 fileDevice]
    simp only [regular]
    exact congrArg _ whole.symm
  · refine core10.trans ?_
    have both : bare m9 = bare { m with openedRoot := some sealed } :=
      bare9.trans (congrArg (fun m : MachineOf Held => { m with openedRoot := some sealed })
        ((bare_core (core_work work8)).trans bare7))
    have plain9 : ({ m9 with acquisition := none } : MachineOf Held) = m9 := by
      rw [← none9]
    have both : core m9 = core { m with openedRoot := some sealed, acquisition := none } := by
      rw [← plain9]
      exact both
    exact congrArg (fun m : MachineOf Held => { m with installed := true }) both

end Whole

end FvapiProof.Store.CrashOpening
