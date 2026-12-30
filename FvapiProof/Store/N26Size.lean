import FvapiProof.Bytes
import FvapiProof.Json.Size
import FvapiProof.Hash
import Fvapi.Store.ObserveSize
import FvapiProof.Store.SurfacePrivate
import FvapiProof.Store.Hist
import FvapiSpec.Store.Formats
import FvapiRef.Store.ModelObserve
import FvapiRef.Store.ObserveSize

/-! Store walks SW-N26a: the count-only sizer against the frozen inline encoder: its exact tally =
the encoder's guard inputs (`charge_exact`), and the shipped tally, which stops counting once the
guard must refuse, decides as the exact one (`tallyCut_spec`). Order-free size forms first:
`printSize` of an array / object = `arrSize` / `objSize` of its elements' size sum and count,
whatever the member order (`Value.object` sorts members). -/

namespace FvapiProof.Store.N26Size

open Fvapi.Json Fvapi.Store.ObserveSize

theorem perm_sum {l₁ l₂ : List Nat} (p : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listSize_sum : ∀ xs : List Value,
    listSize xs + 2 = arrSize (xs.map printSize).sum xs.length
  | [] => by simp [listSize, arrSize]
  | [v] => by simp [listSize, arrSize]
  | v :: w :: vs => by
    have ih := listSize_sum (w :: vs)
    simp only [listSize, arrSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    split at ih <;> simp_all <;> omega

theorem membersSize_sum : ∀ ms : List (String × Value),
    membersSize ms + 2 = objSize (ms.map fun m => memberSize m.1 (printSize m.2)).sum ms.length
  | [] => by simp [membersSize, objSize]
  | [(k, v)] => by simp [membersSize, objSize, memberSize]
  | (k, v) :: p :: ms => by
    have ih := membersSize_sum (p :: ms)
    simp only [membersSize, objSize, memberSize, List.map_cons, List.sum_cons,
      List.length_cons] at ih ⊢
    split at ih <;> simp_all <;> omega

/-- An array's printed size from its elements' size sum + count. -/
theorem printSize_arr (xs : List Value) :
    printSize (.arr xs) = arrSize (xs.map printSize).sum xs.length := by
  rw [printSize]
  exact listSize_sum xs

/-- An object's printed size from its members' size sum + count, in any member order. -/
theorem printSize_object (ms : List (String × Value)) :
    printSize (Value.object ms) =
      objSize (ms.map fun m => memberSize m.1 (printSize m.2)).sum ms.length := by
  have perm := List.mergeSort_perm ms (fun a b => decide (a.1 ≤ b.1))
  rw [Value.object, Value.sortMembers, printSize, membersSize_sum, perm_sum (perm.map _),
    perm.length_eq]

/-- Every character `hexChars` can produce (an alphabet digit or the `?` fallback) prints as one
byte. -/
theorem escapeChar_hexDigit (i : Nat) :
    (FvapiSpec.Json.escapeChar (FvapiSpec.Hash.hexAlphabet.getD i '?')).length = 1 := by
  by_cases small : i < 16
  · have : ∀ j, j < 16 →
        (FvapiSpec.Json.escapeChar (FvapiSpec.Hash.hexAlphabet.getD j '?')).length = 1 := by
      decide
    exact this i small
  · have len : FvapiSpec.Hash.hexAlphabet.length = 16 := by decide
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    decide

theorem length_hexChars (bs : List UInt8) :
    ((FvapiSpec.Hash.hexChars bs).flatMap FvapiSpec.Json.escapeChar).length = 2 * bs.length := by
  induction bs with
  | nil => simp [FvapiSpec.Hash.hexChars]
  | cons x xs ih =>
    simp only [FvapiSpec.Hash.hexChars, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
      List.length_append, List.length_nil, escapeChar_hexDigit] at ih ⊢
    rw [ih]
    simp only [List.length_cons]
    omega

/-- A hex digest of `b` prints as 2 + 2·|b| bytes (quotes included). -/
theorem strSize_hex (b : ByteArray) : strSize (Fvapi.Hash.hex b) = 2 + 2 * b.size := by
  rw [FvapiProof.Json.Size.strSize_eq, FvapiSpec.Json.strText, FvapiProof.Hash.hex_exact b]
  simp only [List.length_cons, List.length_append, length_hexChars, List.length_nil,
    Array.length_toList]
  change _ = 2 + 2 * b.data.size
  omega

open private Fvapi.Store.ModelObserve.Arena Fvapi.Store.ModelObserve.intern
  Fvapi.Store.ModelObserve.Arena.attachments from FvapiRef.Store.ModelObserve

/-- Every attachment id prints as 34 bytes (32 hex digits + quotes). -/
def IdsWide (attachments : List Fvapi.Store.DevProtocol.Attachment) : Prop :=
  ∀ a ∈ attachments, strSize a.id = 34

theorem hexKey_wide (number : Nat) :
    strSize (Fvapi.Hash.hex ((List.range 16).map fun index =>
      UInt8.ofNat (number / 256 ^ (15 - index) % 256)).toByteArray) = 34 := by
  rw [strSize_hex]
  simp

/-- The frozen intern keeps every id 34 wide and returns a 34-wide key (found or new). -/
theorem intern_wide (arena : Fvapi.Store.ModelObserve.Arena) (bytes : Fvapi.Store.Bytes)
    (wide : IdsWide (Fvapi.Store.ModelObserve.Arena.attachments arena)) :
    IdsWide (Fvapi.Store.ModelObserve.Arena.attachments
        (Fvapi.Store.ModelObserve.intern arena bytes).1) ∧
      strSize (Fvapi.Store.ModelObserve.intern arena bytes).2 = 34 := by
  unfold Fvapi.Store.ModelObserve.intern
  split
  · rename_i item found
    exact ⟨wide, wide item (List.mem_of_find?_eq_some found)⟩
  · dsimp only
    refine ⟨fun a member => ?_, hexKey_wide _⟩
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with inside | rfl
    · exact wide a inside
    · dsimp only
      exact hexKey_wide _

open private Fvapi.Store.ModelObserve.image from FvapiRef.Store.ModelObserve

theorem strSize_id32 : strSize id32 = 34 := by
  rw [id32, strSize_hex]
  simp [ByteArray.size]

/-- The frozen image item prints at the sizer's size (its data key is 34 wide, as `id32`). -/
theorem image_size (arena : Fvapi.Store.ModelObserve.Arena) (inode : Fvapi.Store.Inode)
    (wide : IdsWide (Fvapi.Store.ModelObserve.Arena.attachments arena)) :
    printSize (Fvapi.Store.ModelObserve.image arena inode).2 = printSize (imageValue inode) := by
  have keyWide := (intern_wide arena inode.bytes wide).2
  unfold Fvapi.Store.ModelObserve.image imageValue
  rcases interned : Fvapi.Store.ModelObserve.intern arena inode.bytes with ⟨next, key⟩
  rw [interned] at keyWide
  simp only [printSize_object, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, memberSize, printSize]
  rw [keyWide, strSize_id32]

open private Fvapi.Store.ModelObserve.images from FvapiRef.Store.ModelObserve

/-- A fold that images each node and appends its value (the frozen `images`' step, stated by its
two equations so a proof need not restate the production lambda). -/
theorem images_fold (step : Fvapi.Store.ModelObserve.Arena × List Value → Fvapi.Store.Inode →
      Fvapi.Store.ModelObserve.Arena × List Value)
    (stepArena : ∀ acc node, (step acc node).1 = (Fvapi.Store.ModelObserve.image acc.1 node).1)
    (stepValues : ∀ acc node,
      (step acc node).2 = acc.2 ++ [(Fvapi.Store.ModelObserve.image acc.1 node).2]) :
    ∀ (nodes : List Fvapi.Store.Inode) (acc : Fvapi.Store.ModelObserve.Arena × List Value),
      IdsWide (Fvapi.Store.ModelObserve.Arena.attachments acc.1) →
      IdsWide (Fvapi.Store.ModelObserve.Arena.attachments (nodes.foldl step acc).1) ∧
        ((nodes.foldl step acc).2.map printSize).sum =
          (acc.2.map printSize).sum + (nodes.map fun node => printSize (imageValue node)).sum
  | [], acc, wide => by simp [wide]
  | node :: rest, acc, wide => by
    have wide' : IdsWide (Fvapi.Store.ModelObserve.Arena.attachments (step acc node).1) := by
      rw [stepArena]
      unfold Fvapi.Store.ModelObserve.image
      rcases interned : Fvapi.Store.ModelObserve.intern acc.1 node.bytes with ⟨next, key⟩
      have := (intern_wide acc.1 node.bytes wide).1
      rw [interned] at this
      exact this
    have ih := images_fold step stepArena stepValues rest (step acc node) wide'
    refine ⟨ih.1, ?_⟩
    rw [List.foldl_cons, ih.2, stepValues, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, image_size acc.1 node wide]
    simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
    omega

/-- The frozen `images` keeps the id width; its values print at the sizer's per-image sum. -/
theorem images_size (arena : Fvapi.Store.ModelObserve.Arena) (nodes : List Fvapi.Store.Inode)
    (wide : IdsWide (Fvapi.Store.ModelObserve.Arena.attachments arena)) :
    IdsWide (Fvapi.Store.ModelObserve.Arena.attachments
        (Fvapi.Store.ModelObserve.images arena nodes).1) ∧
      ((Fvapi.Store.ModelObserve.images arena nodes).2.map printSize).sum =
        (nodes.map fun node => printSize (imageValue node)).sum := by
  have key := images_fold (fun (acc : Fvapi.Store.ModelObserve.Arena × List Value) node =>
      let (arena, values) := acc
      let (arena, value) := Fvapi.Store.ModelObserve.image arena node
      (arena, values ++ [value]))
    (by intro acc node; rfl) (by intro acc node; rfl) nodes (arena, []) wide
  unfold Fvapi.Store.ModelObserve.images
  simpa using key

/-- A fold that adds `g x` to its first component sums `g` over the list. -/
theorem foldl_first {α σ : Type} (g : α → Nat) (rest : Nat × σ → α → σ) :
    ∀ (xs : List α) (acc : Nat × σ),
      (xs.foldl (fun acc x => (acc.1 + g x, rest acc x)) acc).1 = acc.1 + (xs.map g).sum
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_first g rest xs]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A fold adding `g x` to a running sum and 1 to a running count. -/
theorem foldl_pair {α : Type} (g : α → Nat) :
    ∀ (xs : List α) (acc : Nat × Nat),
      xs.foldl (fun acc x => (acc.1 + g x, acc.2 + 1)) acc =
        (acc.1 + (xs.map g).sum, acc.2 + xs.length)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_pair g xs]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Prod.mk.injEq]
    exact ⟨by omega, by omega⟩

theorem printSize_int (n : Int) : printSize (.int n) = intSize n := by
  simp only [printSize]

open Fvapi.Store in
/-- One parent's names, folded as the sizer folds them: Σ binding sizes + count over its
entries. -/
theorem nameMap_fold (parent : Nat) (m : ModelTables.NameMap) (acc : Nat × Nat) :
    m.foldl (fun acc name entries =>
        entries.foldl (fun acc entry =>
          (acc.1 + printSize (ModelObserve.bindingValue ⟨parent, name, entry.1⟩), acc.2 + 1)) acc)
      acc =
      (acc.1 + ((ModelTables.entries m).map fun x =>
          printSize (ModelObserve.bindingValue ⟨parent, x.1.1, x.1.2⟩)).sum,
        acc.2 + (ModelTables.entries m).length) := by
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  unfold ModelTables.entries
  generalize m.toList = kvs
  induction kvs generalizing acc with
  | nil => simp
  | cons kv rest ih =>
    rw [List.foldl_cons, foldl_pair (fun entry : Nat × Nat =>
      printSize (ModelObserve.bindingValue ⟨parent, kv.1, entry.1⟩)), ih]
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_append,
      List.map_map, List.length_map, Function.comp_def, Prod.mk.injEq]
    exact ⟨by omega, by omega⟩

open Fvapi.Store in
/-- The sizer's live bindings = (Σ binding sizes, count) over every binding entry of the tables. -/
theorem liveBindings_eq (t : ModelTables.Core) :
    liveBindings t =
      (((ModelTables.nameEntries t.names).map fun e =>
          printSize (ModelObserve.bindingValue (ModelTables.Core.bindingValue e))).sum,
        (ModelTables.nameEntries t.names).length) := by
  unfold liveBindings ModelTables.nameEntries
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize t.names.toList = kvs
  suffices ∀ acc : Nat × Nat, kvs.foldl (fun acc kv =>
      kv.2.foldl (fun acc name entries =>
        entries.foldl (fun acc entry =>
          (acc.1 + printSize (ModelObserve.bindingValue ⟨kv.1, name, entry.1⟩), acc.2 + 1)) acc)
        acc) acc =
      (acc.1 + ((kvs.flatMap fun kv => (ModelTables.entries kv.2).map fun x =>
          (((kv.1, x.1.1), x.1.2), x.2)).map fun e =>
            printSize (ModelObserve.bindingValue (ModelTables.Core.bindingValue e))).sum,
        acc.2 + (kvs.flatMap fun kv => (ModelTables.entries kv.2).map fun x =>
          (((kv.1, x.1.1), x.1.2), x.2)).length) by
    simpa using this (0, 0)
  induction kvs with
  | nil => intro acc; simp
  | cons kv rest ih =>
    intro acc
    rw [List.foldl_cons, nameMap_fold kv.1 kv.2 acc, ih]
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_append,
      List.map_map, List.length_map, Function.comp_def, ModelTables.Core.bindingValue,
      Prod.mk.injEq]
    exact ⟨by omega, by omega⟩

open private Fvapi.Store.ModelObserve.bindings Fvapi.Store.ModelObserve.windows
  Fvapi.Store.ModelObserve.Arena.mk from FvapiRef.Store.ModelObserve

open Fvapi.Store in
/-- A bindings array prints at its bindings' size sum + count, whatever their order. -/
theorem bindings_perm (bs : List Binding) :
    printSize (Fvapi.Store.ModelObserve.bindings bs) =
      arrSize (bs.map fun b => printSize (ModelObserve.bindingValue b)).sum bs.length := by
  have perm : (ModelObserve.sortBindings bs).Perm bs := by
    unfold ModelObserve.sortBindings
    exact List.mergeSort_perm _ _
  unfold Fvapi.Store.ModelObserve.bindings
  rw [printSize_arr, List.map_map, List.length_map, Function.comp_def, perm_sum (perm.map _),
    perm.length_eq]

open Fvapi.Store in
/-- The frozen live bindings array prints at the sizer's live-binding pair. -/
theorem liveBindings_size (t : ModelTables.Core) :
    printSize (Fvapi.Store.ModelObserve.bindings t.project.live.bindings) =
      arrSize (liveBindings t).1 (liveBindings t).2 := by
  have perm : t.project.live.bindings.Perm
      ((ModelTables.nameEntries t.names).map ModelTables.Core.bindingValue) := by
    simp only [ModelTables.Core.project, ModelTables.sortE]
    exact (List.mergeSort_perm _ _).map _
  rw [bindings_perm, liveBindings_eq, perm_sum (perm.map _), perm.length_eq, List.map_map,
    List.length_map, Function.comp_def]

open Fvapi.Store in
/-- One directory version's array: the sizer's `versionSize` = the frozen bindings array. -/
theorem versionSize_eq (d : Nat) (m : ModelTables.NameMap) :
    versionSize d m =
      printSize (Fvapi.Store.ModelObserve.bindings (ModelTables.Core.version d m)) := by
  have perm : (ModelTables.Core.version d m).Perm
      ((ModelTables.entries m).map fun x => (⟨d, x.1.1, x.1.2⟩ : Binding)) := by
    unfold ModelTables.Core.version ModelTables.sortE
    exact (List.mergeSort_perm _ _).map _
  rw [bindings_perm, perm_sum (perm.map _), perm.length_eq, List.map_map, List.length_map]
  unfold versionSize
  simp only [nameMap_fold, Nat.zero_add, Function.comp_def]

open Fvapi.Store in
/-- The frozen directory window object (restated from `windows`). -/
def dirObject (window : DirectoryWindow) : Value :=
  Value.object [("directory", .int window.directory),
    ("stable", Fvapi.Store.ModelObserve.bindings window.stable),
    ("pending", .arr (window.pending.map Fvapi.Store.ModelObserve.bindings))]

open Fvapi.Store in
/-- One directory window: the sizer's object size = the frozen object's printed size. -/
theorem directoryWindow_eq (x : (Nat × ModelTables.DirSlot) × Nat) :
    directoryWindow x.1.1 x.1.2 = printSize (dirObject (ModelTables.Core.directoryValue x)) := by
  have stable := versionSize_eq x.1.1 x.1.2.stable
  have pending : printSize (.arr ((x.1.2.pending.map (ModelTables.Core.version x.1.1)).map
      Fvapi.Store.ModelObserve.bindings)) =
      arrSize (x.1.2.pending.newest.map (versionSize x.1.1)).sum x.1.2.pending.newest.length := by
    rw [printSize_arr, FvapiProof.Store.Hist.map_eq, FvapiProof.Store.Hist.toList_def]
    simp only [List.map_map, List.length_map, List.map_reverse, List.sum_reverse_nat,
      List.length_reverse, Function.comp_def, ← versionSize_eq]
  unfold dirObject ModelTables.Core.directoryValue directoryWindow
  rw [printSize_object]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, printSize_int, ← stable, pending, foldl_pair, Nat.zero_add, Nat.add_zero,
    Nat.add_assoc]

open Fvapi.Store in
/-- The sizer's directory windows = (Σ window sizes, count) over the tables' window entries. -/
theorem directoryWindows_eq (t : ModelTables.Core) :
    directoryWindows t =
      (((ModelTables.entries t.directories).map fun x => directoryWindow x.1.1 x.1.2).sum,
        (ModelTables.entries t.directories).length) := by
  unfold directoryWindows ModelTables.entries
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize t.directories.toList = kvs
  suffices ∀ acc : Nat × Nat, kvs.foldl (fun acc kv =>
      kv.2.foldl (fun acc slot => (acc.1 + directoryWindow kv.1 slot.1, acc.2 + 1)) acc) acc =
      (acc.1 + ((kvs.flatMap fun kv => kv.2.map fun e => ((kv.1, e.1), e.2)).map
          fun x => directoryWindow x.1.1 x.1.2).sum,
        acc.2 + (kvs.flatMap fun kv => kv.2.map fun e => ((kv.1, e.1), e.2)).length) by
    simpa using this (0, 0)
  induction kvs with
  | nil => intro acc; simp
  | cons kv rest ih =>
    intro acc
    rw [List.foldl_cons, foldl_pair (fun slot : ModelTables.DirSlot × Nat =>
      directoryWindow kv.1 slot.1), ih]
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_append,
      List.map_map, List.length_map, Function.comp_def, Prod.mk.injEq]
    exact ⟨by omega, by omega⟩

open Fvapi.Store in
/-- The frozen directories array (the projection's windows in any re-sorted order) prints at the
sizer's directory pair. -/
theorem directories_size (t : ModelTables.Core) (le : DirectoryWindow → DirectoryWindow → Bool) :
    printSize (.arr ((t.project.directories.mergeSort le).map dirObject)) =
      arrSize (directoryWindows t).1 (directoryWindows t).2 := by
  have perm : (t.project.directories.mergeSort le).Perm
      ((ModelTables.entries t.directories).map ModelTables.Core.directoryValue) := by
    refine (List.mergeSort_perm _ _).trans ?_
    simp only [ModelTables.Core.project, ModelTables.sortE]
    exact (List.mergeSort_perm _ _).map _
  rw [printSize_arr, List.map_map, List.length_map, perm_sum (perm.map _), perm.length_eq,
    directoryWindows_eq, List.map_map, List.length_map]
  simp only [Function.comp_def, directoryWindow_eq]

open Fvapi.Store in
/-- The frozen file loop's step (restated from `windows`). -/
def fileStep (acc : Fvapi.Store.ModelObserve.Arena × List Value) (window : FileWindow) :
    Fvapi.Store.ModelObserve.Arena × List Value :=
  let stable : Fvapi.Store.ModelObserve.Arena × List (String × Value) := match window.stable with
    | none => (acc.1, [])
    | some inode =>
      let (arena, value) := Fvapi.Store.ModelObserve.image acc.1 inode
      (arena, [("stable", value)])
  let (withPending, pending) := Fvapi.Store.ModelObserve.images stable.1 window.pending
  (withPending, acc.2 ++ [.object ([("inode", .int window.inode), ("pending", .arr pending)] ++
    stable.2)])

open Fvapi.Store in
/-- The frozen encoder's live inodes, by id. -/
def sortedLive (p : Persistence) : List Inode := p.live.inodes.mergeSort fun a b => a.id ≤ b.id

open Fvapi.Store in
/-- The frozen encoder's file windows, by inode. -/
def sortedFiles (p : Persistence) : List FileWindow :=
  p.files.mergeSort fun a b => a.inode ≤ b.inode

open Fvapi.Store in
/-- The frozen encoder's directory windows, by directory. -/
def sortedDirs (p : Persistence) : List DirectoryWindow :=
  p.directories.mergeSort fun a b => a.directory ≤ b.directory

open Fvapi.Store in
/-- The frozen `windows`, restated: live images, then the file loop as a fold. -/
def windowsR (machine : Fvapi.Store.ModelIO.MachineOf Persistence) :
    Fvapi.Store.ModelObserve.Arena × Value :=
  let p := machine.persistence
  let live := Fvapi.Store.ModelObserve.images (Fvapi.Store.ModelObserve.Arena.mk []) (sortedLive p)
  let files := (sortedFiles p).foldl fileStep (live.1, [])
  (files.1, .object [("root", .int p.root), ("parent", .int p.parent), ("lock", .int p.lock),
    ("live", .object [("inodes", .arr live.2),
      ("bindings", Fvapi.Store.ModelObserve.bindings p.live.bindings)]),
    ("files", .arr files.2), ("directories", .arr ((sortedDirs p).map dirObject)),
    ("selector", ModelObserve.selectorValue p)])

open Fvapi.Store in
/-- The frozen `windows` = its restatement (the file loop = a fold of `fileStep`). -/
theorem windows_eq (machine : Fvapi.Store.ModelIO.MachineOf Persistence) :
    Fvapi.Store.ModelObserve.windows machine = windowsR machine := by
  unfold Fvapi.Store.ModelObserve.windows windowsR
  dsimp only
  rw [List.forIn_pure_yield_eq_foldl]
  rfl

/-- A per-key TreeMap fold over each key's entry list = one fold over the tables' entries. -/
theorem entries_fold {κ β σ : Type} {cmp : κ → κ → Ordering}
    (m : Std.TreeMap κ (List (β × Nat)) cmp)
    (F : σ → κ → List (β × Nat) → σ) (step : σ → κ → β → σ)
    (hF : ∀ acc k l, F acc k l = l.foldl (fun acc e => step acc k e.1) acc) (init : σ) :
    m.foldl F init =
      (Fvapi.Store.ModelTables.entries m).foldl (fun acc x => step acc x.1.1 x.1.2) init := by
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  unfold Fvapi.Store.ModelTables.entries
  generalize m.toList = kvs
  induction kvs generalizing init with
  | nil => rfl
  | cons kv rest ih =>
    rw [List.foldl_cons, ih, hF]
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_map]

/-- A fold adding `g x` to a running sum, 1 to a count, and threading a `Count` through `h`. -/
theorem foldl_triple {α : Type} (step : Nat × Nat × Count → α → Nat × Nat × Count)
    (g : α → Nat) (h : Count → α → Count)
    (hstep : ∀ acc x, step acc x = (acc.1 + g x, acc.2.1 + 1, h acc.2.2 x)) :
    ∀ (xs : List α) (acc : Nat × Nat × Count),
      xs.foldl step acc = (acc.1 + (xs.map g).sum, acc.2.1 + xs.length, xs.foldl h acc.2.2)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_triple step g h hstep xs, hstep]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [List.map_cons, List.sum_cons] <;> omega
    · simp only [List.length_cons] <;> omega
    · rfl

open Fvapi.Store in
/-- The sizer's live inodes in table order. -/
def liveSeq (t : ModelTables.Core) : List Inode := (ModelTables.entries t.inodes).map fun x => x.1.2

open Fvapi.Store in
/-- One file slot's images in the sizer's order: stable, then pending newest first. -/
def slotSeq (slot : ModelTables.FileSlot) : List Inode := slot.stable.toList ++ slot.pending.newest

open Fvapi.Store in
/-- The sizer's file images in table order. -/
def fileSeq (t : ModelTables.Core) : List Inode :=
  (ModelTables.entries t.files).flatMap fun x => slotSeq x.1.2

open Fvapi.Store in
theorem liveImagesBy_eq (img : Count → Inode → Count) (t : ModelTables.Core) (c : Count) :
    liveImagesBy img t c =
      (((ModelTables.entries t.inodes).map fun x => printSize (imageValue x.1.2)).sum,
        (ModelTables.entries t.inodes).length, (liveSeq t).foldl img c) := by
  unfold liveImagesBy
  rw [entries_fold (step := fun acc _ i =>
      (acc.1 + printSize (imageValue i), acc.2.1 + 1, img acc.2.2 i))]
  · rw [foldl_triple (g := fun x => printSize (imageValue x.1.2)) (h := fun c x => img c x.1.2)]
    · simp only [liveSeq, List.foldl_map, Nat.zero_add]
    · intro acc x
      rfl
  · intro acc k l
    rfl

open Fvapi.Store in
theorem liveImages_eq (t : ModelTables.Core) (c : Count) :
    liveImages t c =
      (((ModelTables.entries t.inodes).map fun x => printSize (imageValue x.1.2)).sum,
        (ModelTables.entries t.inodes).length, (liveSeq t).foldl image c) :=
  liveImagesBy_eq image t c

open Fvapi.Store in
/-- A file window's frozen object size (its pending images in any order). -/
def windowSize (inode : Nat) (stable : Option Inode) (pending : List Inode) : Nat :=
  let members := memberSize "inode" (intSize inode) +
    memberSize "pending"
      (arrSize (pending.map fun i => printSize (imageValue i)).sum pending.length)
  match stable with
  | some s => objSize (members + memberSize "stable" (printSize (imageValue s))) 3
  | none => objSize members 2

open Fvapi.Store in
theorem fileWindowBy_eq (img : Count → Inode → Count) (c : Count) (inode : Nat)
    (slot : ModelTables.FileSlot) :
    fileWindowBy img c inode slot =
      (windowSize inode slot.stable slot.pending.newest, (slotSeq slot).foldl img c) := by
  rcases slot with ⟨stable, pending⟩
  cases stable with
  | none =>
    unfold fileWindowBy windowSize slotSeq
    dsimp only
    rw [foldl_triple (g := fun i => printSize (imageValue i)) (h := img)]
    · simp only [Nat.zero_add, Option.toList, List.nil_append]
    · intro acc x
      rfl
  | some s =>
    unfold fileWindowBy windowSize slotSeq
    dsimp only
    rw [foldl_triple (g := fun i => printSize (imageValue i)) (h := img)]
    · simp only [Nat.zero_add, Option.toList, List.singleton_append, List.foldl_cons]
    · intro acc x
      rfl

open Fvapi.Store in
theorem fileWindow_eq (c : Count) (inode : Nat) (slot : ModelTables.FileSlot) :
    fileWindow c inode slot =
      (windowSize inode slot.stable slot.pending.newest, (slotSeq slot).foldl image c) :=
  fileWindowBy_eq image c inode slot

open Fvapi.Store in
theorem fileWindowsBy_eq (img : Count → Inode → Count) (t : ModelTables.Core) (c : Count) :
    fileWindowsBy img t c =
      (((ModelTables.entries t.files).map fun x =>
          windowSize x.1.1 x.1.2.stable x.1.2.pending.newest).sum,
        (ModelTables.entries t.files).length, (fileSeq t).foldl img c) := by
  unfold fileWindowsBy
  rw [entries_fold (step := fun acc inode slot =>
      (acc.1 + windowSize inode slot.stable slot.pending.newest, acc.2.1 + 1,
        (slotSeq slot).foldl img acc.2.2))]
  · rw [foldl_triple (g := fun x => windowSize x.1.1 x.1.2.stable x.1.2.pending.newest)
      (h := fun c x => (slotSeq x.1.2).foldl img c)]
    · simp only [fileSeq, List.foldl_flatMap, Nat.zero_add]
    · intro acc x
      rfl
  · intro acc k l
    simp only [fileWindowBy_eq]

open Fvapi.Store in
theorem fileWindows_eq (t : ModelTables.Core) (c : Count) :
    fileWindows t c =
      (((ModelTables.entries t.files).map fun x =>
          windowSize x.1.1 x.1.2.stable x.1.2.pending.newest).sum,
        (ModelTables.entries t.files).length, (fileSeq t).foldl image c) :=
  fileWindowsBy_eq image t c

/-- The counts array: (Σ count sizes, count). -/
theorem counts_eq (counts : List Fvapi.Store.ModelIO.Count) :
    counts.foldl (fun acc count =>
        (acc.1 + printSize (Fvapi.Store.ModelObserve.countValue count), acc.2 + 1)) (0, 0) =
      ((counts.map fun c => printSize (Fvapi.Store.ModelObserve.countValue c)).sum,
        counts.length) := by
  rw [foldl_pair]
  simp only [Nat.zero_add]

/-- The frozen counts array prints at the sizer's count pair. -/
theorem counts_size (counts : List Fvapi.Store.ModelIO.Count) :
    printSize (.arr ((Fvapi.Store.ModelObserve.sortCounts counts).map
        Fvapi.Store.ModelObserve.countValue)) =
      arrSize (counts.map fun c => printSize (Fvapi.Store.ModelObserve.countValue c)).sum
        counts.length := by
  have perm : (Fvapi.Store.ModelObserve.sortCounts counts).Perm counts := by
    unfold Fvapi.Store.ModelObserve.sortCounts
    exact List.mergeSort_perm _ _
  rw [printSize_arr, List.map_map, List.length_map, Function.comp_def, perm_sum (perm.map _),
    perm.length_eq]

/-- The events array: (Σ event sizes, count) over the retained buffer. -/
theorem events_eq (events : Array Value) :
    events.foldl (fun acc event => (acc.1 + printSize event, acc.2 + 1)) (0, 0) =
      ((events.toList.map printSize).sum, events.toList.length) := by
  rw [← Array.foldl_toList, foldl_pair]
  simp only [Nat.zero_add]

open Fvapi.Store in
theorem selectorSize_eq (t : ModelTables.Core) :
    selectorSize t = printSize (ModelObserve.selectorValue t.project) := rfl

/-- The frozen arena after one image. -/
def imageArena (arena : Fvapi.Store.ModelObserve.Arena) (inode : Fvapi.Store.Inode) :
    Fvapi.Store.ModelObserve.Arena :=
  (Fvapi.Store.ModelObserve.image arena inode).1

/-- An images-like fold, stated by its two step equations: its arena = the image arenas folded,
its values grow by one per node. -/
theorem images_shape (step : Fvapi.Store.ModelObserve.Arena × List Value → Fvapi.Store.Inode →
      Fvapi.Store.ModelObserve.Arena × List Value)
    (stepArena : ∀ acc node, (step acc node).1 = (Fvapi.Store.ModelObserve.image acc.1 node).1)
    (stepValues : ∀ acc node,
      (step acc node).2 = acc.2 ++ [(Fvapi.Store.ModelObserve.image acc.1 node).2]) :
    ∀ (nodes : List Fvapi.Store.Inode) (acc : Fvapi.Store.ModelObserve.Arena × List Value),
      (nodes.foldl step acc).1 = nodes.foldl imageArena acc.1 ∧
        (nodes.foldl step acc).2.length = acc.2.length + nodes.length
  | [], acc => by simp
  | node :: rest, acc => by
    have ih := images_shape step stepArena stepValues rest (step acc node)
    rw [List.foldl_cons, List.foldl_cons, ih.1, ih.2, stepArena, stepValues]
    refine ⟨rfl, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

theorem images_spec (arena : Fvapi.Store.ModelObserve.Arena) (nodes : List Fvapi.Store.Inode) :
    (Fvapi.Store.ModelObserve.images arena nodes).1 = nodes.foldl imageArena arena ∧
      (Fvapi.Store.ModelObserve.images arena nodes).2.length = nodes.length := by
  have key := images_shape (fun (acc : Fvapi.Store.ModelObserve.Arena × List Value) node =>
      let (arena, values) := acc
      let (arena, value) := Fvapi.Store.ModelObserve.image arena node
      (arena, values ++ [value]))
    (by intro acc node; rfl) (by intro acc node; rfl) nodes (arena, [])
  unfold Fvapi.Store.ModelObserve.images
  simpa using key

/-- The distinct bodies after one more (first-use order). -/
def addBody (bodies : List ByteArray) (b : ByteArray) : List ByteArray :=
  if b ∈ bodies then bodies else bodies ++ [b]

/-- The distinct bodies after imaging `nodes` from `bodies`. -/
def bodiesOf (nodes : List Fvapi.Store.Inode) (bodies : List ByteArray) : List ByteArray :=
  nodes.foldl (fun bodies n => addBody bodies n.bytes) bodies

theorem bodiesOf_mem : ∀ (nodes : List Fvapi.Store.Inode) (bodies : List ByteArray)
    (b : ByteArray), b ∈ bodiesOf nodes bodies ↔ b ∈ bodies ∨ ∃ n ∈ nodes, n.bytes = b
  | [], bodies, b => by simp [bodiesOf]
  | n :: rest, bodies, b => by
    have ih := bodiesOf_mem rest (addBody bodies n.bytes) b
    unfold bodiesOf at ih ⊢
    rw [List.foldl_cons, ih]
    unfold addBody
    by_cases inside : n.bytes ∈ bodies
    · simp only [inside, ↓reduceIte, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inl (h ▸ inside)
        · exact Or.inr h
    · simp only [inside, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr h

theorem bodiesOf_nodup : ∀ (nodes : List Fvapi.Store.Inode) (bodies : List ByteArray),
    bodies.Nodup → (bodiesOf nodes bodies).Nodup
  | [], _, h => h
  | n :: rest, bodies, h => by
    unfold bodiesOf
    rw [List.foldl_cons]
    apply bodiesOf_nodup rest
    unfold addBody
    by_cases inside : n.bytes ∈ bodies
    · simp only [inside, ↓reduceIte]
      exact h
    · simp only [inside, ↓reduceIte]
      rw [List.nodup_append]
      refine ⟨h, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      intro e
      exact inside (e ▸ ha)

/-- Two image sequences that are permutations of each other leave the same distinct bodies, up to
order. -/
theorem bodiesOf_perm {xs ys : List Fvapi.Store.Inode} (p : xs.Perm ys) :
    (bodiesOf xs []).Perm (bodiesOf ys []) := by
  apply (List.perm_ext_iff_of_nodup (bodiesOf_nodup xs [] List.nodup_nil)
    (bodiesOf_nodup ys [] List.nodup_nil)).mpr
  intro b
  rw [bodiesOf_mem, bodiesOf_mem]
  constructor
  · rintro (h | ⟨n, hn, e⟩)
    · exact absurd h List.not_mem_nil
    · exact Or.inr ⟨n, p.mem_iff.mp hn, e⟩
  · rintro (h | ⟨n, hn, e⟩)
    · exact absurd h List.not_mem_nil
    · exact Or.inr ⟨n, p.mem_iff.mpr hn, e⟩

/-- The frozen arena holds the distinct bodies `bodies` (first-use order), ids 34 wide. -/
structure ArenaInv (arena : Fvapi.Store.ModelObserve.Arena) (bodies : List ByteArray) :
    Prop where
  bodies : (Fvapi.Store.ModelObserve.Arena.attachments arena).map (·.data) = bodies
  wide : IdsWide (Fvapi.Store.ModelObserve.Arena.attachments arena)

theorem intern_inv (arena : Fvapi.Store.ModelObserve.Arena) (bytes : Fvapi.Store.Bytes)
    (bodies : List ByteArray) (inv : ArenaInv arena bodies) :
    ArenaInv (Fvapi.Store.ModelObserve.intern arena bytes).1 (addBody bodies bytes) := by
  have wide := (intern_wide arena bytes inv.wide).1
  refine ⟨?_, wide⟩
  unfold Fvapi.Store.ModelObserve.intern
  split
  · rename_i item found
    have mem := List.mem_of_find?_eq_some found
    have eq : item.data = bytes := by
      have := List.find?_some found
      simpa using this
    have inside : bytes ∈ bodies := by
      rw [← inv.bodies, ← eq]
      exact List.mem_map_of_mem mem
    simp only [addBody, inside, ↓reduceIte]
    exact inv.bodies
  · rename_i none_found
    have outside : bytes ∉ bodies := by
      rw [← inv.bodies]
      intro h
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp h
      have := List.find?_eq_none.mp none_found a ha
      simp [eq] at this
    simp only [addBody, outside, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
      inv.bodies]

theorem imageArena_inv (arena : Fvapi.Store.ModelObserve.Arena) (node : Fvapi.Store.Inode)
    (bodies : List ByteArray) (inv : ArenaInv arena bodies) :
    ArenaInv (imageArena arena node) (addBody bodies node.bytes) := by
  show ArenaInv (Fvapi.Store.ModelObserve.intern arena node.bytes).1 _
  exact intern_inv arena node.bytes bodies inv

theorem arena_fold : ∀ (nodes : List Fvapi.Store.Inode) (arena : Fvapi.Store.ModelObserve.Arena)
    (bodies : List ByteArray), ArenaInv arena bodies →
      ArenaInv (nodes.foldl imageArena arena) (bodiesOf nodes bodies)
  | [], _, _, inv => inv
  | n :: rest, arena, bodies, inv => by
    unfold bodiesOf
    rw [List.foldl_cons, List.foldl_cons]
    exact arena_fold rest _ _ (imageArena_inv arena n bodies inv)

/-- The sizer's running counts track the distinct bodies `bodies` (any order). -/
structure CountInv (c : Count) (bodies : List ByteArray) : Prop where
  seen : ∀ b, c.seen.contains b = true ↔ b ∈ bodies
  distinct : c.distinct = bodies.length
  metadata : c.metadata = (bodies.map fun b => printSize (metaValue b.size)).sum
  data : c.data = (bodies.map ByteArray.size).sum

theorem count_empty : CountInv {} [] :=
  ⟨fun b => by simp, rfl, rfl, rfl⟩

theorem image_inv (c : Count) (node : Fvapi.Store.Inode) (bodies : List ByteArray)
    (inv : CountInv c bodies) : CountInv (image c node) (addBody bodies node.bytes) := by
  unfold image addBody
  by_cases inside : node.bytes ∈ bodies
  · have hc : c.seen.contains node.bytes = true := (inv.seen _).2 inside
    simp only [hc, ↓reduceIte, inside]
    exact ⟨inv.seen, inv.distinct, inv.metadata, inv.data⟩
  · have hc : c.seen.contains node.bytes = false := by
      cases e : c.seen.contains node.bytes
      · rfl
      · exact absurd ((inv.seen _).1 e) inside
    simp only [hc, Bool.false_eq_true, ↓reduceIte, inside]
    refine ⟨fun b => ?_, ?_, ?_, ?_⟩
    · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, inv.seen b,
        List.mem_append, List.mem_singleton]
      rw [@eq_comm _ node.bytes b, or_comm]
    · simp only [List.length_append, List.length_singleton, inv.distinct]
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, Nat.add_zero, inv.metadata]
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, Nat.add_zero, inv.data]

theorem count_fold : ∀ (nodes : List Fvapi.Store.Inode) (c : Count) (bodies : List ByteArray),
    CountInv c bodies → CountInv (nodes.foldl image c) (bodiesOf nodes bodies)
  | [], _, _, inv => inv
  | n :: rest, c, bodies, inv => by
    unfold bodiesOf
    rw [List.foldl_cons, List.foldl_cons]
    exact count_fold rest _ _ (image_inv c n bodies inv)

open Fvapi.Store in
theorem imageArena_wide (arena : Fvapi.Store.ModelObserve.Arena) (node : Inode)
    (wide : IdsWide (Fvapi.Store.ModelObserve.Arena.attachments arena)) :
    IdsWide (Fvapi.Store.ModelObserve.Arena.attachments (imageArena arena node)) := by
  show IdsWide (Fvapi.Store.ModelObserve.Arena.attachments
    (Fvapi.Store.ModelObserve.intern arena node.bytes).1)
  exact (intern_wide arena node.bytes wide).1

open Fvapi.Store in
/-- One frozen file step: its arena images the window's values; its new object prints at
`windowSize`. -/
theorem fileStep_spec (acc : Fvapi.Store.ModelObserve.Arena × List Value) (w : FileWindow)
    (wide : IdsWide (Fvapi.Store.ModelObserve.Arena.attachments acc.1)) :
    (fileStep acc w).1 = w.Values.foldl imageArena acc.1 ∧
      IdsWide (Fvapi.Store.ModelObserve.Arena.attachments (fileStep acc w).1) ∧
      ∃ v, (fileStep acc w).2 = acc.2 ++ [v] ∧
        printSize v = windowSize w.inode w.stable w.pending := by
  rcases w with ⟨inode, stable, pending⟩
  cases stable with
  | none =>
    have spec := images_spec acc.1 pending
    have sz := images_size acc.1 pending wide
    unfold fileStep windowSize FileWindow.Values
    dsimp only
    refine ⟨?_, sz.1, _, rfl, ?_⟩
    · rw [spec.1]
      rfl
    · simp only [List.append_nil, printSize_object, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_cons, List.length_nil, printSize_int, printSize_arr, sz.2,
        spec.2, Nat.add_zero]
  | some s =>
    have wideS : IdsWide (Fvapi.Store.ModelObserve.Arena.attachments
        (Fvapi.Store.ModelObserve.image acc.1 s).1) := imageArena_wide acc.1 s wide
    have spec := images_spec (Fvapi.Store.ModelObserve.image acc.1 s).1 pending
    have sz := images_size (Fvapi.Store.ModelObserve.image acc.1 s).1 pending wideS
    unfold fileStep windowSize FileWindow.Values
    dsimp only
    refine ⟨?_, sz.1, _, rfl, ?_⟩
    · rw [spec.1]
      rfl
    · simp only [List.cons_append, List.nil_append, printSize_object, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, printSize_int,
        printSize_arr, sz.2, spec.2, image_size acc.1 s wide, Nat.add_zero, Nat.add_assoc]

open Fvapi.Store in
/-- The frozen file loop: its arena images every window's values in order; its objects print at
the windows' sizes. -/
theorem files_fold : ∀ (ws : List FileWindow) (acc : Fvapi.Store.ModelObserve.Arena × List Value),
    IdsWide (Fvapi.Store.ModelObserve.Arena.attachments acc.1) →
      (ws.foldl fileStep acc).1 = (ws.flatMap FileWindow.Values).foldl imageArena acc.1 ∧
      IdsWide (Fvapi.Store.ModelObserve.Arena.attachments (ws.foldl fileStep acc).1) ∧
      ((ws.foldl fileStep acc).2.map printSize).sum =
        (acc.2.map printSize).sum + (ws.map fun w => windowSize w.inode w.stable w.pending).sum ∧
      (ws.foldl fileStep acc).2.length = acc.2.length + ws.length
  | [], acc, wide => by simp [wide]
  | w :: ws, acc, wide => by
    obtain ⟨arenaEq, wide', v, valuesEq, vsize⟩ := fileStep_spec acc w wide
    have ih := files_fold ws (fileStep acc w) wide'
    rw [List.foldl_cons]
    refine ⟨?_, ih.2.1, ?_, ?_⟩
    · rw [ih.1, arenaEq, List.flatMap_cons, List.foldl_append]
    · rw [ih.2.2.1, valuesEq]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, vsize] <;> omega
    · rw [ih.2.2.2, valuesEq]
      simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

open Fvapi.Store in
theorem live_perm (t : ModelTables.Core) : (sortedLive t.project).Perm (liveSeq t) := by
  unfold sortedLive liveSeq
  refine (List.mergeSort_perm _ _).trans ?_
  simp only [ModelTables.Core.project, ModelTables.sortE]
  exact (List.mergeSort_perm _ _).map _

open Fvapi.Store in
theorem live_sum (t : ModelTables.Core) (f : Inode → Nat) :
    ((sortedLive t.project).map f).sum =
      ((ModelTables.entries t.inodes).map fun x => f x.1.2).sum := by
  rw [perm_sum ((live_perm t).map f), liveSeq, List.map_map]
  rfl

open Fvapi.Store in
theorem live_len (t : ModelTables.Core) :
    (sortedLive t.project).length = (ModelTables.entries t.inodes).length := by
  rw [(live_perm t).length_eq, liveSeq, List.length_map]

open Fvapi.Store in
theorem files_perm (t : ModelTables.Core) :
    (sortedFiles t.project).Perm
      ((ModelTables.entries t.files).map ModelTables.Core.fileValue) := by
  unfold sortedFiles
  refine (List.mergeSort_perm _ _).trans ?_
  simp only [ModelTables.Core.project, ModelTables.sortE]
  exact (List.mergeSort_perm _ _).map _

open Fvapi.Store in
theorem windowSize_reverse (inode : Nat) (stable : Option Inode) (pending : List Inode) :
    windowSize inode stable pending.reverse = windowSize inode stable pending := by
  unfold windowSize
  simp only [List.map_reverse, List.sum_reverse_nat, List.length_reverse]

open Fvapi.Store in
theorem files_sum (t : ModelTables.Core) :
    ((sortedFiles t.project).map fun w => windowSize w.inode w.stable w.pending).sum =
      ((ModelTables.entries t.files).map fun x =>
        windowSize x.1.1 x.1.2.stable x.1.2.pending.newest).sum := by
  rw [perm_sum ((files_perm t).map _)]
  simp only [List.map_map, Function.comp_def, ModelTables.Core.fileValue,
    FvapiProof.Store.Hist.map_eq, FvapiProof.Store.Hist.toList_def, List.map_id,
    windowSize_reverse]

open Fvapi.Store in
theorem files_len (t : ModelTables.Core) :
    (sortedFiles t.project).length = (ModelTables.entries t.files).length := by
  rw [(files_perm t).length_eq, List.length_map]

open Fvapi.Store in
theorem dirs_size (t : ModelTables.Core) :
    printSize (.arr ((sortedDirs t.project).map dirObject)) =
      arrSize (directoryWindows t).1 (directoryWindows t).2 :=
  directories_size t _

theorem project_root (t : Fvapi.Store.ModelTables.Core) : t.project.root = t.root := rfl
theorem project_parent (t : Fvapi.Store.ModelTables.Core) : t.project.parent = t.parent := rfl
theorem project_lock (t : Fvapi.Store.ModelTables.Core) : t.project.lock = t.lock := rfl

theorem wide_empty : IdsWide (Fvapi.Store.ModelObserve.Arena.attachments
    (Fvapi.Store.ModelObserve.Arena.mk [])) := by
  intro a h
  cases h

open Fvapi.Store in
/-- The frozen model value (over a machine whose persistence is the tables' projection) prints at
the sizer's `modelSize`. -/
theorem model_size (m : Fvapi.Store.ModelIO.MachineOf Persistence) (t : ModelTables.Core)
    (hp : m.persistence = t.project) (c c' : Count) :
    printSize (windowsR m).2 =
      modelSize t ((liveImages t c).1, (liveImages t c).2.1) (liveBindings t)
        ((fileWindows t c').1, (fileWindows t c').2.1) (directoryWindows t) := by
  have hLive := images_size _ (sortedLive t.project) wide_empty
  have hLiveLen := (images_spec (Fvapi.Store.ModelObserve.Arena.mk []) (sortedLive t.project)).2
  have hFiles := files_fold (sortedFiles t.project)
    ((Fvapi.Store.ModelObserve.images (Fvapi.Store.ModelObserve.Arena.mk [])
      (sortedLive t.project)).1, []) hLive.1
  unfold windowsR modelSize
  rw [hp]
  dsimp only
  rw [printSize_object]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  rw [printSize_object]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  rw [dirs_size, liveBindings_size]
  simp only [printSize_int, printSize_arr, hLive.2, hLiveLen, hFiles.2.2.1, hFiles.2.2.2,
    ← selectorSize_eq, liveImages_eq, fileWindows_eq,
    live_sum t (fun n => printSize (imageValue n)), live_len, files_sum, files_len, project_root,
    project_parent, project_lock, List.map_nil, List.sum_nil, List.length_nil, Nat.add_zero,
    Nat.zero_add, Nat.add_assoc]

open private Fvapi.Store.DevProtocol.attachmentMeta from Fvapi.Store.DevProtocol

theorem strSize_hex64 : strSize hex64 = 66 := by
  rw [hex64, strSize_hex]
  simp [ByteArray.size]

/-- An attachment's frozen metadata prints at `metaValue` of its size (id 34 wide; the sha256
digest 32 bytes under E-A28). -/
theorem attachmentMeta_size (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (a : Fvapi.Store.DevProtocol.Attachment) (wide : strSize a.id = 34)
    (small : a.data.size ≤ Fvapi.Store.maxNumber) :
    printSize (Fvapi.Store.DevProtocol.attachmentMeta a) = printSize (metaValue a.data.size) := by
  unfold Fvapi.Store.DevProtocol.attachmentMeta metaValue
  simp only [printSize_object, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, printSize, wide, strSize_id32, strSize_hex64, strSize_hex,
    shape a.data small]

theorem blobs_size (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (atts : List Fvapi.Store.DevProtocol.Attachment) (wide : IdsWide atts)
    (small : ∀ a ∈ atts, a.data.size ≤ Fvapi.Store.maxNumber) :
    printSize (.arr (atts.map Fvapi.Store.DevProtocol.attachmentMeta)) =
      arrSize (atts.map fun a => printSize (metaValue a.data.size)).sum atts.length := by
  rw [printSize_arr, List.map_map, List.length_map]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact attachmentMeta_size shape a (wide a ha) (small a ha)

open Fvapi.Store in
/-- The frozen observation value (restated from `encode`, its header computed). -/
def observationR (m : Fvapi.Store.ModelIO.MachineOf Persistence)
    (arena : Fvapi.Store.ModelObserve.Arena) (model : Value) : Value :=
  Value.object [("sequence", .int m.sequence),
    ("counts", .arr ((ModelObserve.sortCounts m.counts).map ModelObserve.countValue)),
    ("events", .arr m.events.toList), ("model", model),
    ("attachments", .arr ((Fvapi.Store.ModelObserve.Arena.attachments arena).map
      Fvapi.Store.DevProtocol.attachmentMeta))]

theorem completeHeader_eq (atts : List Fvapi.Store.DevProtocol.Attachment) :
    Fvapi.Store.DevProtocol.completeHeader (.object []) atts =
      .ok (Value.object [("blobs", .arr (atts.map Fvapi.Store.DevProtocol.attachmentMeta))]) := by
  simp [Fvapi.Store.DevProtocol.completeHeader, Fvapi.Store.DevProtocol.headed, Value.object,
    Value.sortMembers]

theorem field_blobs (x : Value) : Fvapi.Store.field (Value.object [("blobs", x)]) "blobs" = x := by
  simp [Fvapi.Store.field, Fvapi.Store.member, Value.object, Value.sortMembers]

open Fvapi.Store in
/-- The frozen `encode`: its header never fails; the guard decides over the restated value. -/
theorem encode_eq (m : Fvapi.Store.ModelIO.MachineOf Persistence) :
    ModelObserve.encode m =
      if min m.byteLimit 16777216 <
            (print (observationR m (Fvapi.Store.ModelObserve.windows m).1
              (Fvapi.Store.ModelObserve.windows m).2)).size +
            ((Fvapi.Store.ModelObserve.Arena.attachments
              (Fvapi.Store.ModelObserve.windows m).1).map fun item => item.data.size).sum ∨
          1024 < (Fvapi.Store.ModelObserve.Arena.attachments
            (Fvapi.Store.ModelObserve.windows m).1).length then pure none
      else pure (some (observationR m (Fvapi.Store.ModelObserve.windows m).1
        (Fvapi.Store.ModelObserve.windows m).2,
        Fvapi.Store.ModelObserve.Arena.attachments (Fvapi.Store.ModelObserve.windows m).1)) := by
  unfold ModelObserve.encode
  rcases w : Fvapi.Store.ModelObserve.windows m with ⟨arena, model⟩
  simp only [completeHeader_eq, Bind.bind, Except.bind, field_blobs, observationR]
  rfl

theorem le_sum_of_mem : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.sum
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, a, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | h
    · omega
    · have := le_sum_of_mem h
      omega

theorem flatMap_perm_left {α β : Type} {f g : α → List β} :
    ∀ (l : List α), (∀ a ∈ l, (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => List.Perm.refl _
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a (by simp)).append
      (flatMap_perm_left l fun b hb => h b (List.mem_cons_of_mem a hb))

open Fvapi.Store in
/-- The frozen encoder's image order is a permutation of the sizer's. -/
theorem seq_perm (t : ModelTables.Core) :
    (sortedLive t.project ++ (sortedFiles t.project).flatMap FileWindow.Values).Perm
      (liveSeq t ++ fileSeq t) := by
  refine (live_perm t).append (((files_perm t).flatMap_right _).trans ?_)
  rw [List.flatMap_map]
  unfold fileSeq
  apply flatMap_perm_left
  intro x _
  simp only [FileWindow.Values, ModelTables.Core.fileValue, slotSeq,
    FvapiProof.Store.Hist.map_eq, FvapiProof.Store.Hist.toList_def, List.map_id]
  exact (List.reverse_perm _).append_left _

open Fvapi.Store in
theorem windowsR_arena (m : Fvapi.Store.ModelIO.MachineOf Persistence) :
    (windowsR m).1 = (sortedLive m.persistence ++
      (sortedFiles m.persistence).flatMap FileWindow.Values).foldl imageArena
        (Fvapi.Store.ModelObserve.Arena.mk []) := by
  have hLive := images_size _ (sortedLive m.persistence) wide_empty
  have hFiles := files_fold (sortedFiles m.persistence)
    ((Fvapi.Store.ModelObserve.images (Fvapi.Store.ModelObserve.Arena.mk [])
      (sortedLive m.persistence)).1, []) hLive.1
  unfold windowsR
  dsimp only
  rw [hFiles.1]
  simp only [List.foldl_append,
    (images_spec (Fvapi.Store.ModelObserve.Arena.mk []) (sortedLive m.persistence)).1]

open Fvapi.Store in
theorem charge_count (t : ModelTables.Core) :
    (fileWindows t (liveImages t {}).2.2).2.2 = (liveSeq t ++ fileSeq t).foldl image {} := by
  simp only [fileWindows_eq, liveImages_eq, List.foldl_append]

theorem atts_meta {arena : Fvapi.Store.ModelObserve.Arena} {bodies : List ByteArray}
    (inv : ArenaInv arena bodies) :
    ((Fvapi.Store.ModelObserve.Arena.attachments arena).map fun a =>
        printSize (metaValue a.data.size)).sum =
      (bodies.map fun b => printSize (metaValue b.size)).sum := by
  rw [← inv.bodies, List.map_map]
  rfl

theorem atts_data {arena : Fvapi.Store.ModelObserve.Arena} {bodies : List ByteArray}
    (inv : ArenaInv arena bodies) :
    ((Fvapi.Store.ModelObserve.Arena.attachments arena).map fun a => a.data.size).sum =
      (bodies.map ByteArray.size).sum := by
  rw [← inv.bodies, List.map_map]
  rfl

theorem atts_len {arena : Fvapi.Store.ModelObserve.Arena} {bodies : List ByteArray}
    (inv : ArenaInv arena bodies) :
    (Fvapi.Store.ModelObserve.Arena.attachments arena).length = bodies.length := by
  rw [← inv.bodies, List.length_map]

theorem map_sequence {σ τ : Type} (f : σ → τ) (m : Fvapi.Store.ModelIO.MachineOf σ) :
    (m.map f).sequence = m.sequence := rfl

theorem map_counts {σ τ : Type} (f : σ → τ) (m : Fvapi.Store.ModelIO.MachineOf σ) :
    (m.map f).counts = m.counts := rfl

theorem map_events {σ τ : Type} (f : σ → τ) (m : Fvapi.Store.ModelIO.MachineOf σ) :
    (m.map f).events = m.events := rfl

theorem map_byteLimit {σ τ : Type} (f : σ → τ) (m : Fvapi.Store.ModelIO.MachineOf σ) :
    (m.map f).byteLimit = m.byteLimit := rfl

open Fvapi.Store in
/-- The frozen arena over the projection holds the distinct bodies of its image order. -/
theorem arena_inv (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables) :
    ArenaInv (windowsR (machine.map ModelTables.Tables.project)).1
      (bodiesOf (sortedLive machine.persistence.core.project ++
        (sortedFiles machine.persistence.core.project).flatMap FileWindow.Values) []) := by
  have hp : (machine.map ModelTables.Tables.project).persistence =
      machine.persistence.core.project := rfl
  rw [windowsR_arena, hp]
  exact arena_fold _ _ _ ⟨rfl, wide_empty⟩

open Fvapi.Store in
/-- The sizer's final counts hold the distinct bodies of its image order. -/
theorem count_inv (t : ModelTables.Core) :
    CountInv (fileWindows t (liveImages t {}).2.2).2.2 (bodiesOf (liveSeq t ++ fileSeq t) []) := by
  rw [charge_count]
  exact count_fold _ _ _ count_empty

open Fvapi.Store in
/-- With every distinct body inside E-A28's admissible size, the sizer's charge = the frozen
encoder's guard inputs over the projection (printed observation + distinct raw bytes, attachment
count). -/
theorem charge_exact (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables)
    (small : ∀ b ∈ bodiesOf (liveSeq machine.persistence.core ++ fileSeq machine.persistence.core)
      [], b.size ≤ maxNumber) :
    charge machine =
      ((print (observationR (machine.map ModelTables.Tables.project)
          (windowsR (machine.map ModelTables.Tables.project)).1
          (windowsR (machine.map ModelTables.Tables.project)).2)).size +
        ((Fvapi.Store.ModelObserve.Arena.attachments
          (windowsR (machine.map ModelTables.Tables.project)).1).map fun a => a.data.size).sum,
        (Fvapi.Store.ModelObserve.Arena.attachments
          (windowsR (machine.map ModelTables.Tables.project)).1).length) := by
  have arenaInv := arena_inv machine
  have countInv := count_inv machine.persistence.core
  have perm := bodiesOf_perm (seq_perm machine.persistence.core)
  have smallAtts : ∀ a ∈ Fvapi.Store.ModelObserve.Arena.attachments
      (windowsR (machine.map ModelTables.Tables.project)).1, a.data.size ≤ maxNumber := by
    intro a ha
    have inside := arenaInv.bodies ▸ List.mem_map_of_mem
      (f := fun a : Fvapi.Store.DevProtocol.Attachment => a.data) ha
    exact small _ (perm.mem_iff.mp inside)
  have hMeta := perm_sum (perm.map fun b => printSize (metaValue b.size))
  have hData := perm_sum (perm.map ByteArray.size)
  have hLen := perm.length_eq
  unfold charge tally tallyBy observationSize
  dsimp only
  rw [← FvapiProof.Json.Size.printSize_eq]
  unfold observationR
  rw [printSize_object]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  rw [counts_size, blobs_size shape _ arenaInv.wide smallAtts,
    model_size (machine.map ModelTables.Tables.project) machine.persistence.core rfl {}
      (liveImages machine.persistence.core {}).2.2]
  simp only [printSize_int, printSize_arr, map_sequence, map_counts, map_events,
    atts_meta arenaInv, atts_data arenaInv, atts_len arenaInv, hMeta, hData, hLen, counts_eq,
    events_eq, countInv.metadata, countInv.distinct, countInv.data, Nat.add_zero, Nat.zero_add,
    Nat.add_assoc]

theorem fits_def (machine : Fvapi.Store.ModelIO.MachineOf Fvapi.Store.ModelTables.Tables) :
    fits machine = !(Decidable.decide (min machine.byteLimit 16777216 < (charge machine).1) ||
      Decidable.decide (1024 < (charge machine).2)) := rfl

open Fvapi.Store in
/-- SW-N26a decision: the frozen inline encoder over the projection answers `some` (the restated
value + the arena's attachments) exactly when the count-only sizer `fits`, else `none`. -/
theorem encode_fits (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables) :
    ModelObserve.encode (machine.map ModelTables.Tables.project) =
      if fits machine then
        pure (some (observationR (machine.map ModelTables.Tables.project)
            (windowsR (machine.map ModelTables.Tables.project)).1
            (windowsR (machine.map ModelTables.Tables.project)).2,
          Fvapi.Store.ModelObserve.Arena.attachments
            (windowsR (machine.map ModelTables.Tables.project)).1))
      else pure none := by
  rw [encode_eq, windows_eq, fits_def, map_byteLimit]
  by_cases hsmall : ∀ b ∈ bodiesOf (liveSeq machine.persistence.core ++
      fileSeq machine.persistence.core) [], b.size ≤ maxNumber
  · rw [charge_exact shape machine hsmall]
    by_cases hA : min machine.byteLimit 16777216 <
        (print (observationR (machine.map ModelTables.Tables.project)
          (windowsR (machine.map ModelTables.Tables.project)).1
          (windowsR (machine.map ModelTables.Tables.project)).2)).size +
        ((Fvapi.Store.ModelObserve.Arena.attachments
          (windowsR (machine.map ModelTables.Tables.project)).1).map fun a => a.data.size).sum
    · simp [hA]
    · by_cases hB : 1024 < (Fvapi.Store.ModelObserve.Arena.attachments
          (windowsR (machine.map ModelTables.Tables.project)).1).length
      · simp [hB]
      · simp [hA, hB]
  · have big : ∃ b ∈ bodiesOf (liveSeq machine.persistence.core ++
        fileSeq machine.persistence.core) [], maxNumber < b.size := by
      refine Classical.byContradiction fun none => hsmall fun b hb => ?_
      exact Nat.le_of_not_lt fun lt => none ⟨b, hb, lt⟩
    obtain ⟨b, hb, hbig⟩ := big
    have arenaInv := arena_inv machine
    have countInv := count_inv machine.persistence.core
    have perm := bodiesOf_perm (seq_perm machine.persistence.core)
    have bound : 16777216 ≤ maxNumber := by
      unfold Fvapi.Store.maxNumber
      omega
    have sizer : maxNumber < (charge machine).1 := by
      have := le_sum_of_mem (List.mem_map_of_mem (f := ByteArray.size) hb)
      unfold charge tally tallyBy
      simp only [countInv.data]
      omega
    have frozen : maxNumber < ((Fvapi.Store.ModelObserve.Arena.attachments
        (windowsR (machine.map ModelTables.Tables.project)).1).map fun a => a.data.size).sum := by
      rw [atts_data arenaInv]
      have := le_sum_of_mem (List.mem_map_of_mem (f := ByteArray.size) (perm.mem_iff.mpr hb))
      omega
    have hA : min machine.byteLimit 16777216 <
        (print (observationR (machine.map ModelTables.Tables.project)
          (windowsR (machine.map ModelTables.Tables.project)).1
          (windowsR (machine.map ModelTables.Tables.project)).2)).size +
        ((Fvapi.Store.ModelObserve.Arena.attachments
          (windowsR (machine.map ModelTables.Tables.project)).1).map fun a => a.data.size).sum := by
      have := Nat.min_le_right machine.byteLimit 16777216
      omega
    have hS : min machine.byteLimit 16777216 < (charge machine).1 := by
      have := Nat.min_le_right machine.byteLimit 16777216
      omega
    simp [hA, hS]

theorem charge_tally (machine : Fvapi.Store.ModelIO.MachineOf Fvapi.Store.ModelTables.Tables) :
    charge machine =
      ((tally machine).1 + (tally machine).2.data, (tally machine).2.distinct) := rfl

theorem fitsOf_tally (machine : Fvapi.Store.ModelIO.MachineOf Fvapi.Store.ModelTables.Tables) :
    fitsOf machine.byteLimit (tally machine) = fits machine := rfl

open Fvapi.Store in
/-- The tally's counts = the sizer's counts over its image order. -/
theorem tally_counts (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables) :
    (tally machine).2 =
      (fileWindows machine.persistence.core (liveImages machine.persistence.core {}).2.2).2.2 :=
  rfl

open Fvapi.Store in
/-- A fitting count bounds every distinct body (so E-A28's digest width applies to each). -/
theorem small_of_fits (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables)
    (h : fits machine = true) :
    ∀ b ∈ bodiesOf (liveSeq machine.persistence.core ++ fileSeq machine.persistence.core) [],
      b.size ≤ maxNumber := by
  intro b hb
  have countInv := count_inv machine.persistence.core
  have inside := le_sum_of_mem (List.mem_map_of_mem (f := ByteArray.size) hb)
  rw [← countInv.data, ← tally_counts] at inside
  rw [fits_def, charge_tally] at h
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at h
  have := Nat.min_le_right machine.byteLimit 16777216
  have bound : 16777216 ≤ maxNumber := by
    unfold Fvapi.Store.maxNumber
    omega
  omega

open Fvapi.Store in
/-- Small distinct bodies ⇒ small frozen attachments. -/
theorem atts_small (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables)
    (small : ∀ b ∈ bodiesOf (liveSeq machine.persistence.core ++ fileSeq machine.persistence.core)
      [], b.size ≤ maxNumber) :
    ∀ a ∈ Fvapi.Store.ModelObserve.Arena.attachments
      (windowsR (machine.map ModelTables.Tables.project)).1, a.data.size ≤ maxNumber := by
  have arenaInv := arena_inv machine
  have perm := bodiesOf_perm (seq_perm machine.persistence.core)
  intro a ha
  have inside := arenaInv.bodies ▸ List.mem_map_of_mem
    (f := fun a : Fvapi.Store.DevProtocol.Attachment => a.data) ha
  exact small _ (perm.mem_iff.mp inside)

open Fvapi.Store in
/-- The tally's parts = the frozen encoder's guard inputs apart: the printed observation, the
distinct raw bytes, the attachment count, the outer metadata sizes. -/
theorem tally_exact (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables)
    (small : ∀ b ∈ bodiesOf (liveSeq machine.persistence.core ++ fileSeq machine.persistence.core)
      [], b.size ≤ maxNumber) :
    (tally machine).1 =
        (print (observationR (machine.map ModelTables.Tables.project)
          (windowsR (machine.map ModelTables.Tables.project)).1
          (windowsR (machine.map ModelTables.Tables.project)).2)).size ∧
      (tally machine).2.data = ((Fvapi.Store.ModelObserve.Arena.attachments
        (windowsR (machine.map ModelTables.Tables.project)).1).map fun a => a.data.size).sum ∧
      (tally machine).2.distinct = (Fvapi.Store.ModelObserve.Arena.attachments
        (windowsR (machine.map ModelTables.Tables.project)).1).length ∧
      (tally machine).2.metadata = ((Fvapi.Store.ModelObserve.Arena.attachments
        (windowsR (machine.map ModelTables.Tables.project)).1).map fun a =>
          printSize (metaValue a.data.size)).sum := by
  have arenaInv := arena_inv machine
  have countInv := count_inv machine.persistence.core
  have perm := bodiesOf_perm (seq_perm machine.persistence.core)
  have exact := charge_exact shape machine small
  rw [charge_tally] at exact
  have hData : (tally machine).2.data = ((Fvapi.Store.ModelObserve.Arena.attachments
      (windowsR (machine.map ModelTables.Tables.project)).1).map fun a => a.data.size).sum := by
    rw [tally_counts, countInv.data, atts_data arenaInv]
    exact (perm_sum (perm.map ByteArray.size)).symm
  have hLen : (tally machine).2.distinct = (Fvapi.Store.ModelObserve.Arena.attachments
      (windowsR (machine.map ModelTables.Tables.project)).1).length := by
    rw [tally_counts, countInv.distinct, atts_len arenaInv]
    exact perm.length_eq.symm
  have hMeta : (tally machine).2.metadata = ((Fvapi.Store.ModelObserve.Arena.attachments
      (windowsR (machine.map ModelTables.Tables.project)).1).map fun a =>
        printSize (metaValue a.data.size)).sum := by
    rw [tally_counts, countInv.metadata, atts_meta arenaInv]
    exact (perm_sum (perm.map fun b => printSize (metaValue b.size))).symm
  refine ⟨?_, hData, hLen, hMeta⟩
  have first := congrArg Prod.fst exact
  simp only at first
  omega

theorem over_image (limit : Nat) (c : Count) (inode : Fvapi.Store.Inode)
    (h : over limit c = true) : over limit (image c inode) = true := by
  unfold over at h ⊢
  unfold image
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  split
  · exact h
  · dsimp only
    omega

theorem foldl_over (limit : Nat) : ∀ (xs : List Fvapi.Store.Inode) (c : Count),
    over limit c = true → over limit (xs.foldl image c) = true
  | [], _, h => h
  | x :: xs, c, h => foldl_over limit xs _ (over_image limit c x h)

theorem foldl_cut_stays (limit : Nat) : ∀ (xs : List Fvapi.Store.Inode) (c : Count),
    over limit c = true → xs.foldl (imageCut limit) c = c
  | [], _, _ => rfl
  | x :: xs, c, h => by
    have stay : imageCut limit c x = c := by
      unfold imageCut
      simp only [h, ↓reduceIte]
    rw [List.foldl_cons, stay]
    exact foldl_cut_stays limit xs c h

/-- The early-exit count: a result that leaves the decision open is the exact count; a fixed
decision is the exact count's decision. -/
theorem foldl_cut (limit : Nat) : ∀ (xs : List Fvapi.Store.Inode) (c : Count),
    (over limit (xs.foldl (imageCut limit) c) = false →
        xs.foldl (imageCut limit) c = xs.foldl image c) ∧
      (over limit (xs.foldl (imageCut limit) c) = true → over limit (xs.foldl image c) = true)
  | [], _ => ⟨fun _ => rfl, fun h => h⟩
  | x :: xs, c => by
    rw [List.foldl_cons, List.foldl_cons]
    cases hc : over limit c with
    | true =>
      have stay : imageCut limit c x = c := by
        unfold imageCut
        simp only [hc, ↓reduceIte]
      rw [stay, foldl_cut_stays limit xs c hc]
      refine ⟨fun h => ?_, fun _ => foldl_over limit xs _ (over_image limit c x hc)⟩
      rw [hc] at h
      cases h
    | false =>
      have step : imageCut limit c x = image c x := by
        unfold imageCut
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [step]
      exact foldl_cut limit xs (image c x)

open Fvapi.Store in
/-- A tally's counts = its image step folded over the sizer's image order. -/
theorem tallyBy_count (img : Count → Inode → Count)
    (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables) :
    (tallyBy img machine).2 =
      (liveSeq machine.persistence.core ++ fileSeq machine.persistence.core).foldl img {} := by
  unfold tallyBy
  simp only [liveImagesBy_eq, fileWindowsBy_eq, List.foldl_append]

open Fvapi.Store in
/-- Two image steps with the same final counts give the same tally. -/
theorem tallyBy_congr (img₁ img₂ : Count → Inode → Count)
    (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables)
    (same : (liveSeq machine.persistence.core ++ fileSeq machine.persistence.core).foldl img₁ {} =
      (liveSeq machine.persistence.core ++ fileSeq machine.persistence.core).foldl img₂ {}) :
    tallyBy img₁ machine = tallyBy img₂ machine := by
  unfold tallyBy
  simp only [liveImagesBy_eq, fileWindowsBy_eq, ← List.foldl_append, same]

open Fvapi.Store in
/-- SW-N26a early exit: the shipped tally decides as the exact tally, and is the exact tally
whenever the decision is a fit. -/
theorem tallyCut_spec (machine : Fvapi.Store.ModelIO.MachineOf ModelTables.Tables) :
    fitsOf machine.byteLimit (tallyCut machine) = fits machine ∧
      (fits machine = true → tallyCut machine = tally machine) := by
  have cut := foldl_cut (min machine.byteLimit 16777216)
    (liveSeq machine.persistence.core ++ fileSeq machine.persistence.core) {}
  cases open_ : over (min machine.byteLimit 16777216)
      ((liveSeq machine.persistence.core ++ fileSeq machine.persistence.core).foldl
        (imageCut (min machine.byteLimit 16777216)) {}) with
  | false =>
    have same : tallyCut machine = tally machine :=
      tallyBy_congr _ _ machine (cut.1 open_)
    exact ⟨by rw [same]; rfl, fun _ => same⟩
  | true =>
    have full := cut.2 open_
    have overCut : over (min machine.byteLimit 16777216) (tallyCut machine).2 = true := by
      unfold tallyCut
      rw [tallyBy_count]
      exact open_
    have overFull : over (min machine.byteLimit 16777216) (tally machine).2 = true := by
      unfold tally
      rw [tallyBy_count]
      exact full
    have no : ∀ measured : Nat × Count, over (min machine.byteLimit 16777216) measured.2 = true →
        fitsOf machine.byteLimit measured = false := by
      intro measured fixed
      unfold over at fixed
      unfold fitsOf
      simp only [Bool.or_eq_true, decide_eq_true_eq] at fixed
      simp only [Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq]
      omega
    have cutNo := no _ overCut
    have fullNo : fits machine = false := no _ overFull
    exact ⟨by rw [cutNo, fullNo], fun yes => by rw [fullNo] at yes; cases yes⟩

theorem fitsCut_eq (machine : Fvapi.Store.ModelIO.MachineOf Fvapi.Store.ModelTables.Tables) :
    fitsCut machine = fits machine := (tallyCut_spec machine).1

end FvapiProof.Store.N26Size
