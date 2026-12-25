import FvapiProof.Store.N22Unique
import FvapiProof.Store.N22Cuts
import FvapiProof.Store.SurfacePrivate

open private Fvapi.Store.DevCrash.imageFile from Fvapi.Store.DevCrash

/-! Store walks SW-N22, admitted crash install (reviewer-34 S2): the decoder issues one choice per
sorted file window (its stable inode, none, or a payload of that window with new bytes) and one
deduplicated name list per sorted directory window, so on a persistence with unique identities +
window-id payloads its image has unique inode ids and unique names per parent; the frozen list
install over that image keeps `UniqueIds` + `FileIdsP`, so the shipped re-keyed crash machine
carries `RuntimeInv`. No `Image.Valid`; a name to an absent inode stays (reviewer-34 S6). -/
namespace FvapiProof.Store.N22Crash

open Fvapi.Store Fvapi.Store.ModelTables Fvapi.Json FvapiProof.Store.N22Unique
open FvapiProof.Store.N22Exact.Core (VersionsOwned)

set_option hygiene false in
/-- Splits a do-block hypothesis `ran` into its exits (ifs, matches, binds). -/
local macro "exits" : tactic => `(tactic| (
  try dsimp only at ran
  repeat' (first
    | (simp only [pure_bind] at ran; try dsimp only at ran)
    | (split at ran <;> try dsimp only at ran)
    | (obtain ⟨_, _, ran⟩ := FvapiProof.Store.N22Cuts.bind_ok ran
       try dsimp only at ran))))

/-- Two lists related position by position (core has no `Forall₂`). -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairs R [] []
  | cons {a : α} {b : β} {l : List α} {r : List β} : R a b → Pairs R l r → Pairs R (a :: l) (b :: r)

theorem Pairs.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l : List α} {r : List β}, Pairs R l r → Pairs S l r
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab rest => .cons (h _ _ hab) (Pairs.imp h rest)

theorem Pairs.imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {r : List β}, (∀ a ∈ l, ∀ b, R a b → S a b) → Pairs R l r → Pairs S l r
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, h, .cons hab rest =>
    .cons (h _ List.mem_cons_self _ hab)
      (Pairs.imp_mem (fun a inside => h a (List.mem_cons_of_mem _ inside)) rest)

theorem throw_ne_ok {ε α : Type} {e : ε} {a : α} : (throw e : Except ε α) ≠ .ok a := by
  intro thrown
  cases thrown

theorem mapM_pairs {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → Pairs (fun a b => f a = .ok b) l r
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Pairs.nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => simp [ha, bind, Except.bind] at h
    | ok b =>
      cases hl : l.mapM f with
      | error e => simp [ha, hl, bind, Except.bind] at h
      | ok bs =>
        simp only [ha, hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact Pairs.cons ha (mapM_pairs hl)

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun inside => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at inside
    simp at inside
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem stable_mem {w : FileWindow} {n : Inode} (h : w.stable = some n) :
    n ∈ w.Values := by
  unfold FileWindow.Values
  rw [h]
  simp

/-- One crash file choice: the window's stable inode, none, or a payload of it with new bytes. -/
theorem imageFile_id {w : FileWindow} {v : Value} {a : List DevProtocol.Attachment}
    {x : Option Inode} (ids : ∀ n ∈ w.Values, n.id = w.inode)
    (ran : Fvapi.Store.DevCrash.imageFile w v a = .ok x) : ∀ n, x = some n → n.id = w.inode := by
  unfold Fvapi.Store.DevCrash.imageFile at ran
  split at ran
  · simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact fun n found => ids n (stable_mem found)
  · simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    intro n found
    cases found
  · split at ran
    · rename_i shape hshape
      split at ran
      · simp only [pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        intro n found
        cases found
        exact ids shape (List.mem_of_getLast? hshape)
      · exact (throw_ne_ok ran).elim
    · exact (throw_ne_ok ran).elim

/-- The chosen payload ids, in window order, are a sublist of the window ids. -/
theorem filterMap_ids : ∀ {ps : List (FileWindow × Value)} {xs : List (Option Inode)},
    Pairs (fun p x => ∀ n, x = some n → n.id = p.1.inode) ps xs →
    ((xs.filterMap id).map (·.id)).Sublist (ps.map (·.1.inode))
  | [], [], .nil => by simp
  | p :: ps, x :: xs, .cons hx rest => by
    cases x with
    | none =>
      simp only [List.filterMap_cons, id, List.map_cons]
      exact (filterMap_ids rest).cons _
    | some n =>
      simp only [List.filterMap_cons, id, List.map_cons]
      rw [hx n rfl]
      exact (filterMap_ids rest).cons_cons _

/-- A filterMap whose kept values read one field of the input is a sublist of that field's map. -/
theorem filterMap_field {α β γ : Type} (o : α → Option β) (t : α → γ) :
    ∀ (l : List α), (l.filterMap fun x => (o x).map fun _ => t x).Sublist (l.map t)
  | [] => by simp
  | x :: xs => by
    cases hx : o x with
    | none =>
      simp only [List.filterMap_cons, hx, Option.map_none, List.map_cons]
      exact (filterMap_field o t xs).cons _
    | some _ =>
      simp only [List.filterMap_cons, hx, Option.map_some, List.map_cons]
      exact (filterMap_field o t xs).cons_cons _

/-- Per window: the bindings name the window's directory, their names duplicate-free. -/
def DirOK (p : DirectoryWindow × Value) (bs : List Binding) : Prop :=
  (∀ b ∈ bs, b.parent = p.1.directory) ∧ (bs.map (·.name)).Nodup

theorem flatten_none : ∀ {ps : List (DirectoryWindow × Value)} {bss : List (List Binding)}
    {q : Nat}, Pairs DirOK ps bss → q ∉ ps.map (·.1.directory) →
    bss.flatten.filter (·.parent == q) = []
  | [], [], _, .nil, _ => rfl
  | p :: ps, bs :: bss, q, .cons hp rest, out => by
    rw [List.flatten_cons, List.filter_append, flatten_none rest
      (fun inside => out (List.mem_cons_of_mem _ inside)), List.append_nil,
      List.filter_eq_nil_iff]
    intro b hb same
    rw [hp.1 b hb, beq_iff_eq] at same
    exact out (same ▸ List.mem_cons_self)

/-- Names under one parent across the decoded windows: at most one window has that id. -/
theorem flatten_names : ∀ {ps : List (DirectoryWindow × Value)} {bss : List (List Binding)},
    Pairs DirOK ps bss → (ps.map (·.1.directory)).Nodup → ∀ q : Nat,
    ((bss.flatten.filter (·.parent == q)).map (·.name)).Nodup
  | [], [], .nil, _, _ => by simp
  | p :: ps, bs :: bss, .cons hp rest, keys, q => by
    rw [List.map_cons, List.nodup_cons] at keys
    rw [List.flatten_cons, List.filter_append, List.map_append]
    by_cases same : p.1.directory = q
    · subst same
      rw [flatten_none rest keys.1, List.map_nil, List.append_nil,
        List.filter_eq_self.mpr (fun b hb => by rw [hp.1 b hb, beq_self_eq_true])]
      exact hp.2
    · have gone : bs.filter (·.parent == q) = [] := List.filter_eq_nil_iff.mpr fun b hb => by
        rw [hp.1 b hb, beq_iff_eq]
        exact same
      rw [gone, List.map_nil, List.nil_append]
      exact flatten_names rest keys.2 q

theorem throw_bind_ne_ok {ε α β : Type} {e : ε} {k : α → Except ε β} {b : β} :
    ((throw e : Except ε α) >>= k) ≠ .ok b := by
  intro thrown
  cases thrown

/-- A window of the persistence: its payloads (stable + pending) carry its id. -/
theorem window_ids {p : Persistence} (f : FileIdsP p) {w : FileWindow} (inside : w ∈ p.files) :
    ∀ n ∈ w.Values, n.id = w.inode := by
  intro n hn
  unfold FileWindow.Values at hn
  rcases List.mem_append.mp hn with hs | hp
  · cases hw : w.stable with
    | none => rw [hw] at hs; cases hs
    | some m =>
      rw [hw, Option.toList_some, List.mem_singleton] at hs
      subst hs
      exact (f w inside).1 _ hw
  · exact (f w inside).2 n hp

theorem map_fst_zip_map {α β γ : Type} {l₁ : List α} {l₂ : List β} (g : α → γ)
    (len : l₁.length ≤ l₂.length) : (l₁.zip l₂).map (fun x => g x.1) = l₁.map g := by
  rw [show (fun x : α × β => g x.1) = g ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip len]

/-- The chosen inodes of `decodeFiles` have unique ids. -/
theorem decodeFiles_ids {p : Persistence} {files : List Value}
    {attachments : List DevProtocol.Attachment} {inodes : List Inode} (u : UniqueIds p)
    (f : FileIdsP p) (ran : DevCrash.decodeFiles p files attachments = .ok inodes) :
    (inodes.map (·.id)).Nodup := by
  simp only [DevCrash.decodeFiles] at ran
  split at ran
  · exact (throw_bind_ne_ok ran).elim
  · rename_i same
    obtain ⟨selected, hs, ran⟩ := FvapiProof.Store.N22Cuts.bind_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    have rel0 := mapM_pairs hs
    have rel : Pairs (fun (pr : FileWindow × Value) (x : Option Inode) =>
        ∀ n, x = some n → n.id = pr.1.inode) _ selected :=
      Pairs.imp_mem (fun pr inside x hx =>
        imageFile_id (window_ids f (List.mem_mergeSort.mp (List.of_mem_zip inside).1)) hx) rel0
    have sub := filterMap_ids rel
    have len := congrArg List.length (Classical.not_not.mp same)
    rw [List.length_map, List.length_map] at len
    rw [map_fst_zip_map FileWindow.inode (Nat.le_of_eq len.symm)] at sub
    exact sub.nodup (((List.mergeSort_perm _ _).map _).nodup_iff.mpr u.files)

/-- One window's decoded bindings name its directory, their names duplicate-free. -/
theorem names_ok {w : DirectoryWindow} {v : Value} {bs : List Binding}
    (ran : (do
      let known := ((w.stable :: w.pending).flatten.map Binding.name).eraseDups.mergeSort
        (fun a b => a ≤ b)
      let names := arrayAt v "names"
      if names.map (fun value => textAt value "name") ≠ known then throw ()
      return names.filterMap fun name =>
        ((member name "inode").bind Value.asInt?).map fun inode =>
          Binding.mk w.directory (textAt name "name") inode.toNat : Except Unit (List Binding)) =
      .ok bs) : DirOK (w, v) bs := by
  simp only at ran
  split at ran
  · exact (throw_bind_ne_ok ran).elim
  · rename_i same
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine ⟨fun b hb => ?_, ?_⟩
    · obtain ⟨name, _, hb⟩ := List.mem_filterMap.mp hb
      obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp hb
      rfl
    · rw [List.map_filterMap]
      have e : (fun name => Option.map Binding.name (((member name "inode").bind Value.asInt?).map
          fun inode => Binding.mk w.directory (textAt name "name") inode.toNat)) =
          fun name => ((member name "inode").bind Value.asInt?).map
            fun _ => textAt name "name" := by
        funext name
        rw [Option.map_map]
        rfl
      rw [e]
      refine (filterMap_field _ (fun name => textAt name "name") _).nodup ?_
      rw [Classical.not_not.mp same]
      exact ((List.mergeSort_perm _ _).nodup_iff).mpr (nodup_eraseDups _)

/-- The decoded names of `decodeNames`: unique per parent. -/
theorem decodeNames_names {p : Persistence} {directories : List Value} {bindings : List Binding}
    (u : UniqueIds p) (ran : DevCrash.decodeNames p directories = .ok bindings) :
    ∀ q, ((bindings.filter (·.parent == q)).map (·.name)).Nodup := by
  simp only [DevCrash.decodeNames] at ran
  split at ran
  · exact (throw_bind_ne_ok ran).elim
  · rename_i same
    obtain ⟨bss, hs, ran⟩ := FvapiProof.Store.N22Cuts.bind_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    have rel : Pairs DirOK _ bss := Pairs.imp (fun pr bs h => by
      obtain ⟨w, v⟩ := pr
      exact names_ok h) (mapM_pairs hs)
    have len := congrArg List.length (Classical.not_not.mp same)
    rw [List.length_map, List.length_map] at len
    have keys : (((p.directories.mergeSort fun a b => decide (a.directory ≤ b.directory)).zip
        directories).map (·.1.directory)).Nodup := by
      rw [map_fst_zip_map DirectoryWindow.directory (Nat.le_of_eq len.symm)]
      exact ((List.mergeSort_perm _ _).map _).nodup_iff.mpr u.directories
    exact flatten_names rel keys

/-- The decoded image of an admitted crash: unique inode ids, unique names per parent. -/
theorem decode_unique {p : Persistence} {header : Value} {attachments : List DevProtocol.Attachment}
    {image : Image} (u : UniqueIds p) (f : FileIdsP p)
    (ran : DevCrash.decode p header attachments = .ok image) :
    (image.inodes.map (·.id)).Nodup ∧
      ∀ q, ((image.bindings.filter (·.parent == q)).map (·.name)).Nodup := by
  simp only [DevCrash.decode] at ran
  split at ran
  · exact (throw_bind_ne_ok ran).elim
  · obtain ⟨inodes, hi, ran⟩ := FvapiProof.Store.N22Cuts.bind_ok ran
    obtain ⟨bindings, hb, ran⟩ := FvapiProof.Store.N22Cuts.bind_ok ran
    have built : image = ⟨inodes, bindings⟩ := by
      exits
      all_goals first
        | exact (throw_bind_ne_ok ran).elim
        | (simp only [pure, Except.pure, Except.ok.injEq] at ran
           exact ran.symm)
    subst built
    exact ⟨decodeFiles_ids u f hi, decodeNames_names u hb⟩

/-- The frozen list install over an image with unique ids + names keeps `UniqueIds` + `FileIdsP`
(its windows = one stable window per image inode, one stable version per directory inode). -/
theorem install_unique (before : ModelIO.MachineOf Persistence) {image : Image}
    (ids : (image.inodes.map (·.id)).Nodup)
    (names : ∀ q, ((image.bindings.filter (·.parent == q)).map (·.name)).Nodup) :
    UniqueIds (DevCrash.install before image).persistence ∧
      FileIdsP (DevCrash.install before image).persistence := by
  refine ⟨⟨ids, names, ?_, ?_, ?_⟩, ?_⟩
  · show ((image.inodes.map fun inode => (⟨inode.id, some inode, []⟩ : FileWindow)).map
      (·.inode)).Nodup
    rw [List.map_map]
    exact ids
  · show (((image.inodes.filter fun inode => inode.kind == .directory).map fun inode =>
      (⟨inode.id, image.bindings.filter (fun binding => binding.parent == inode.id), []⟩ :
        DirectoryWindow)).map (·.directory)).Nodup
    rw [List.map_map]
    exact ids.sublist (List.filter_sublist.map _)
  · intro w inside
    have inside' : w ∈ (image.inodes.filter fun inode => inode.kind == .directory).map
        fun inode => (⟨inode.id, image.bindings.filter (fun binding => binding.parent == inode.id),
          []⟩ : DirectoryWindow) := inside
    obtain ⟨inode, _, rfl⟩ := List.mem_map.mp inside'
    exact ⟨names inode.id, fun v hv => absurd hv List.not_mem_nil⟩
  · intro w inside
    have inside' : w ∈ image.inodes.map fun inode => (⟨inode.id, some inode, []⟩ : FileWindow) :=
      inside
    obtain ⟨inode, _, rfl⟩ := List.mem_map.mp inside'
    exact ⟨fun n hn => by cases hn; rfl, fun n hn => absurd hn List.not_mem_nil⟩

/-- The shipped crash (decode on the projection, frozen list install, re-key) yields tables with
the runtime invariant whenever the crashed machine's tables carried it. -/
theorem crash_runtime {t : Core} (h : t.WF) (r : RuntimeInv t) {header : Value}
    {attachments : List DevProtocol.Attachment} {image : Image}
    (ran : DevCrash.decode t.project header attachments = .ok image)
    (before : ModelIO.MachineOf Persistence) :
    RuntimeInv (Core.ofPersistence (DevCrash.install before image).persistence) := by
  obtain ⟨ids, names⟩ := decode_unique ((singletons_iff h).mp r.single) (fileIds_iff.mp r.fileIds)
    ran
  obtain ⟨u, f⟩ := install_unique before ids names
  exact ofPersistence_runtime (FvapiProof.Store.N22Cuts.install_owned before image) u f

/-- `crashPause` admits the decoded image unchanged (or refuses it). -/
theorem crashPause_image {paused : PausedMachine} {stopId : Nat} {image image' : Image}
    (ran : crashPause paused stopId image = .ok image') : image' = image := by
  unfold crashPause at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
      rfl
    · cases ran

end FvapiProof.Store.N22Crash
