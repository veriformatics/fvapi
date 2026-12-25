import FvapiProof.Store.N26Build
import FvapiProof.Store.SurfacePrivate
import Fvapi.Store.ModelCapture

/-! Store walks SW-N26b (b1): the frozen eager observation sections (`ModelCapture.sections`)
restated in closed form (`sections_some`, `sections_none`): each section's items as a list over the
frozen sorted rows, file ordinals in files order (live, stable, pending) = the oracle the lazy
pages are proved against (`docs/contracts/U4A-storewalk-n26.md` B1). -/

namespace FvapiProof.Store.N26Sections

open Fvapi.Json Fvapi.Store Fvapi.Store.DevTransfer
open FvapiProof.Store.N26Size (sortedLive sortedFiles sortedDirs)

open private Fvapi.Store.ModelCapture.image from Fvapi.Store.ModelCapture

/-- The frozen capture's image item at file ordinal `n` (`ModelCapture.image` at
`files.size + 1 = n`). -/
def imageItem (n : Nat) (inode : Inode) : Value :=
  .object [("inode", .int inode.id), ("device", .int inode.device),
    ("type", .str (ModelObserve.kindName inode.kind)), ("file", .str (hex32 n))]

/-- The frozen capture's `files` entry at ordinal `n`. -/
def fileEntry (n : Nat) (inode : Inode) : String × List UInt8 × Nat :=
  (hex32 n, inode.bytes, inode.bytes.length)

theorem image_eq (files : Array (String × List UInt8 × Nat)) (inode : Inode) :
    Fvapi.Store.ModelCapture.image files inode =
      (files.push (fileEntry (files.size + 1) inode), imageItem (files.size + 1) inode) := rfl

/-- The stable images of the file windows, in window order. -/
def stables (ws : List FileWindow) : List Inode := ws.filterMap (·.stable)
/-- file_windows items from file ordinal `next` (each stable image takes the next ordinal). -/
def windowItems : Nat → List FileWindow → List Value
  | _, [] => []
  | next, w :: ws =>
    let members := [("inode", Value.int w.inode), ("pending", Value.int w.pending.length)]
    match w.stable with
    | none => .object members :: windowItems next ws
    | some inode =>
      .object (("stable", imageItem next inode) :: members) :: windowItems (next + 1) ws

/-- One `forIn` over a list in `Id` whose body always yields = a fold of its step. -/
theorem forIn_id_yield {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (g : β → α → β) (h : ∀ a b, f a b = pure (.yield (g b a))) :
    forIn l init f = pure (l.foldl g init) := by
  have hf : f = fun a b => pure (.yield (g b a)) := funext fun a => funext fun b => h a b
  subst hf
  simp only [List.forIn_pure_yield_eq_foldl]

theorem push_append {α : Type} (a : Array α) (x : α) (l : List α) :
    a.push x ++ l.toArray = a ++ (x :: l).toArray := by
  apply Array.ext'
  simp

/-- File entries from ordinal `n`, one per image occurrence. -/
def fileEntries : Nat → List Inode → List (String × List UInt8 × Nat)
  | _, [] => []
  | n, a :: l => fileEntry n a :: fileEntries (n + 1) l

/-- Image items from ordinal `n`. -/
def imageItems : Nat → List Inode → List Value
  | _, [] => []
  | n, a :: l => imageItem n a :: imageItems (n + 1) l

/-- The image loop with `ModelCapture.image` unfolded (`image_eq`) = the entries + items from the
next ordinal. -/
theorem images_foldl (l : List Inode) (files : Array (String × List UInt8 × Nat))
    (out : Array Value) :
    l.foldl (fun b a => (b.fst.push (fileEntry (b.fst.size + 1) a),
      b.snd.push (imageItem (b.fst.size + 1) a))) (files, out) =
      (files ++ (fileEntries (files.size + 1) l).toArray,
        out ++ (imageItems (files.size + 1) l).toArray) := by
  induction l generalizing files out with
  | nil => simp [fileEntries, imageItems]
  | cons a l ih =>
    rw [List.foldl_cons]
    dsimp only
    rw [ih]
    simp only [Array.size_push, fileEntries, imageItems, push_append]

/-- A fold of pushes = the mapped list appended. -/
theorem foldl_push_map {α β : Type} (f : α → β) : ∀ (l : List α) (out : Array β),
    l.foldl (fun b a => b.push (f a)) out = out ++ (l.map f).toArray
  | [], out => by simp
  | a :: l, out => by
    rw [List.foldl_cons, foldl_push_map f l (out.push (f a)), List.map_cons, push_append]

/-- A fold that pushes one item and appends one list per element = the mapped + flat-mapped lists
appended. -/
theorem foldl_push_append {α β γ : Type} (f : α → β) (g : α → List γ) :
    ∀ (l : List α) (p : Array β × Array γ),
    l.foldl (fun b a => (b.fst.push (f a), b.snd ++ (g a).toArray)) p =
      (p.fst ++ (l.map f).toArray, p.snd ++ (l.flatMap g).toArray)
  | [], p => by simp
  | a :: l, p => by
    rw [List.foldl_cons, foldl_push_append f g l]
    simp only [List.map_cons, List.flatMap_cons, push_append, Array.append_assoc]
    congr 1
    apply Array.ext'
    simp

/-- The directory loop's four outputs. -/
theorem foldl_quad {α β γ δ ε : Type} (f : α → β) (g : α → List γ) (h : α → List δ)
    (k : α → List ε) :
    ∀ (l : List α) (w : Array β) (s : Array γ) (p : Array δ) (q : Array ε),
    l.foldl (fun b a => (b.fst.push (f a), b.snd.fst ++ (g a).toArray,
      b.snd.snd.fst ++ (h a).toArray, b.snd.snd.snd ++ (k a).toArray)) (w, s, p, q) =
      (w ++ (l.map f).toArray, s ++ (l.flatMap g).toArray, p ++ (l.flatMap h).toArray,
        q ++ (l.flatMap k).toArray)
  | [], w, s, p, q => by simp
  | a :: l, w, s, p, q => by
    rw [List.foldl_cons]
    dsimp only
    rw [foldl_quad f g h k l]
    simp only [List.map_cons, List.flatMap_cons, push_append, Array.append_assoc]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (apply Array.ext'; simp)

/-- The frozen file-window loop's step (restated from `ModelCapture.sections`). -/
def windowStep (b : Array (String × List UInt8 × Nat) × Array Value) (w : FileWindow) :
    Array (String × List UInt8 × Nat) × Array Value :=
  match w.stable with
  | some inode => ((Fvapi.Store.ModelCapture.image b.fst inode).fst,
      b.snd.push (Value.object [("stable", (Fvapi.Store.ModelCapture.image b.fst inode).snd),
        ("inode", Value.int w.inode), ("pending", Value.int w.pending.length)]))
  | none => (b.fst, b.snd.push (Value.object [("inode", Value.int w.inode),
      ("pending", Value.int w.pending.length)]))

theorem fileEntries_length : ∀ (n : Nat) (l : List Inode), (fileEntries n l).length = l.length
  | _, [] => rfl
  | n, _ :: l => by simp [fileEntries, fileEntries_length (n + 1) l]

theorem windowStep_foldl : ∀ (ws : List FileWindow) (files : Array (String × List UInt8 × Nat))
    (out : Array Value),
    ws.foldl windowStep (files, out) =
      (files ++ (fileEntries (files.size + 1) (stables ws)).toArray,
        out ++ (windowItems (files.size + 1) ws).toArray)
  | [], files, out => by simp [stables, fileEntries, windowItems]
  | w :: ws, files, out => by
    rw [List.foldl_cons]
    cases hs : w.stable with
    | none =>
      have : windowStep (files, out) w = (files, out.push (Value.object
          [("inode", Value.int w.inode), ("pending", Value.int w.pending.length)])) := by
        simp [windowStep, hs]
      rw [this, windowStep_foldl ws]
      simp [stables, windowItems, hs]
    | some inode =>
      have : windowStep (files, out) w = (files.push (fileEntry (files.size + 1) inode),
          out.push (Value.object [("stable", imageItem (files.size + 1) inode),
            ("inode", Value.int w.inode), ("pending", Value.int w.pending.length)])) := by
        simp [windowStep, hs, image_eq]
      rw [this, windowStep_foldl ws]
      simp [stables, windowItems, hs, fileEntries, Array.size_push]

/-- A file_pending item: window inode, position, the image at file ordinal `n`. -/
def pendRow (w : Nat) (n : Nat) (a : Inode × Nat) : Value :=
  .object [("inode", .int w), ("position", .int a.snd), ("image", imageItem n a.fst)]

/-- Items over rows from ordinal `n`. -/
def rowItems (w : Nat) : Nat → List (Inode × Nat) → List Value
  | _, [] => []
  | n, a :: l => pendRow w n a :: rowItems w (n + 1) l

theorem fileEntries_append : ∀ (n : Nat) (l₁ l₂ : List Inode),
    fileEntries n (l₁ ++ l₂) = fileEntries n l₁ ++ fileEntries (n + l₁.length) l₂
  | _, [], _ => by simp [fileEntries]
  | n, a :: l₁, l₂ => by
    simp only [List.cons_append, fileEntries, List.length_cons, fileEntries_append (n + 1) l₁ l₂]
    simp [Nat.add_assoc, Nat.add_comm 1]

/-- One window's pending loop (frozen, `image` unfolded) = its entries + items from the next
ordinal. -/
theorem pend_foldl (w : Nat) : ∀ (l : List (Inode × Nat))
    (p : Array (String × List UInt8 × Nat) × Array Value),
    l.foldl (fun b a => (b.fst.push (fileEntry (b.fst.size + 1) a.fst),
      b.snd.push (Value.object [("inode", Value.int w), ("position", Value.int a.snd),
        ("image", imageItem (b.fst.size + 1) a.fst)]))) p =
      (p.fst ++ (fileEntries (p.fst.size + 1) (l.map Prod.fst)).toArray,
        p.snd ++ (rowItems w (p.fst.size + 1) l).toArray)
  | [], p => by simp [fileEntries, rowItems]
  | a :: l, p => by
    rw [List.foldl_cons, pend_foldl w l]
    simp only [Array.size_push, List.map_cons, fileEntries, rowItems, push_append, pendRow]

/-- The pending images in files order. -/
def pendingImgs (ws : List FileWindow) : List Inode :=
  ws.flatMap fun w => w.pending.zipIdx.map Prod.fst

/-- All windows' pending items from ordinal `n`. -/
def pendingItemsFrom : Nat → List FileWindow → List Value
  | _, [] => []
  | n, w :: ws =>
    rowItems w.inode n w.pending.zipIdx ++ pendingItemsFrom (n + w.pending.zipIdx.length) ws

theorem pendWindows_foldl :
    ∀ (ws : List FileWindow) (p : Array (String × List UInt8 × Nat) × Array Value),
    ws.foldl (fun b a =>
      (b.fst ++ (fileEntries (b.fst.size + 1) (a.pending.zipIdx.map Prod.fst)).toArray,
      b.snd ++ (rowItems a.inode (b.fst.size + 1) a.pending.zipIdx).toArray)) p =
      (p.fst ++ (fileEntries (p.fst.size + 1) (pendingImgs ws)).toArray,
        p.snd ++ (pendingItemsFrom (p.fst.size + 1) ws).toArray)
  | [], p => by simp [pendingImgs, fileEntries, pendingItemsFrom]
  | w :: ws, p => by
    rw [List.foldl_cons, pendWindows_foldl ws]
    simp only [pendingImgs, List.flatMap_cons, fileEntries_append, pendingItemsFrom,
      Array.size_append, List.size_toArray, fileEntries_length, List.length_map, Array.append_assoc,
      List.append_toArray]
    simp [Nat.add_assoc, Nat.add_comm 1]

/-- The frozen observation sections of a model in closed form: each section's items as a list
over the frozen sorted rows, file ordinals in files order (live, stable, pending). -/
def sectionsR (m : ModelIO.MachineOf Persistence) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) : Array Section :=
  let p := m.persistence
  let live := sortedLive p
  let ws := sortedFiles p
  let ds := sortedDirs p
  let files := (fileEntries 1 live).toArray ++
    (fileEntries (live.length + 1) (stables ws)).toArray ++
    (fileEntries (live.length + (stables ws).length + 1) (pendingImgs ws)).toArray
  #[⟨"model", #[.object [("root", .int p.root), ("parent", .int p.parent), ("lock", .int p.lock),
      ("selector", ModelObserve.selectorValue p)]], #[], 0⟩,
    ⟨"counts", (ModelObserve.sortCounts m.counts).toArray.map ModelObserve.countValue, #[], 0⟩,
    ⟨"events", m.events, #[], 0⟩,
    ⟨"inodes", (imageItems 1 live).toArray, #[], 0⟩,
    ⟨"bindings", (ModelObserve.sortBindings p.live.bindings).toArray.map ModelObserve.bindingValue,
      #[], 0⟩,
    ⟨"file_windows", (windowItems (live.length + 1) ws).toArray, #[], 0⟩,
    ⟨"file_pending", (pendingItemsFrom (live.length + (stables ws).length + 1) ws).toArray, #[], 0⟩,
    ⟨"directory_windows", (ds.map fun a => Value.object [("directory", .int a.directory),
      ("stable", .int a.stable.length), ("pending", .int a.pending.length)]).toArray, #[], 0⟩,
    ⟨"directory_stable", (ds.flatMap fun a =>
      (ModelObserve.sortBindings a.stable).zipIdx.map fun b =>
      Value.object [("directory", .int a.directory), ("position", .int b.snd),
        ("binding", ModelObserve.bindingValue b.fst)]).toArray, #[], 0⟩,
    ⟨"directory_pending", (ds.flatMap fun a => a.pending.zipIdx.map fun v =>
      Value.object [("directory", .int a.directory), ("version", .int v.snd),
        ("count", .int v.fst.length)]).toArray, #[], 0⟩,
    ⟨"directory_pending_bindings", (ds.flatMap fun a => a.pending.zipIdx.flatMap fun v =>
      (ModelObserve.sortBindings v.fst).zipIdx.map fun b =>
        Value.object [("directory", .int a.directory), ("version", .int v.snd),
          ("position", .int b.snd), ("binding", ModelObserve.bindingValue b.fst)]).toArray, #[], 0⟩,
    ⟨"files", fileItems files, #[], 0⟩,
    ⟨"data", (dataSection files size).fst, (dataSection files size).snd, 0⟩,
    ⟨"acknowledgments", acknowledgmentItems acks, #[], 0⟩,
    ⟨"accepted", (accepted.zipIdx.map fun x => Value.object [("position", .int x.snd),
      ("ticket", .str x.fst)]).toArray, #[], 0⟩]

/-- The frozen eager observation sections of a model = their closed form. -/
theorem sections_some (m : ModelIO.MachineOf Persistence) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) :
    ModelCapture.sections (some m) acks accepted size = sectionsR m acks accepted size := by
  unfold ModelCapture.sections
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind]
  rw [forIn_id_yield _ _ _ windowStep (by
    intro w b
    cases hs : w.stable <;> simp [windowStep, hs])]
  simp only [map_pure, image_eq, images_foldl, foldl_push_map, Array.empty_append, Prod.eta,
    windowStep_foldl, List.size_toArray, fileEntries_length, pend_foldl, pendWindows_foldl,
    foldl_push_append, foldl_quad, Array.size_append, List.length_nil, Nat.zero_add]
  rfl

/-- No model (the pure backend): every model section empty, no file, the ack log + accepted list
alone. -/
theorem sections_none (acks : Hist Acknowledgment) (accepted : List String) (size : Nat) :
    ModelCapture.sections none acks accepted size =
      #[⟨"model", #[], #[], 0⟩, ⟨"counts", #[], #[], 0⟩, ⟨"events", #[], #[], 0⟩,
        ⟨"inodes", #[], #[], 0⟩,
        ⟨"bindings", #[], #[], 0⟩, ⟨"file_windows", #[], #[], 0⟩, ⟨"file_pending", #[], #[], 0⟩,
        ⟨"directory_windows", #[], #[], 0⟩, ⟨"directory_stable", #[], #[], 0⟩,
        ⟨"directory_pending", #[], #[], 0⟩, ⟨"directory_pending_bindings", #[], #[], 0⟩,
        ⟨"files", fileItems #[], #[], 0⟩,
        ⟨"data", (dataSection #[] size).fst, (dataSection #[] size).snd, 0⟩,
        ⟨"acknowledgments", acknowledgmentItems acks, #[], 0⟩,
        ⟨"accepted", (accepted.zipIdx.map fun x => Value.object [("position", .int x.snd),
          ("ticket", .str x.fst)]).toArray, #[], 0⟩] := by
  unfold ModelCapture.sections
  rfl

#print axioms sections_some
#print axioms sections_none

end FvapiProof.Store.N26Sections
