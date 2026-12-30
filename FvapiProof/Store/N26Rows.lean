import FvapiProof.Store.N26Window
import FvapiProof.Store.N26Pages
import FvapiProof.Store.N26Data
import FvapiProof.Store.N26Page
import FvapiProof.Store.Hist
import Fvapi.Store.ObservePage
import FvapiRef.Store.ObservePage
import FvapiRef.Store.ObserveRows

/-! Store walks SW-N26s c2: the page rows = the frozen windows. A window's items mapped = the window
of its parts mapped (naturality, no slice law needed); each section's rows viewed as (item value,
part) = its frozen window's items (no part; `data`: its part). -/

namespace FvapiProof.Store.N26Rows

open Fvapi.Json Fvapi.Store Fvapi.Store.ObserveWindow Fvapi.Store.ObservePages

/-! ## Naturality of the window combinators -/

theorem appendList_map {γ δ : Type} (f : γ → δ) (out : Array γ) (l : List γ) :
    out.map f ++ l.map f = (out ++ l).map f := by
  apply Array.toList_inj.mp
  simp only [Array.toList_appendList, Array.toList_map, List.map_append]

theorem flatStep_map {κ X γ δ : Type} (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ) (f : γ → δ) (p k s : Nat) (out : Array γ)
    (key : κ) (x : X) :
    flatStep size (fun key x s a b => (part key x s a b).map f) p k (s, out.map f) key x =
      ((flatStep size part p k (s, out) key x).1,
        (flatStep size part p k (s, out) key x).2.map f) := by
  unfold flatStep
  by_cases h0 : p + k ≤ s
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : s + size key x ≤ p
    · simp only [h0, h1, ↓reduceIte]
    · simp only [h0, h1, ↓reduceIte, appendList_map]

theorem fold_flat_map {κ X γ δ : Type} (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ) (f : γ → δ) (p k : Nat) :
    ∀ (l : List (κ × X)) (s : Nat) (out : Array γ),
    l.foldl (fun st kx => flatStep size (fun key x s a b => (part key x s a b).map f) p k st kx.1
        kx.2) (s, out.map f) =
      ((l.foldl (fun st kx => flatStep size part p k st kx.1 kx.2) (s, out)).1,
        (l.foldl (fun st kx => flatStep size part p k st kx.1 kx.2) (s, out)).2.map f)
  | [], _, _ => rfl
  | kx :: l, s, out => by
    rw [List.foldl_cons, List.foldl_cons, flatStep_map]
    exact fold_flat_map size part f p k l _ _

/-- The flat read as its fold (no slice law). -/
theorem flat_fold {κ X γ : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → List γ) (p k : Nat) :
    flat m size part p k =
      (m.toList.foldl (fun st kx => flatStep size part p k st kx.1 kx.2) (0, #[])).2.toList := by
  unfold flat
  simp only [Id.run, Std.TreeMap.forIn_eq_forIn_toList]
  have key := FvapiProof.Store.N26Window.forIn_stop
    (fun b (x : κ × X) => flatStep size part p k b x.fst x.snd)
    (fun st => p + k ≤ st.1)
    (fun b x hb => FvapiProof.Store.N26Window.flatStep_absorb size part p k b x.fst x.snd hb)
    (fun x b => if p + k ≤ (flatStep size part p k b x.fst x.snd).1
      then pure (ForInStep.done (flatStep size part p k b x.fst x.snd))
      else pure (ForInStep.yield (flatStep size part p k b x.fst x.snd)))
    (by intros; rfl) m.toList (0, #[])
  rw [key]
  rfl

theorem flat_map {κ X γ δ : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → List γ) (f : γ → δ) (p k : Nat) :
    flat m size (fun key x s a b => (part key x s a b).map f) p k =
      (flat m size part p k).map f := by
  rw [flat_fold, flat_fold, (by simp : (#[] : Array δ) = (#[] : Array γ).map f), fold_flat_map,
    Array.toList_map]

theorem flatL_map {κ X γ δ : Type} (l : List (κ × X)) (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ) (f : γ → δ) (p k : Nat) :
    flatL l size (fun key x s a b => (part key x s a b).map f) p k =
      (flatL l size part p k).map f := by
  unfold flatL
  rw [(by simp : (#[] : Array δ) = (#[] : Array γ).map f), fold_flat_map, Array.toList_map]

/-- Parts that agree mapped ⇒ their flat reads agree mapped. -/
theorem flat_map_congr {κ X γ γ' δ : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → List γ)
    (part' : κ → X → Nat → Nat → Nat → List γ') (f : γ → δ) (g : γ' → δ) (p k : Nat)
    (h : ∀ key x s a b, (part key x s a b).map f = (part' key x s a b).map g) :
    (flat m size part p k).map f = (flat m size part' p k).map g := by
  rw [← flat_map, ← flat_map]
  congr 1
  funext key x s a b
  exact h key x s a b

theorem flatL_map_congr {κ X γ γ' δ : Type} (l : List (κ × X)) (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ)
    (part' : κ → X → Nat → Nat → Nat → List γ') (f : γ → δ) (g : γ' → δ) (p k : Nat)
    (h : ∀ key x s a b, (part key x s a b).map f = (part' key x s a b).map g) :
    (flatL l size part p k).map f = (flatL l size part' p k).map g := by
  rw [← flatL_map, ← flatL_map]
  congr 1
  funext key x s a b
  exact h key x s a b

theorem flatCStep_map {κ X γ δ : Type} (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (f : γ → δ) (p k s c : Nat)
    (out : Array γ) (key : κ) (x : X) :
    flatCStep size count (fun key x s c a b => (part key x s c a b).map f) p k (s, c, out.map f)
        key x =
      ((flatCStep size count part p k (s, c, out) key x).1,
        (flatCStep size count part p k (s, c, out) key x).2.1,
        (flatCStep size count part p k (s, c, out) key x).2.2.map f) := by
  unfold flatCStep
  by_cases h0 : p + k ≤ s
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : s + size key x ≤ p
    · simp only [h0, h1, ↓reduceIte]
    · simp only [h0, h1, ↓reduceIte, appendList_map]

theorem fold_flatC_map {κ X γ δ : Type} (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (f : γ → δ) (p k : Nat) :
    ∀ (l : List (κ × X)) (s c : Nat) (out : Array γ),
    l.foldl (fun st kx => flatCStep size count (fun key x s c a b => (part key x s c a b).map f)
        p k st kx.1 kx.2) (s, c, out.map f) =
      ((l.foldl (fun st kx => flatCStep size count part p k st kx.1 kx.2) (s, c, out)).1,
        (l.foldl (fun st kx => flatCStep size count part p k st kx.1 kx.2) (s, c, out)).2.1,
        (l.foldl (fun st kx => flatCStep size count part p k st kx.1 kx.2) (s, c, out)).2.2.map f)
  | [], _, _, _ => rfl
  | kx :: l, s, c, out => by
    rw [List.foldl_cons, List.foldl_cons, flatCStep_map]
    exact fold_flatC_map size count part f p k l _ _ _

theorem flatC_fold {κ X γ : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size count : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → Nat → List γ) (p k : Nat) :
    flatC m size count part p k =
      (m.toList.foldl (fun st kx => flatCStep size count part p k st kx.1 kx.2)
        (0, 0, #[])).2.2.toList := by
  unfold flatC
  simp only [Id.run, Std.TreeMap.forIn_eq_forIn_toList]
  have key := FvapiProof.Store.N26Window.forIn_stop
    (fun b (x : κ × X) => flatCStep size count part p k b x.fst x.snd)
    (fun st => p + k ≤ st.1)
    (fun b x hb =>
      FvapiProof.Store.N26Window.flatCStep_absorb size count part p k b x.fst x.snd hb)
    (fun x b => if p + k ≤ (flatCStep size count part p k b x.fst x.snd).1
      then pure (ForInStep.done (flatCStep size count part p k b x.fst x.snd))
      else pure (ForInStep.yield (flatCStep size count part p k b x.fst x.snd)))
    (by intros; rfl) m.toList (0, 0, #[])
  rw [key]
  rfl

theorem flatC_map {κ X γ δ : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size count : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → Nat → List γ) (f : γ → δ)
    (p k : Nat) :
    flatC m size count (fun key x s c a b => (part key x s c a b).map f) p k =
      (flatC m size count part p k).map f := by
  rw [flatC_fold, flatC_fold,
    (by simp : (#[] : Array δ) = (#[] : Array γ).map f), fold_flatC_map, Array.toList_map]

theorem flatCL_map {κ X γ δ : Type} (l : List (κ × X)) (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (f : γ → δ) (p k : Nat) :
    flatCL l size count (fun key x s c a b => (part key x s c a b).map f) p k =
      (flatCL l size count part p k).map f := by
  unfold flatCL
  rw [(by simp : (#[] : Array δ) = (#[] : Array γ).map f), fold_flatC_map, Array.toList_map]

theorem flatC_map_congr {κ X γ γ' δ : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size count : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → Nat → List γ)
    (part' : κ → X → Nat → Nat → Nat → Nat → List γ') (f : γ → δ) (g : γ' → δ) (p k : Nat)
    (h : ∀ key x s c a b, (part key x s c a b).map f = (part' key x s c a b).map g) :
    (flatC m size count part p k).map f = (flatC m size count part' p k).map g := by
  rw [← flatC_map, ← flatC_map]
  congr 1
  funext key x s c a b
  exact h key x s c a b

theorem flatCL_map_congr {κ X γ γ' δ : Type} (l : List (κ × X)) (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ)
    (part' : κ → X → Nat → Nat → Nat → Nat → List γ') (f : γ → δ) (g : γ' → δ) (p k : Nat)
    (h : ∀ key x s c a b, (part key x s c a b).map f = (part' key x s c a b).map g) :
    (flatCL l size count part p k).map f = (flatCL l size count part' p k).map g := by
  rw [← flatCL_map, ← flatCL_map]
  congr 1
  funext key x s c a b
  exact h key x s c a b

theorem idxValues_map {α γ δ : Type} (g : Nat → α → γ) (f : γ → δ) :
    ∀ (j : Nat) (l : List α), (idxValues g j l).map f = idxValues (fun j e => f (g j e)) j l
  | _, [] => rfl
  | j, e :: l => by
    simp only [idxValues, List.map_cons, idxValues_map g f (j + 1) l]

theorem idxValues_map_congr {α γ γ' δ : Type} (g : Nat → α → γ) (g' : Nat → α → γ') (f : γ → δ)
    (f' : γ' → δ) (h : ∀ j e, f (g j e) = f' (g' j e)) (j : Nat) (l : List α) :
    (idxValues g j l).map f = (idxValues g' j l).map f' := by
  rw [idxValues_map, idxValues_map]
  congr 1
  funext j e
  exact h j e

theorem entryPart_map_congr {κ α γ γ' δ : Type} (g : κ → α → Nat → γ) (g' : κ → α → Nat → γ')
    (f : γ → δ) (f' : γ' → δ) (h : ∀ key e j, f (g key e j) = f' (g' key e j)) (key : κ)
    (l : List α) (s a b : Nat) :
    (entryPart g key l s a b).map f = (entryPart g' key l s a b).map f' := by
  unfold entryPart
  exact idxValues_map_congr _ _ f f' (fun j e => h key e j) _ _

/-! ## Each section's rows, viewed as (item value, part) = its frozen window -/

/-- A row's view: its item value + its part. -/
def rowView (r : ObserveRows.Row) : Value × Option DevTransfer.Part := (r.build, r.part?)

/-- A frozen value item's view (no part). -/
def valView (v : Value) : Value × Option DevTransfer.Part := (v, none)

/-- A frozen data item's view (its part). -/
def dataView (e : Value × DevTransfer.Part) : Value × Option DevTransfer.Part := (e.1, some e.2)

theorem imageRows_view : ∀ (n : Nat) (l : List Inode),
    (ObserveRows.imageRows n l).map rowView = (imageValues n l).map valView
  | _, [] => rfl
  | n, a :: l => by
    simp only [ObserveRows.imageRows, imageValues, List.map_cons, imageRows_view (n + 1) l]
    rfl

theorem inodesRows_view (t : ModelTables.Core) (p k : Nat) :
    (ObserveRows.inodesRows t p k).map rowView = (inodesWindow t p k).map valView := by
  unfold ObserveRows.inodesRows inodesWindow
  exact imageRows_view _ _

theorem pending_length (h : Hist Inode) : (h.map id).length = h.size := by
  rw [FvapiProof.Store.Hist.map_eq, List.length_map, FvapiProof.Store.Hist.toList_def,
    List.length_reverse, h.size_eq]

theorem windowRows_view : ∀ (n : Nat) (ws : List (Nat × ModelTables.FileSlot)),
    (ObserveRows.windowRows n ws).map rowView =
      (windowValues n (ws.map fun r => ModelTables.Core.fileValue ((r.1, r.2), 0))).map valView
  | _, [] => rfl
  | n, (key, slot) :: ws => by
    cases hs : slot.stable with
    | none =>
      simp only [ObserveRows.windowRows, hs, List.map_cons, windowValues,
        ModelTables.Core.fileValue, windowRows_view n ws]
      simp only [rowView, valView, ObserveRows.Row.build, ObserveRows.windowItem, hs,
        ObserveRows.Row.part?, pending_length]
    | some inode =>
      simp only [ObserveRows.windowRows, hs, List.map_cons, windowValues,
        ModelTables.Core.fileValue, windowRows_view (n + 1) ws]
      simp only [rowView, valView, ObserveRows.Row.build, ObserveRows.windowItem, hs,
        ObserveRows.Row.part?, pending_length]

theorem fileWindowsRows_view (t : ModelTables.Core) (live p k : Nat) :
    (ObserveRows.fileWindowsRows t live p k).map rowView =
      (fileWindowsWindow t live p k).map valView := by
  unfold ObserveRows.fileWindowsRows fileWindowsWindow
  exact windowRows_view _ _

theorem pendRows_view (w : Nat) : ∀ (n j : Nat) (l : List Inode),
    (ObserveRows.pendRows w n j l).map rowView = (pendValues w n j l).map valView
  | _, _, [] => rfl
  | n, j, img :: l => by
    simp only [ObserveRows.pendRows, pendValues, List.map_cons, pendRows_view w (n + 1) (j + 1) l]
    rfl

theorem pendingPartR_view (base key : Nat) (bucket : List (ModelTables.FileSlot × Nat))
    (s a b : Nat) :
    (ObserveRows.pendingPartR base key bucket s a b).map rowView =
      (pendingPart base key bucket s a b).map valView := by
  unfold ObserveRows.pendingPartR pendingPart
  cases bucket with
  | nil => rfl
  | cons e l => exact pendRows_view _ _ _ _

theorem filePendingRows_view (t : ModelTables.Core) (base p k : Nat) :
    (ObserveRows.filePendingRows t base p k).map rowView =
      (filePendingWindow t base p k).map valView :=
  flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b => pendingPartR_view base key x s a b

theorem directoryWindowsRows_view (t : ModelTables.Core) (p k : Nat) :
    (ObserveRows.directoryWindowsRows t p k).map rowView =
      (directoryWindowsWindow t p k).map valView :=
  flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b =>
    entryPart_map_congr _ _ _ _ (by intros; rfl) key x s a b

theorem stablePartR_view (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (s a b : Nat) :
    (ObserveRows.stablePartR d bucket s a b).map rowView =
      (stablePart d bucket s a b).map valView :=
  flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b =>
    entryPart_map_congr _ _ _ _ (by intros; rfl) key x s a b

theorem directoryStableRows_view (t : ModelTables.Core) (p k : Nat) :
    (ObserveRows.directoryStableRows t p k).map rowView =
      (directoryStableWindow t p k).map valView :=
  flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b => stablePartR_view key x s a b

theorem versionsPartR_view (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (s a b : Nat) :
    (ObserveRows.versionsPartR d bucket s a b).map rowView =
      (versionsPart d bucket s a b).map valView :=
  idxValues_map_congr _ _ _ _ (by intros; rfl) _ _

theorem directoryPendingRows_view (t : ModelTables.Core) (p k : Nat) :
    (ObserveRows.directoryPendingRows t p k).map rowView =
      (directoryPendingWindow t p k).map valView :=
  flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b => versionsPartR_view key x s a b

theorem versionBindingsPartR_view (d j : Nat) (v : ModelTables.NameMap) (s a b : Nat) :
    (ObserveRows.versionBindingsPartR d j v s a b).map rowView =
      (versionBindingsPart d j v s a b).map valView :=
  flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b =>
    entryPart_map_congr _ _ _ _ (by intros; rfl) key x s a b

theorem pendingBindingsPartR_view (d : Nat) (bucket : List (ModelTables.DirSlot × Nat))
    (s a b : Nat) :
    (ObserveRows.pendingBindingsPartR d bucket s a b).map rowView =
      (pendingBindingsPart d bucket s a b).map valView :=
  flatL_map_congr _ _ _ _ _ _ _ _ fun key x s a b => versionBindingsPartR_view d key x s a b

theorem versionBindingsPartR_zero (d j : Nat) (v : ModelTables.NameMap) (s : Nat) :
    ObserveRows.versionBindingsPartR d j v s 0 0 = [] :=
  N26Window.flat_zero v ObserveWindow.entryCount
    (ObserveWindow.entryPart (ObserveRows.pendingBindingRow d j))

/-- SW-N26s c2b: the spine reader = the c2a reader, at every window. -/
theorem pendingBindingsPartB_eq (d : Nat) (bucket : List (ModelTables.DirSlot × Nat))
    (s a b : Nat) :
    ObserveRows.pendingBindingsPartB d bucket s a b =
      ObserveRows.pendingBindingsPartR d bucket s a b := by
  simp only [ObserveRows.pendingBindingsPartB, ObserveRows.pendingBindingsPartR, histIndexed,
    pendingBindingsSize]
  rw [N26Window.flatL_arms, FvapiProof.Store.Hist.map_eq, FvapiProof.Store.Hist.toList_def,
    List.map_id, N26Window.zipIdx_swap,
    N26Window.arms_reached nameCount (ObserveRows.versionBindingsPartR d) a (b - a)
      (fun j x s _ => versionBindingsPartR_zero d j x s),
    (pendingHist bucket).size_eq, N26Window.foldl_sumOf, Nat.zero_add, N26Window.spineMeet_eq,
    List.append_nil]
  rfl

theorem pendingBindingsPartB_view (d : Nat) (bucket : List (ModelTables.DirSlot × Nat))
    (s a b : Nat) :
    (ObserveRows.pendingBindingsPartB d bucket s a b).map rowView =
      (pendingBindingsPart d bucket s a b).map valView := by
  rw [pendingBindingsPartB_eq]
  exact pendingBindingsPartR_view d bucket s a b

theorem directoryPendingBindingsRows_view (t : ModelTables.Core) (p k : Nat) :
    (ObserveRows.directoryPendingBindingsRows t p k).map rowView =
      (directoryPendingBindingsWindow t p k).map valView :=
  flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b => pendingBindingsPartB_view key x s a b

theorem bindPartR_view (parent : Nat) (m : ModelTables.NameMap) (s a b : Nat) :
    (ObserveRows.bindPartR parent m s a b).map rowView = (bindPart parent m s a b).map valView :=
  flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b =>
    entryPart_map_congr _ _ _ _ (by intros; rfl) key x s a b

theorem bindingsRows_view (t : ModelTables.Core) (p k : Nat) :
    (ObserveRows.bindingsRows t p k).map rowView = (bindingsWindow t p k).map valView :=
  flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b => bindPartR_view key x s a b

theorem modelRows_view (t : ModelTables.Core) (p k : Nat) :
    (ObserveRows.modelRows t p k).map rowView = (modelWindow t p k).map valView := by
  unfold ObserveRows.modelRows modelWindow
  rw [List.map_take, List.map_drop, List.map_take, List.map_drop]
  rfl

theorem countsRows_view (counts : List ModelIO.Count) (p k : Nat) :
    (ObserveRows.countsRows counts p k).map rowView = (countsWindow counts p k).map valView := by
  unfold ObserveRows.countsRows countsWindow
  rw [List.map_map, List.map_map]
  rfl

theorem eventsRows_view (events : Array Value) (p k : Nat) :
    (ObserveRows.eventsRows events p k).map rowView = (eventsWindow events p k).map valView := by
  unfold ObserveRows.eventsRows eventsWindow
  rw [List.map_map]
  rfl

theorem acksRows_view (acks : Hist Acknowledgment) (p k : Nat) :
    (ObserveRows.acksRows acks p k).map rowView = (acksWindow acks p k).map valView := by
  unfold ObserveRows.acksRows acksWindow
  rw [List.map_map, List.map_map]
  rfl

theorem acceptedRows_view (accepted : List String) (p k : Nat) :
    (ObserveRows.acceptedRows accepted p k).map rowView =
      (acceptedWindow accepted p k).map valView := by
  unfold ObserveRows.acceptedRows acceptedWindow
  exact idxValues_map_congr _ _ _ _ (by intros; rfl) _ _

theorem stableFilePartR_view (base key : Nat) (bucket : List (ModelTables.FileSlot × Nat))
    (s a b : Nat) :
    (ObserveRows.stableFilePartR base key bucket s a b).map rowView =
      (stableFilePart base key bucket s a b).map valView := by
  unfold ObserveRows.stableFilePartR stableFilePart
  exact idxValues_map_congr _ _ _ _ (by intros; rfl) _ _

theorem pendingFilePartR_view (base key : Nat) (bucket : List (ModelTables.FileSlot × Nat))
    (s a b : Nat) :
    (ObserveRows.pendingFilePartR base key bucket s a b).map rowView =
      (pendingFilePart base key bucket s a b).map valView := by
  unfold ObserveRows.pendingFilePartR pendingFilePart
  cases bucket with
  | nil => rfl
  | cons e l =>
    obtain ⟨slot, _⟩ := e
    exact idxValues_map_congr _ _ _ _ (by intros; rfl) _ _

theorem length_of_view {α β : Type} {xs : List α} {ys : List β}
    {f : α → Value × Option DevTransfer.Part} {g : β → Value × Option DevTransfer.Part}
    (h : xs.map f = ys.map g) : xs.length = ys.length := by
  rw [← List.length_map (f := f), h, List.length_map]

theorem filesRows_view (t : ModelTables.Core) (live stable p k : Nat) :
    (ObserveRows.filesRows t live stable p k).map rowView =
      (filesWindow t live stable p k).map valView := by
  unfold ObserveRows.filesRows filesWindow
  dsimp only
  have ha : (flat t.inodes entryCount (entryPart ObserveRows.liveFileRow) p k).map rowView =
      (flat t.inodes entryCount (entryPart liveFileItem) p k).map valView :=
    flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b =>
      entryPart_map_congr _ _ _ _ (by intros; rfl) key x s a b
  have hla := length_of_view ha
  rw [hla]
  have hb : (flat t.files (fun _ bucket => (stableImage bucket).length)
        (ObserveRows.stableFilePartR (live + 1)) (p - live)
        (k - (flat t.inodes entryCount (entryPart liveFileItem) p k).length)).map rowView =
      (flat t.files (fun _ bucket => (stableImage bucket).length) (stableFilePart (live + 1))
        (p - live) (k - (flat t.inodes entryCount (entryPart liveFileItem) p k).length)).map
        valView :=
    flat_map_congr _ _ _ _ _ _ _ _ fun key x s a b => stableFilePartR_view _ key x s a b
  have hlb := length_of_view hb
  rw [hlb]
  have hc := flat_map_congr t.files (fun _ bucket => pendingSize bucket)
    (ObserveRows.pendingFilePartR (live + stable + 1)) (pendingFilePart (live + stable + 1))
    rowView valView (p - live - stable)
    (k - (flat t.inodes entryCount (entryPart liveFileItem) p k).length -
      (flat t.files (fun _ bucket => (stableImage bucket).length) (stableFilePart (live + 1))
        (p - live) (k - (flat t.inodes entryCount (entryPart liveFileItem) p k).length)).length)
    fun key x s a b => pendingFilePartR_view _ key x s a b
  rw [List.map_append, List.map_append, List.map_append, List.map_append, ha, hb, hc]

theorem chunkRunR_view (ord length size n : Nat) : ∀ (rest : Tail) (j count : Nat),
    (ObserveRows.chunkRunR ord length size n rest j count).map rowView =
      (chunkRun (DevTransfer.hex32 ord) length size n rest j count).map dataView
  | _, _, 0 => rfl
  | rest, j, count + 1 => by
    simp only [ObserveRows.chunkRunR, chunkRun, List.map_cons,
      chunkRunR_view ord length size n (rest.drop size) (j + 1) count]
    rfl

theorem chunkRowsR_view (ord : Nat) (inode : Inode) (size n a b : Nat) :
    (ObserveRows.chunkRowsR ord inode size n a b).map rowView =
      (chunkItems ord inode size n a b).map dataView := by
  unfold ObserveRows.chunkRowsR chunkItems
  by_cases h : inode.bytes.size = 0 ∨ size = 0
  · simp only [h, ↓reduceIte]
    by_cases h2 : a = 0 ∧ 0 < b
    · simp only [h2]
      rfl
    · simp only [h2, ↓reduceIte]
      rfl
  · simp only [h, ↓reduceIte]
    exact chunkRunR_view _ _ _ _ _ _ _

theorem filesChunksR_view (size fbase pbase : Nat) (files : List Inode) (s c a b : Nat) :
    (ObserveRows.filesChunksR size fbase pbase files s c a b).map rowView =
      (filesChunks size fbase pbase files s c a b).map dataView :=
  flatCL_map_congr _ _ _ _ _ _ _ _ _ fun _ f _ _ a' b' => chunkRowsR_view _ f size _ a' b'

theorem chunkCount_pos (length size : Nat) : 0 < chunkCount length size := by
  unfold chunkCount
  split
  · omega
  · exact Nat.div_pos (by omega) (by omega)

/-- SW-N26s c2b: the spine reader of a file bucket's pending images = the c2a reader over the
copied history, at every window. -/
theorem pendingChunksB_eq (size fbase pbase : Nat) (bucket : List (ModelTables.FileSlot × Nat))
    (s c a b : Nat) :
    ObserveRows.pendingChunksB size fbase pbase bucket s c a b =
      ObserveRows.filesChunksR size fbase pbase (pendingImages bucket) s c a b := by
  match bucket with
  | [] => rfl
  | (slot, n) :: rest =>
    simp only [ObserveRows.pendingChunksB, ObserveRows.filesChunksR, pendingImages, pendingChunks]
    rw [N26Window.flatCL_armsC, FvapiProof.Store.Hist.map_eq, FvapiProof.Store.Hist.toList_def,
      List.map_id,
      N26Window.armsC_reached (fun (_ : Unit) (f : Inode) => chunkCount f.bytes.size size) _
        a (b - a) (fun x _ _ h => absurd h (Nat.ne_of_gt (chunkCount_pos _ _))),
      slot.pending.size_eq, N26Window.foldl_sumOf, Nat.zero_add, N26Window.spineMeet_eq,
      List.append_nil]
    rfl

theorem dataRows_view (t : ModelTables.Core) (size live stable liveParts stableParts p k : Nat) :
    (ObserveRows.dataRows t size live stable liveParts stableParts p k).map rowView =
      (dataWindow t size live stable liveParts stableParts p k).map dataView := by
  unfold ObserveRows.dataRows dataWindow
  dsimp only
  have ha := flatC_map_congr t.inodes (fun _ bucket => sumChunks size (liveFiles bucket))
    (fun _ bucket => (liveFiles bucket).length)
    (fun _ bucket => ObserveRows.filesChunksR size 1 0 (liveFiles bucket))
    (fun _ bucket => filesChunks size 1 0 (liveFiles bucket)) rowView dataView p k
    fun _ bucket s c a b => filesChunksR_view size 1 0 (liveFiles bucket) s c a b
  have hla := length_of_view ha
  rw [hla]
  have hb := flatC_map_congr t.files (fun _ bucket => sumChunks size (stableImage bucket))
    (fun _ bucket => (stableImage bucket).length)
    (fun _ bucket => ObserveRows.filesChunksR size (live + 1) liveParts (stableImage bucket))
    (fun _ bucket => filesChunks size (live + 1) liveParts (stableImage bucket)) rowView dataView
    (p - liveParts) (k - (flatC t.inodes (fun _ bucket => sumChunks size (liveFiles bucket))
      (fun _ bucket => (liveFiles bucket).length)
      (fun _ bucket => filesChunks size 1 0 (liveFiles bucket)) p k).length)
    fun _ bucket s c a b =>
      filesChunksR_view size (live + 1) liveParts (stableImage bucket) s c a b
  have hlb := length_of_view hb
  rw [hlb]
  have hc := flatC_map_congr t.files (fun _ bucket => pendingChunks size bucket)
    (fun _ bucket => pendingSize bucket)
    (fun _ bucket => ObserveRows.pendingChunksB size (live + stable + 1) (liveParts + stableParts)
      bucket)
    (fun _ bucket => filesChunks size (live + stable + 1) (liveParts + stableParts)
      (pendingImages bucket)) rowView dataView (p - liveParts - stableParts)
    (k - (flatC t.inodes (fun _ bucket => sumChunks size (liveFiles bucket))
      (fun _ bucket => (liveFiles bucket).length)
      (fun _ bucket => filesChunks size 1 0 (liveFiles bucket)) p k).length -
      (flatC t.files (fun _ bucket => sumChunks size (stableImage bucket))
        (fun _ bucket => (stableImage bucket).length)
        (fun _ bucket => filesChunks size (live + 1) liveParts (stableImage bucket))
        (p - liveParts) (k - (flatC t.inodes (fun _ bucket => sumChunks size (liveFiles bucket))
          (fun _ bucket => (liveFiles bucket).length)
          (fun _ bucket => filesChunks size 1 0 (liveFiles bucket)) p k).length)).length)
    fun _ bucket s c a b => by
      simp only [pendingChunksB_eq]
      exact filesChunksR_view size (live + stable + 1) (liveParts + stableParts)
        (pendingImages bucket) s c a b
  rw [List.map_append, List.map_append, List.map_append, List.map_append, ha, hb, hc]

/-- Section `name`'s frozen window, viewed (`data`: its items + parts; else items alone). -/
def sectionViews (m : Option ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : Regions) (name : String) (p k : Nat) :
    List (Value × Option DevTransfer.Part) :=
  match name with
  | "acknowledgments" => (acksWindow acks p k).map valView
  | "accepted" => (acceptedWindow accepted p k).map valView
  | _ =>
    match m with
    | none => []
    | some m =>
      let t := m.persistence.core
      match name with
      | "model" => (modelWindow t p k).map valView
      | "counts" => (countsWindow m.counts p k).map valView
      | "events" => (eventsWindow m.events p k).map valView
      | "inodes" => (inodesWindow t p k).map valView
      | "bindings" => (bindingsWindow t p k).map valView
      | "file_windows" => (fileWindowsWindow t r.live p k).map valView
      | "file_pending" => (filePendingWindow t (r.live + r.stable + 1) p k).map valView
      | "directory_windows" => (directoryWindowsWindow t p k).map valView
      | "directory_stable" => (directoryStableWindow t p k).map valView
      | "directory_pending" => (directoryPendingWindow t p k).map valView
      | "directory_pending_bindings" => (directoryPendingBindingsWindow t p k).map valView
      | "files" => (filesWindow t r.live r.stable p k).map valView
      | "data" => (dataWindow t size r.live r.stable r.liveParts r.stableParts p k).map dataView
      | _ => []

/-- Every section's rows, viewed = its frozen window, viewed (any name, any machine). -/
theorem sectionRows_view (m : Option ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : Regions) (name : String) (p k : Nat) :
    (ObserveRows.sectionRows m acks accepted size r name p k).map rowView =
      sectionViews m acks accepted size r name p k := by
  unfold ObserveRows.sectionRows
  split
  · exact acksRows_view acks p k
  · exact acceptedRows_view accepted p k
  · cases m with
    | none =>
      unfold sectionViews
      split <;> first | contradiction | simp_all | rfl
    | some m =>
      dsimp only
      split
      · exact modelRows_view _ _ _
      · exact countsRows_view _ _ _
      · exact eventsRows_view _ _ _
      · exact inodesRows_view _ _ _
      · exact bindingsRows_view _ _ _
      · exact fileWindowsRows_view _ _ _ _
      · exact filePendingRows_view _ _ _ _
      · exact directoryWindowsRows_view _ _ _
      · exact directoryStableRows_view _ _ _
      · exact directoryPendingRows_view _ _ _
      · exact directoryPendingBindingsRows_view _ _ _
      · exact filesRows_view _ _ _ _ _
      · exact dataRows_view _ _ _ _ _ _ _ _
      · unfold sectionViews
        split <;> first | contradiction | simp_all | rfl

/-- `sectionViews` in closed form: `data` = its window's items + parts; every other name = its
frozen window's items, no part. -/
theorem sectionViews_shape (m : Option ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : Regions) (name : String) (p k : Nat) :
    sectionViews m acks accepted size r name p k =
      if name = "data" then
        (match m with
          | none => []
          | some m => (dataWindow m.persistence.core size r.live r.stable r.liveParts
              r.stableParts p k).map dataView)
      else (sectionWindow m acks accepted size r name p k).map valView := by
  by_cases hd : name = "data"
  · subst hd
    simp only [↓reduceIte]
    cases m <;> rfl
  · simp only [hd, ↓reduceIte]
    unfold sectionViews
    split
    · rfl
    · rfl
    · cases m with
      | none =>
        unfold sectionWindow
        split <;> first | contradiction | simp_all | rfl
      | some m =>
        dsimp only
        split
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · contradiction
        · unfold sectionWindow
          split <;> (try split) <;> first | contradiction | simp_all | rfl

/-- The rows' item values = the frozen window. -/
theorem sectionRows_build (m : Option ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : Regions) (name : String) (p k : Nat) :
    (ObserveRows.sectionRows m acks accepted size r name p k).map ObserveRows.Row.build =
      sectionWindow m acks accepted size r name p k := by
  have h := congrArg (List.map Prod.fst) (sectionRows_view m acks accepted size r name p k)
  rw [List.map_map, sectionViews_shape] at h
  rw [show (ObserveRows.Row.build) = Prod.fst ∘ rowView from rfl, h]
  by_cases hd : name = "data"
  · subst hd
    simp only [↓reduceIte]
    cases m with
    | none => rfl
    | some m =>
      rw [List.map_map]
      rfl
  · simp only [hd, ↓reduceIte, List.map_map]
    exact List.map_id _

/-- The rows' parts = the frozen window's (`data`), else none. -/
theorem sectionRows_parts (m : Option ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : Regions) (name : String) (p k : Nat) :
    (ObserveRows.sectionRows m acks accepted size r name p k).filterMap ObserveRows.Row.part? =
      if name == "data" then dataParts m size r p k else [] := by
  have h := congrArg (List.filterMap Prod.snd)
    (sectionRows_view m acks accepted size r name p k)
  rw [List.filterMap_map, sectionViews_shape] at h
  rw [show (ObserveRows.Row.part?) = Prod.snd ∘ rowView from rfl, h]
  by_cases hd : name = "data"
  · subst hd
    simp only [↓reduceIte, beq_self_eq_true]
    cases m with
    | none => rfl
    | some m =>
      rw [List.filterMap_map]
      simp only [dataParts]
      show List.filterMap (some ∘ Prod.snd) _ = List.map Prod.snd _
      rw [List.filterMap_eq_map]
  · have hb : (name == "data") = false := by simpa using hd
    simp only [hd, hb, ↓reduceIte, Bool.false_eq_true, List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl

/-- Either every row has a part or none does. -/
theorem sectionRows_uniform (m : Option ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : Regions) (name : String) (p k : Nat) :
    (∀ row ∈ ObserveRows.sectionRows m acks accepted size r name p k, row.part? = none) ∨
      (∀ row ∈ ObserveRows.sectionRows m acks accepted size r name p k, row.part?.isSome) := by
  have h := sectionRows_view m acks accepted size r name p k
  rw [sectionViews_shape] at h
  by_cases hd : name = "data"
  · right
    intro row hrow
    have hm := List.mem_map_of_mem (f := rowView) hrow
    rw [h] at hm
    simp only [hd, ↓reduceIte] at hm
    cases m with
    | none => simp at hm
    | some m =>
      obtain ⟨e, -, he⟩ := List.mem_map.mp hm
      have : row.part? = some e.2 := by
        have := congrArg Prod.snd he
        simpa [rowView, dataView] using this.symm
      simp [this]
  · left
    intro row hrow
    have hm := List.mem_map_of_mem (f := rowView) hrow
    rw [h] at hm
    simp only [hd, ↓reduceIte] at hm
    obtain ⟨v, -, hv⟩ := List.mem_map.mp hm
    have := congrArg Prod.snd hv
    simpa [rowView, valView] using this.symm

/-- A row's width = its item's printed size (E-A28: a `files` row's closed form). -/
theorem width_eq (shape : FvapiSpec.Store.Formats.Sha256Output32) (row : ObserveRows.Row) :
    row.width = printSize row.build := by
  cases row with
  | file n inode =>
    show (if inode.bytes.size ≤ maxNumber then ObserveRows.fileWidth n inode.bytes.size
      else printSize (fileItem n inode)) = printSize (fileItem n inode)
    by_cases h : inode.bytes.size ≤ maxNumber
    · simp only [h, ↓reduceIte]
      unfold ObserveRows.fileWidth fileItem
      rw [FvapiProof.Store.N26Page.printSize_object, FvapiProof.Store.N26Page.printSize_object]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, FvapiProof.Store.N26Page.memberSize]
      rw [show printSize (Value.str (Fvapi.Store.sha256 inode.bytes).hex) =
          strSize (Fvapi.Hash.hex (Fvapi.Hash.sha256 inode.bytes)) from rfl,
        show printSize (Value.str (String.ofList (List.replicate 64 '0'))) =
          strSize (String.ofList (List.replicate 64 '0')) from rfl,
        FvapiProof.Store.N26Page.strSize_hex,
        shape _ h, FvapiProof.Store.N26Page.strSize_zeros]
    · simp only [h, ↓reduceIte]
  | _ => rfl

/-! ## The count over rows = the frozen count; the row plan = the frozen lazy page -/

theorem scanR_none (shape : FvapiSpec.Store.Formats.Sha256Output32) (id name : String)
    (total position limit : Nat) (attached : Bool) :
    ∀ (n k items metas data : Nat) (best : Option Nat) (rows : List ObserveRows.Row),
      (∀ row ∈ rows, row.part? = none) →
      ObservePage.scanR id name total position limit attached n k items metas data best rows =
        ObservePage.scan id name total position limit attached k items metas data best
          ((rows.take n).map ObserveRows.Row.build) []
  | 0, _, _, _, _, best, rows, _ => by simp [ObservePage.scanR, ObservePage.scan]
  | n + 1, _, _, _, _, best, [], _ => by simp [ObservePage.scanR, ObservePage.scan]
  | n + 1, k, items, metas, data, best, r :: rest, h => by
    have hr : r.part? = none := h r (List.mem_cons_self ..)
    simp only [ObservePage.scanR, List.take_succ_cons, List.map_cons, ObservePage.scan,
      ObservePage.addPart, hr, width_eq shape]
    exact scanR_none shape id name total position limit attached n (k + 1) _ _ _ _ rest
      fun row hm => h row (List.mem_cons_of_mem _ hm)

theorem scanR_some (shape : FvapiSpec.Store.Formats.Sha256Output32) (id name : String)
    (total position limit : Nat) (attached : Bool) :
    ∀ (n k items metas data : Nat) (best : Option Nat) (rows : List ObserveRows.Row),
      (∀ row ∈ rows, row.part?.isSome) →
      ObservePage.scanR id name total position limit attached n k items metas data best rows =
        ObservePage.scan id name total position limit attached k items metas data best
          ((rows.take n).map ObserveRows.Row.build) (rows.filterMap ObserveRows.Row.part?)
  | 0, _, _, _, _, best, rows, _ => by simp [ObservePage.scanR, ObservePage.scan]
  | n + 1, _, _, _, _, best, [], _ => by simp [ObservePage.scanR, ObservePage.scan]
  | n + 1, k, items, metas, data, best, r :: rest, h => by
    obtain ⟨part, hp⟩ := Option.isSome_iff_exists.mp (h r (List.mem_cons_self ..))
    simp only [ObservePage.scanR, List.take_succ_cons, List.map_cons, ObservePage.scan,
      ObservePage.addPart, hp, List.filterMap_cons, width_eq shape]
    exact scanR_some shape id name total position limit attached n (k + 1) _ _ _ _ rest
      fun row hm => h row (List.mem_cons_of_mem _ hm)

theorem any_part (rows : List ObserveRows.Row) :
    rows.any (·.part?.isSome) = !(rows.filterMap ObserveRows.Row.part?).isEmpty := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    cases hp : r.part? with
    | none => simp [hp, ih]
    | some part => simp [hp]

/-- The count over a window's rows = the frozen count over its values + parts (E-A28: a `files`
row's closed-form width). -/
theorem pageCountR_eq (shape : FvapiSpec.Store.Formats.Sha256Output32) (id name : String)
    (total position limit : Nat) (rows : List ObserveRows.Row)
    (hu : (∀ row ∈ rows, row.part? = none) ∨ (∀ row ∈ rows, row.part?.isSome)) :
    ObservePage.pageCountR id name total position limit rows =
      ObservePage.pageCount id name total position limit (rows.map ObserveRows.Row.build)
        (rows.filterMap ObserveRows.Row.part?) := by
  unfold ObservePage.pageCountR ObservePage.pageCount
  by_cases h0 : total ≤ position
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte, any_part, ← List.map_take]
    rcases hu with hn | hs
    · have he : rows.filterMap ObserveRows.Row.part? = [] :=
        List.filterMap_eq_nil_iff.mpr fun a ha => hn a ha
      rw [he]
      exact scanR_none shape id name total position limit _ _ 1 0 0 0 none rows hn
    · exact scanR_some shape id name total position limit _ _ 1 0 0 0 none rows hs

/-- The row plan of a lazy source denotes the frozen lazy page exactly: the same count, reply and
attachments, for every source, section name and position (E-A28). -/
theorem sourceRowsPlan_denote (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (source : DevTransfer.ObsSource) (id name : String) (chunk total position limit : Nat) :
    (ObservePage.sourceRowsPlan source id name chunk total position limit).map
        (fun pp => (pp.count, (ObservePage.FramePlan.page pp).denote)) =
      ObservePage.sourcePage source id name chunk total position limit := by
  unfold ObservePage.sourceRowsPlan ObservePage.sourcePage ObservePage.windowPage
  dsimp only
  rw [pageCountR_eq shape _ _ _ _ _ _ (sectionRows_uniform _ _ _ _ _ _ _ _), sectionRows_build,
    sectionRows_parts, Option.map_map]
  congr 1
  funext count
  simp only [Function.comp, ObservePage.FramePlan.denote, List.map_take, sectionRows_build,
    sectionRows_parts]

end FvapiProof.Store.N26Rows
