import FvapiProof.Store.N26Totals

/-! Store walks SW-N26b (b2i): the lazy section reads assembled against the frozen capture itself —
for every section of `ModelCapture.sections` over the projected machine, the table-side window by
its name = its items' slice and the start's region counts = the frozen counts the files + data
windows need (B1 over `sections_some` / `sections_none`). -/

namespace FvapiProof.Store.N26Assembly

open Fvapi.Store Fvapi.Store.ModelTables Fvapi.Store.ObservePages
open FvapiProof.Store.N22Unique (RuntimeInv Singletons)

theorem sectionWindow_some (mt : ModelIO.Machine) (inv : RuntimeInv mt.persistence.core)
    (acks : Hist Acknowledgment) (accepted : List String) (size : Nat) :
    ∀ sect ∈ ModelCapture.sections (some (mt.map Tables.project)) acks accepted size,
      ∀ p k, sectionWindow (some mt) acks accepted size (regionsOf mt.persistence.core size)
        sect.name p k = (sect.items.toList.drop p).take k := by
  rw [FvapiProof.Store.N26Sections.sections_some]
  unfold FvapiProof.Store.N26Sections.sectionsR
  intro sect hmem
  simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have wf := mt.persistence.wf
  have s := inv.single
  have hlive : (regionsOf mt.persistence.core size).live =
      (FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project).length :=
    FvapiProof.Store.N26Totals.live_total wf s
  have hstable : (regionsOf mt.persistence.core size).stable =
      (FvapiProof.Store.N26Sections.stables
        (FvapiProof.Store.N26Size.sortedFiles mt.persistence.core.project)).length :=
    FvapiProof.Store.N26Totals.stable_total s
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> intro p k
  · show modelWindow mt.persistence.core p k = _
    rw [FvapiProof.Store.N26Pages.modelWindow_eq]
    rfl
  · show countsWindow mt.counts p k = _
    rw [FvapiProof.Store.N26Pages.countsWindow_eq]
    simp only [Array.toList_map]
    rfl
  · show eventsWindow mt.events p k = _
    rw [FvapiProof.Store.N26Pages.eventsWindow_eq]
    rfl
  · show inodesWindow mt.persistence.core p k = _
    rw [FvapiProof.Store.N26Pages.inodesWindow_eq wf s, List.toList_toArray]
    rfl
  · show bindingsWindow mt.persistence.core p k = _
    rw [FvapiProof.Store.N26Pages.bindingsWindow_eq s]
    simp only [Array.toList_map]
    rfl
  · show fileWindowsWindow mt.persistence.core (regionsOf mt.persistence.core size).live p k = _
    rw [hlive, FvapiProof.Store.N26Pages.fileWindowsWindow_eq s, List.toList_toArray]
    rfl
  · show filePendingWindow mt.persistence.core ((regionsOf mt.persistence.core size).live +
      (regionsOf mt.persistence.core size).stable + 1) p k = _
    rw [hlive, hstable, FvapiProof.Store.N26Pages.filePendingWindow_eq s, List.toList_toArray]
    rfl
  · show directoryWindowsWindow mt.persistence.core p k = _
    rw [FvapiProof.Store.N26Pages.directoryWindowsWindow_eq s, List.toList_toArray]
    rfl
  · show directoryStableWindow mt.persistence.core p k = _
    rw [FvapiProof.Store.N26Pages.directoryStableWindow_eq s, List.toList_toArray]
    rfl
  · show directoryPendingWindow mt.persistence.core p k = _
    rw [FvapiProof.Store.N26Pages.directoryPendingWindow_eq s, List.toList_toArray]
    rfl
  · show directoryPendingBindingsWindow mt.persistence.core p k = _
    rw [FvapiProof.Store.N26Pages.directoryPendingBindingsWindow_eq s, List.toList_toArray]
    rfl
  · show filesWindow mt.persistence.core (regionsOf mt.persistence.core size).live
      (regionsOf mt.persistence.core size).stable p k = _
    rw [hlive, hstable, FvapiProof.Store.N26Pages.filesWindow_eq wf s]
    rfl
  · show (dataWindow mt.persistence.core size (regionsOf mt.persistence.core size).live
        (regionsOf mt.persistence.core size).stable (regionsOf mt.persistence.core size).liveParts
        (regionsOf mt.persistence.core size).stableParts p k).map (·.1) = _
    have hlp : (regionsOf mt.persistence.core size).liveParts =
        (FvapiProof.Store.N26Data.dataTriples (FvapiProof.Store.N26Sections.fileEntries 1
          (FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project)) size).length :=
      FvapiProof.Store.N26Totals.liveParts_total wf s size
    have hsp : (regionsOf mt.persistence.core size).stableParts =
        (FvapiProof.Store.N26Data.dataTriples (FvapiProof.Store.N26Sections.fileEntries
          ((FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project).length + 1)
          (FvapiProof.Store.N26Sections.stables
            (FvapiProof.Store.N26Size.sortedFiles mt.persistence.core.project))) size).length :=
      (FvapiProof.Store.N26Totals.stableParts_total s size).trans
        (FvapiProof.Store.N26Totals.dataTriples_length _ _ _ _)
    rw [hlive, hstable, hlp, hsp, FvapiProof.Store.N26Data.dataWindow_eq wf s size p k]
    have hlen : (DevTransfer.dataSection (FvapiProof.Store.N26Data.frozenFiles mt.persistence.core)
        size).1.toList.length ≤ (DevTransfer.dataSection
          (FvapiProof.Store.N26Data.frozenFiles mt.persistence.core) size).2.toList.length := by
      rw [FvapiProof.Store.N26Data.dataSection_eq]
      simp [FvapiProof.Store.N26Window.idxValues_length]
    simp only [List.map_take, List.map_drop, List.map_fst_zip hlen]
    rfl
  · show acksWindow acks p k = _
    rw [FvapiProof.Store.N26Pages.acksWindow_eq, ← FvapiProof.Store.N26Pages.ackItems_toList]
  · show acceptedWindow accepted p k = _
    rw [FvapiProof.Store.N26Pages.acceptedWindow_eq, List.toList_toArray]

/-- The pure backend: acknowledgments + accepted alone; every other section empty. -/
theorem sectionWindow_none (acks : Hist Acknowledgment) (accepted : List String) (size : Nat)
    (r : Regions) :
    ∀ sect ∈ ModelCapture.sections none acks accepted size,
      ∀ p k, sectionWindow none acks accepted size r sect.name p k =
        (sect.items.toList.drop p).take k := by
  rw [FvapiProof.Store.N26Sections.sections_none]
  intro sect hmem
  simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> intro p k
  all_goals first
    | (show acksWindow acks p k = _
       rw [FvapiProof.Store.N26Pages.acksWindow_eq, ← FvapiProof.Store.N26Pages.ackItems_toList])
    | (show acceptedWindow accepted p k = _
       rw [FvapiProof.Store.N26Pages.acceptedWindow_eq, List.toList_toArray])
    | (show [] = _
       simp [DevTransfer.fileItems, FvapiProof.Store.N26Data.dataSection_eq,
         FvapiProof.Store.N26Data.dataTriples, Fvapi.Store.ObserveWindow.idxValues])

/-- The data section's parts: the window's parts = the frozen parts' slice. -/
theorem dataParts_some (mt : ModelIO.Machine) (inv : RuntimeInv mt.persistence.core)
    (acks : Hist Acknowledgment) (accepted : List String) (size : Nat) :
    ∀ sect ∈ ModelCapture.sections (some (mt.map Tables.project)) acks accepted size,
      sect.name = "data" → ∀ p k,
        dataParts (some mt) size (regionsOf mt.persistence.core size) p k =
          (sect.parts.toList.drop p).take k := by
  rw [FvapiProof.Store.N26Sections.sections_some]
  unfold FvapiProof.Store.N26Sections.sectionsR
  intro sect hmem hname p k
  simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals (try (simp at hname; done))
  have wf := mt.persistence.wf
  have s := inv.single
  show (dataWindow mt.persistence.core size (regionsOf mt.persistence.core size).live
      (regionsOf mt.persistence.core size).stable (regionsOf mt.persistence.core size).liveParts
      (regionsOf mt.persistence.core size).stableParts p k).map (·.2) = _
  have hlp : (regionsOf mt.persistence.core size).liveParts =
      (FvapiProof.Store.N26Data.dataTriples (FvapiProof.Store.N26Sections.fileEntries 1
        (FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project)) size).length :=
    FvapiProof.Store.N26Totals.liveParts_total wf s size
  have hsp : (regionsOf mt.persistence.core size).stableParts =
      (FvapiProof.Store.N26Data.dataTriples (FvapiProof.Store.N26Sections.fileEntries
        ((FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project).length + 1)
        (FvapiProof.Store.N26Sections.stables
          (FvapiProof.Store.N26Size.sortedFiles mt.persistence.core.project))) size).length :=
    (FvapiProof.Store.N26Totals.stableParts_total s size).trans
      (FvapiProof.Store.N26Totals.dataTriples_length _ _ _ _)
  have hlive : (regionsOf mt.persistence.core size).live =
      (FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project).length :=
    FvapiProof.Store.N26Totals.live_total wf s
  have hstable : (regionsOf mt.persistence.core size).stable =
      (FvapiProof.Store.N26Sections.stables
        (FvapiProof.Store.N26Size.sortedFiles mt.persistence.core.project)).length :=
    FvapiProof.Store.N26Totals.stable_total s
  rw [hlive, hstable, hlp, hsp, FvapiProof.Store.N26Data.dataWindow_eq wf s size p k]
  have hlen : (DevTransfer.dataSection (FvapiProof.Store.N26Data.frozenFiles mt.persistence.core)
      size).2.toList.length ≤ (DevTransfer.dataSection
        (FvapiProof.Store.N26Data.frozenFiles mt.persistence.core) size).1.toList.length := by
    rw [FvapiProof.Store.N26Data.dataSection_eq]
    simp [FvapiProof.Store.N26Window.idxValues_length]
  simp only [List.map_take, List.map_drop, List.map_snd_zip hlen]
  rfl

/-- The source's section totals = the frozen sections' item counts (the descriptor's totals). -/
theorem sectionTotal_some (mt : ModelIO.Machine) (inv : RuntimeInv mt.persistence.core)
    (acks : Hist Acknowledgment) (accepted : List String) (size : Nat) :
    ∀ sect ∈ ModelCapture.sections (some (mt.map Tables.project)) acks accepted size,
      sectionTotal (some mt) acks accepted size (regionsOf mt.persistence.core size) sect.name =
        sect.items.size := by
  rw [FvapiProof.Store.N26Sections.sections_some]
  unfold FvapiProof.Store.N26Sections.sectionsR
  intro sect hmem
  simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have wf := mt.persistence.wf
  have s := inv.single
  have hlive : (regionsOf mt.persistence.core size).live =
      (FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project).length :=
    FvapiProof.Store.N26Totals.live_total wf s
  have hstable : (regionsOf mt.persistence.core size).stable =
      (FvapiProof.Store.N26Sections.stables
        (FvapiProof.Store.N26Size.sortedFiles mt.persistence.core.project)).length :=
    FvapiProof.Store.N26Totals.stable_total s
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · rfl
  · show mt.counts.length = _
    simp only [ModelObserve.sortCounts, Array.size_map, List.size_toArray, List.length_mergeSort]
    rfl
  · rfl
  · show (regionsOf mt.persistence.core size).live = _
    rw [hlive, List.size_toArray, FvapiProof.Store.N26Totals.imageItems_length]
    rfl
  · show Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.names (fun _ n => nameCount n) = _
    rw [FvapiProof.Store.N26Totals.bindings_total s, Array.size_map, List.size_toArray,
      List.length_map]
    rfl
  · show Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.files
      Fvapi.Store.ObserveWindow.entryCount = _
    rw [FvapiProof.Store.N26Totals.fileWindows_total s
      ((FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project).length + 1),
      List.size_toArray]
    rfl
  · show Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.files
      (fun _ bucket => pendingSize bucket) = _
    rw [FvapiProof.Store.N26Totals.filePending_total s
      ((FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project).length +
        (FvapiProof.Store.N26Sections.stables
          (FvapiProof.Store.N26Size.sortedFiles mt.persistence.core.project)).length + 1),
      List.size_toArray]
    rfl
  · show Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.directories
      Fvapi.Store.ObserveWindow.entryCount = _
    rw [FvapiProof.Store.N26Totals.dirWindows_total s, List.size_toArray]
    rfl
  · show Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.directories
      (fun _ bucket => nameCount (stableRoot bucket)) = _
    rw [FvapiProof.Store.N26Totals.dirStable_total s, List.size_toArray]
    rfl
  · show Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.directories
      (fun _ bucket => (pendingHist bucket).size) = _
    rw [FvapiProof.Store.N26Totals.dirPending_total s, List.size_toArray]
    rfl
  · show Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.directories
      (fun _ bucket => pendingBindingsSize bucket) = _
    rw [FvapiProof.Store.N26Totals.dirPendingBindings_total s, List.size_toArray]
    rfl
  · show (regionsOf mt.persistence.core size).live + (regionsOf mt.persistence.core size).stable +
      Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.files
        (fun _ bucket => pendingSize bucket) = _
    rw [hlive, hstable, FvapiProof.Store.N26Totals.pending_total s]
    simp only [DevTransfer.fileItems, Array.size_map, Array.size_append, List.size_toArray,
      FvapiProof.Store.N26Sections.fileEntries_length]
    rfl
  · show (regionsOf mt.persistence.core size).liveParts +
      (regionsOf mt.persistence.core size).stableParts +
      Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.files
        (fun _ bucket => pendingChunks size bucket) = _
    have hlp : (regionsOf mt.persistence.core size).liveParts =
        (FvapiProof.Store.N26Data.dataTriples (FvapiProof.Store.N26Sections.fileEntries 1
          (FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project)) size).length :=
      FvapiProof.Store.N26Totals.liveParts_total wf s size
    have hsp : (regionsOf mt.persistence.core size).stableParts =
        (FvapiProof.Store.N26Data.dataTriples (FvapiProof.Store.N26Sections.fileEntries
          ((FvapiProof.Store.N26Size.sortedLive mt.persistence.core.project).length + 1)
          (FvapiProof.Store.N26Sections.stables
            (FvapiProof.Store.N26Size.sortedFiles mt.persistence.core.project))) size).length :=
      (FvapiProof.Store.N26Totals.stableParts_total s size).trans
        (FvapiProof.Store.N26Totals.dataTriples_length _ _ _ _)
    rw [hlp, hsp, FvapiProof.Store.N26Totals.pendingParts_total s size,
      FvapiProof.Store.N26Data.dataSection_eq]
    simp only [List.size_toArray, FvapiProof.Store.N26Window.idxValues_length, Array.toList_append,
      FvapiProof.Store.N26Data.dataTriples_append, List.length_append,
      FvapiProof.Store.N26Data.dataTriples_entries_length]
    rfl
  · show acks.size = _
    rw [← Array.length_toList, FvapiProof.Store.N26Pages.ackItems_toList, List.length_map,
      Hist.toList_def, List.length_reverse, ← acks.size_eq]
  · show accepted.length = _
    simp

/-- The pure backend's totals: acknowledgments + accepted; every other section 0. -/
theorem sectionTotal_none (acks : Hist Acknowledgment) (accepted : List String) (size : Nat)
    (r : Regions) :
    ∀ sect ∈ ModelCapture.sections none acks accepted size,
      sectionTotal none acks accepted size r sect.name = sect.items.size := by
  rw [FvapiProof.Store.N26Sections.sections_none]
  intro sect hmem
  simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals first
    | (show acks.size = _
       rw [← Array.length_toList, FvapiProof.Store.N26Pages.ackItems_toList, List.length_map,
         Hist.toList_def, List.length_reverse, ← acks.size_eq])
    | (show accepted.length = _
       simp)
    | (show 0 = _
       simp [DevTransfer.fileItems, FvapiProof.Store.N26Data.dataSection_eq,
         FvapiProof.Store.N26Data.dataTriples, Fvapi.Store.ObserveWindow.idxValues])

end FvapiProof.Store.N26Assembly
