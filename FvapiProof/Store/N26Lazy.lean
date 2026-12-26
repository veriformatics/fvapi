import FvapiProof.Store.N26Page
import FvapiProof.Store.N26Assembly
import FvapiProof.Store.G4Driver

/-! Store walks SW-N26b w1 (B1 + B2 at the page): a lazy observation page = the frozen eager
section's page under the contract's count rule. `ObservePage.windowPage` over a frozen section's
window (its items + aligned parts from `position`) = `contractPage`: the largest count k ≤
min(1,024, total − position) whose exact frozen page (`DevTransfer.pageValue` +
`pageAttachments`) meets the wire comparator (every k tested, no monotonicity assumed), the exact
empty page at the end, `none` when no count fits. `ObservePage.sourcePage` over a source whose
machine meets the runtime identities reads that window (`N26Assembly`), so its pages are the
frozen capture's (`sourcePage_frozen`). -/

namespace FvapiProof.Store.N26Lazy

open Fvapi.Json Fvapi.Store Fvapi.Store.ObservePage
open FvapiProof.Bytes (listOf)

/-- The wire comparator on the frozen eager page at count `j`. -/
def frozenFits (t : DevTransfer.Transfer) (E : DevTransfer.Section) (position limit j : Nat) :
    Bool :=
  match DevTransfer.pageCost (DevRender.ok "diagnostic-page" (DevTransfer.pageValue t E position j))
      (DevTransfer.pageAttachments E position j) with
  | some c => decide (c.1 ≤ limit ∧ c.1 + c.2 ≤ limit)
  | none => false

/-- The frozen eager page at count `j`: count, wrapped value, attachments. -/
def frozenPage (t : DevTransfer.Transfer) (E : DevTransfer.Section) (position j : Nat) :
    Nat × Value × List DevProtocol.Attachment :=
  (j, DevRender.ok "diagnostic-page" (DevTransfer.pageValue t E position j),
    DevTransfer.pageAttachments E position j)

/-- The contract's page over the eager section (N26b Page, B2): position = total → the exact empty
page; else the largest count whose frozen page fits; `none` when no count fits. -/
def contractPage (t : DevTransfer.Transfer) (E : DevTransfer.Section) (position limit : Nat) :
    Option (Nat × Value × List DevProtocol.Attachment) :=
  (if E.items.size ≤ position then some 0
    else (List.range' 1 (min (E.items.size - position) DevTransfer.pageItems)).foldl
      (fun b j => if frozenFits t E position limit j then some j else b) none).map
    (frozenPage t E position)

/-- A frozen section's parts: none (every section but `data`), or aligned with its items, each
part's length within its byte list and `maxNumber`. -/
def PartsOK (E : DevTransfer.Section) : Prop :=
  E.parts = #[] ∨ (E.parts.size = E.items.size ∧
    ∀ part ∈ E.parts, part.2 ≤ (listOf part.1).length ∧ part.2 ≤ maxNumber)

/-- A window prefix = the frozen array's slice. -/
theorem take_window {α : Type} (a : Array α) (position width j : Nat) (hj : j ≤ width) :
    ((a.toList.drop position).take width).take j = (a.extract position (position + j)).toList := by
  rw [List.take_take, Nat.min_eq_left hj, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]

theorem pageValue_eq (t : DevTransfer.Transfer) (E : DevTransfer.Section) (position width j : Nat)
    (hj : j ≤ width) :
    DevTransfer.pageValue t E position j =
      pageValueOf t.id E.name E.items.size position j
        (((E.items.toList.drop position).take width).take j) := by
  rw [take_window E.items position width j hj]
  rfl

theorem pageAtts_eq (E : DevTransfer.Section) (position width j : Nat) (hj : j ≤ width) :
    DevTransfer.pageAttachments E position j =
      pageAtts position ((E.parts.toList.drop position).take width) j := by
  unfold DevTransfer.pageAttachments pageAtts
  rw [take_window E.parts position width j hj]

theorem pageAtts_windowAtts (position : Nat) (P : List DevTransfer.Part) (j : Nat) :
    pageAtts position P j = FvapiProof.Store.N26Page.windowAtts position P j := rfl

/-- The counted comparator over the frozen window = the comparator on the frozen page. -/
theorem fitsW_frozen (shape : FvapiSpec.Store.Formats.Sha256Output32) (t : DevTransfer.Transfer)
    (E : DevTransfer.Section) (hparts : PartsOK E) (position limit width j : Nat) (hj1 : 1 ≤ j)
    (hj : j ≤ width) (hwidth : width ≤ E.items.size - position) :
    FvapiProof.Store.N26Page.fitsW t.id E.name E.items.size position limit
        (!((E.parts.toList.drop position).take width).isEmpty)
        ((E.items.toList.drop position).take width) ((E.parts.toList.drop position).take width) j =
      frozenFits t E position limit j := by
  have hW : j ≤ ((E.items.toList.drop position).take width).length := by
    simp only [List.length_take, List.length_drop, Array.length_toList]
    omega
  have hP : (E.parts.toList.drop position).take width = [] ∨
      (j ≤ ((E.parts.toList.drop position).take width).length ∧
        ∀ part ∈ ((E.parts.toList.drop position).take width).take j,
          part.2 ≤ (listOf part.1).length ∧ part.2 ≤ maxNumber) := by
    rcases hparts with h | ⟨hsize, hb⟩
    · left
      simp [h]
    · right
      refine ⟨?_, fun part hm => hb part ?_⟩
      · simp only [List.length_take, List.length_drop, Array.length_toList, hsize]
        omega
      · exact Array.mem_def.mpr
          (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hm)))
  unfold frozenFits
  rw [pageValue_eq t E position width j hj, pageAtts_eq E position width j hj,
    pageAtts_windowAtts,
    FvapiProof.Store.N26Page.windowCost_counted shape t.id E.name E.items.size position _ _ j hj1
      hW hP]
  rfl

/-- The last count whose page fits, over pointwise-equal predicates + results. -/
theorem foldl_map_congr {β : Type} (p q : Nat → Bool) (f g : Nat → β) (s n : Nat)
    (hpq : ∀ j, s ≤ j → j < s + n → p j = q j) (hfg : ∀ j, s ≤ j → j < s + n → f j = g j) :
    ((List.range' s n).foldl (fun b j => if p j then some j else b) none).map f =
      ((List.range' s n).foldl (fun b j => if q j then some j else b) none).map g := by
  have hfold : ∀ (s n : Nat) (b : Option Nat), (∀ j, s ≤ j → j < s + n → p j = q j) →
      (List.range' s n).foldl (fun b j => if p j then some j else b) b =
        (List.range' s n).foldl (fun b j => if q j then some j else b) b := by
    intro s n
    induction n generalizing s with
    | zero => intro b _; rfl
    | succ n ih =>
      intro b h
      rw [List.range'_succ, List.foldl_cons, List.foldl_cons, h s (Nat.le_refl s) (by omega)]
      exact ih (s + 1) _ (fun j h1 h2 => h j (by omega) (by omega))
  rw [hfold s n none hpq]
  generalize hres : (List.range' s n).foldl (fun b j => if q j then some j else b) none = res
  cases res with
  | none => rfl
  | some k =>
    obtain ⟨-, hk⟩ := FvapiProof.Store.N26Page.lastFit_spec q s n none
    rcases hk k hres with ⟨hb, -⟩ | ⟨hk1, hk2, -, -⟩
    · cases hb
    · simp only [Option.map_some, hfg k hk1 hk2]

/-- B1 + B2 at the page: the counted window page = the contract's page over the frozen section. -/
theorem windowPage_frozen (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (t : DevTransfer.Transfer) (E : DevTransfer.Section) (hparts : PartsOK E)
    (position limit : Nat) :
    windowPage t.id E.name E.items.size position limit
        ((E.items.toList.drop position).take (min (E.items.size - position) DevTransfer.pageItems))
        ((E.parts.toList.drop position).take (min (E.items.size - position) DevTransfer.pageItems))
      = contractPage t E position limit := by
  unfold windowPage contractPage
  rw [FvapiProof.Store.N26Page.pageCount_eq]
  by_cases h : E.items.size ≤ position
  · simp only [h, ↓reduceIte, Option.map_some, frozenPage]
    rw [pageValue_eq t E position (min (E.items.size - position) DevTransfer.pageItems) 0
        (Nat.zero_le _),
      pageAtts_eq E position (min (E.items.size - position) DevTransfer.pageItems) 0
        (Nat.zero_le _)]
  · simp only [h, ↓reduceIte]
    have hlen : ((E.items.toList.drop position).take
        (min (E.items.size - position) DevTransfer.pageItems)).take
          (min (E.items.size - position) DevTransfer.pageItems) =
        (E.items.toList.drop position).take
          (min (E.items.size - position) DevTransfer.pageItems) := by
      rw [List.take_take, Nat.min_self]
    have hwl : ((E.items.toList.drop position).take
        (min (E.items.size - position) DevTransfer.pageItems)).length =
          min (E.items.size - position) DevTransfer.pageItems := by
      simp only [List.length_take, List.length_drop, Array.length_toList]
      omega
    rw [hlen, hwl]
    apply foldl_map_congr
    · intro j hj1 hj2
      exact fitsW_frozen shape t E hparts position limit _ j hj1 (by omega) (Nat.min_le_left _ _)
    · intro j _ hj2
      simp only [frozenPage]
      rw [pageValue_eq t E position (min (E.items.size - position) DevTransfer.pageItems) j
          (by omega), pageAtts_eq E position (min (E.items.size - position) DevTransfer.pageItems) j
          (by omega)]

/-! ## The capture a lazy source stands for -/

open Fvapi.Store.ModelTables Fvapi.Store.ObservePages
open FvapiProof.Store.N22Unique (RuntimeInv)

theorem fileEntries_wf : ∀ (n : Nat) (l : List Inode),
    ∀ f ∈ FvapiProof.Store.N26Sections.fileEntries n l, f.2.2 = f.2.1.size
  | _, [] => by simp [FvapiProof.Store.N26Sections.fileEntries]
  | n, a :: l => by
    intro f hf
    simp only [FvapiProof.Store.N26Sections.fileEntries, List.mem_cons] at hf
    rcases hf with rfl | hf
    · rfl
    · exact fileEntries_wf (n + 1) l f hf

/-- Every frozen part: its length within its byte list and `maxNumber` (a positive chunk size ≤
`maxNumber`, files whose recorded length is their byte count). -/
theorem dataTriples_parts (size : Nat) (hs : 0 < size) (hmax : size ≤ maxNumber)
    (fs : List (String × Bytes × Nat)) (hfs : ∀ f ∈ fs, f.2.2 = f.2.1.size) :
    ∀ x ∈ FvapiProof.Store.N26Data.dataTriples fs size,
      x.2.2.2 ≤ (listOf x.2.2.1).length ∧ x.2.2.2 ≤ maxNumber := by
  intro x hx
  simp only [FvapiProof.Store.N26Data.dataTriples, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨f, hf, c, hc, rfl⟩ := hx
  have hlen := hfs f hf
  rw [FvapiProof.Store.N26Data.chunks_eq] at hc
  split at hc
  · rename_i hcond
    simp only [List.mem_singleton] at hc
    subst hc
    rw [FvapiProof.Bytes.listOf_whole, ← FvapiProof.Bytes.size_toList]
    dsimp only
    rcases hcond with h0 | h0 <;> omega
  · simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨j, -, rfl⟩ := hc
    simp only [FvapiProof.Store.N26Data.chunkAt, listOf, List.length_drop,
      ← FvapiProof.Bytes.size_toList]
    constructor <;> omega

/-- The frozen data section over files whose recorded lengths are their byte counts: parts
aligned with items, each bounded. -/
theorem dataSection_ok (size : Nat) (hs : 0 < size) (hmax : size ≤ maxNumber)
    (files : Array (String × Bytes × Nat))
    (hfiles : ∀ f ∈ files.toList, f.2.2 = f.2.1.size) :
    PartsOK ⟨"data", (DevTransfer.dataSection files size).fst,
      (DevTransfer.dataSection files size).snd, 0⟩ := by
  right
  rw [FvapiProof.Store.N26Data.dataSection_eq]
  refine ⟨?_, ?_⟩
  · simp [FvapiProof.Store.N26Window.idxValues_length]
  · intro part hp
    simp only [List.mem_toArray, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact dataTriples_parts size hs hmax files.toList hfiles x hx

/-- Every frozen capture section: no parts outside `data`, and `PartsOK`. -/
theorem capture_parts (m : Option (ModelIO.MachineOf Persistence)) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (hs : 0 < size) (hmax : size ≤ maxNumber) :
    ∀ E ∈ ModelCapture.sections m acks accepted size,
      (E.name ≠ "data" → E.parts = #[]) ∧ PartsOK E := by
  cases m with
  | none =>
    rw [FvapiProof.Store.N26Sections.sections_none]
    intro E hE
    simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals first
      | exact ⟨fun _ => rfl, Or.inl rfl⟩
      | exact ⟨fun h => absurd rfl h, dataSection_ok size hs hmax #[] (by simp)⟩
  | some m =>
    rw [FvapiProof.Store.N26Sections.sections_some]
    unfold FvapiProof.Store.N26Sections.sectionsR
    intro E hE
    simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals first
      | exact ⟨fun _ => rfl, Or.inl rfl⟩
      | exact ⟨fun h => absurd rfl h, dataSection_ok size hs hmax _ (by
          simp only [Array.toList_append, List.mem_append]
          rintro f ((hf | hf) | hf) <;> exact fileEntries_wf _ _ f hf)⟩

/-- The frozen capture a lazy source stands for: the sections an eager start would build over it. -/
def captureOf (source : DevTransfer.ObsSource) (size : Nat) : Array DevTransfer.Section :=
  ModelCapture.sections (source.machine.map (·.map Tables.project)) source.acks source.accepted
    size

/-- A lazy source's premise: its machine's keyed image meets the runtime identities and its
region counts are that image's at the chunk size. -/
def SourceOK (source : DevTransfer.ObsSource) (size : Nat) : Prop :=
  ∀ mt, source.machine = some mt → RuntimeInv mt.persistence.core ∧
    (⟨source.live, source.stable, source.liveParts, source.stableParts⟩ : Regions) =
      regionsOf mt.persistence.core size

/-- B1 + B2 for a lazy source: its page of a captured section = the contract's page over that
frozen section. -/
theorem sourcePage_frozen (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (source : DevTransfer.ObsSource) (t : DevTransfer.Transfer) (hs : 0 < t.chunkBytes)
    (hmax : t.chunkBytes ≤ maxNumber) (hsrc : SourceOK source t.chunkBytes)
    (E : DevTransfer.Section) (hE : E ∈ captureOf source t.chunkBytes) (position limit : Nat) :
    sourcePage source t.id E.name t.chunkBytes E.items.size position limit =
      contractPage t E position limit := by
  obtain ⟨hnd, hparts⟩ := capture_parts _ source.acks source.accepted t.chunkBytes hs hmax E hE
  rw [← windowPage_frozen shape t E hparts position limit]
  unfold sourcePage
  dsimp only
  cases hm : source.machine with
  | none =>
    have hE' : E ∈ ModelCapture.sections none source.acks source.accepted t.chunkBytes := by
      simpa [captureOf, hm] using hE
    have hnone : E.parts = #[] := by
      rw [FvapiProof.Store.N26Sections.sections_none] at hE'
      simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hE'
      rcases hE' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      all_goals first
        | rfl
        | simp [FvapiProof.Store.N26Data.dataSection_eq, FvapiProof.Store.N26Data.dataTriples]
    rw [FvapiProof.Store.N26Assembly.sectionWindow_none source.acks source.accepted t.chunkBytes _ E
      hE' position, hnone]
    have hp : (if E.name == "data" then ObservePages.dataParts none t.chunkBytes
        ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ position
        (min (E.items.size - position) DevTransfer.pageItems) else []) = [] := by
      split <;> rfl
    rw [hp]
    simp
  | some mt =>
    obtain ⟨inv, hreg⟩ := hsrc mt hm
    have hE' : E ∈ ModelCapture.sections (some (mt.map Tables.project)) source.acks
        source.accepted t.chunkBytes := by
      simpa [captureOf, hm] using hE
    rw [hreg, FvapiProof.Store.N26Assembly.sectionWindow_some mt inv source.acks source.accepted
      t.chunkBytes E hE' position]
    by_cases hd : E.name = "data"
    · simp only [hd, beq_self_eq_true, ↓reduceIte]
      rw [FvapiProof.Store.N26Assembly.dataParts_some mt inv source.acks source.accepted
        t.chunkBytes E hE' hd position]
    · have hb : (E.name == "data") = false := by simpa using hd
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hnd hd]
      simp

/-! ## A lazy transfer -/

/-- The lazy form of an eager transfer over `source`: names + frontiers, totals, the source. -/
def lazyOf (e : DevTransfer.Transfer) (source : DevTransfer.ObsSource) : DevTransfer.Transfer :=
  { e with
    sections := e.sections.map fun sect => { sect with items := #[], parts := #[] }
    source := some source
    totals := e.sections.map (·.items.size) }

/-- A lazy transfer's completion check (frontiers against the recorded totals) = its eager
transfer's (frontiers against the items). -/
theorem delivered_lazyOf (e : DevTransfer.Transfer) (source : DevTransfer.ObsSource)
    (he : e.source = none) :
    DevTransfer.delivered (lazyOf e source) = DevTransfer.delivered e := by
  simp only [DevTransfer.delivered, lazyOf, he, Array.size_map, beq_self_eq_true, Bool.true_and]
  rw [Bool.eq_iff_iff, Array.all_eq_true, Array.all_eq_true]
  simp only [Array.size_zip, Array.size_map, Nat.min_self, Array.getElem_zip, Array.getElem_map]

/-! ## The shipped lazy page -/

open private Fvapi.Store.DevRuntime.lazyPage from Fvapi.Store.DevRuntime

/-- `lazyPage` = the source page, then the frontier advance (or the rc70 refusal). -/
theorem lazyPage_eq (st : DevRuntime.State) (t : DevTransfer.Transfer)
    (source : DevTransfer.ObsSource) (i : Nat) (sect : DevTransfer.Section) (position : Nat) :
    Fvapi.Store.DevRuntime.lazyPage st t source i sect position =
      match ObservePage.sourcePage source t.id sect.name t.chunkBytes (t.totals.getD i 0) position
          (min DevTransfer.pageBytes t.limit) with
      | none => .error (.capability "observation_limit")
      | some p =>
        let advanced := { sect with frontier := max sect.frontier (position + p.1) }
        .ok ⟨{ st with transfer := some { t with sections := t.sections.set! i advanced } },
          .value p.2.1 p.2.2⟩ := by
  unfold Fvapi.Store.DevRuntime.lazyPage
  cases ObservePage.sourcePage source t.id sect.name t.chunkBytes (t.totals.getD i 0) position
      (min DevTransfer.pageBytes t.limit) with
  | none => rfl
  | some p =>
    obtain ⟨count, reply, atts⟩ := p
    rfl

theorem lazyOf_name (e : DevTransfer.Transfer) (source : DevTransfer.ObsSource) (i : Nat)
    (hi : i < e.sections.size) : (lazyOf e source).sections[i]!.name = e.sections[i].name := by
  simp [lazyOf, getElem!_pos, hi]

theorem lazyOf_frontier (e : DevTransfer.Transfer) (source : DevTransfer.ObsSource) (i : Nat)
    (hi : i < e.sections.size) :
    (lazyOf e source).sections[i]!.frontier = e.sections[i].frontier := by
  simp [lazyOf, getElem!_pos, hi]

theorem lazyOf_total (e : DevTransfer.Transfer) (source : DevTransfer.ObsSource) (i : Nat)
    (hi : i < e.sections.size) : (lazyOf e source).totals.getD i 0 = e.sections[i].items.size := by
  simp [lazyOf, Array.getD_eq_getD_getElem?, hi]

/-- Section i's frontier set to `f`: the page handler's update of the held transfer. -/
def setFrontier (t : DevTransfer.Transfer) (i f : Nat) : DevTransfer.Transfer :=
  { t with sections := t.sections.set! i { t.sections[i]! with frontier := f } }

/-- The frontier update commutes with `lazyOf`: the held transfer stays the lazy form of the eager
transfer with that frontier set. -/
theorem lazyOf_set (e : DevTransfer.Transfer) (source : DevTransfer.ObsSource) (i f : Nat)
    (hi : i < e.sections.size) :
    setFrontier (lazyOf e source) i f = lazyOf (setFrontier e i f) source := by
  unfold setFrontier lazyOf
  dsimp only
  congr 1
  · apply Array.ext
    · simp
    · intro j h1 h2
      by_cases hij : i = j
      · subst hij
        simp_all
      · simp_all
  · apply Array.ext
    · simp
    · intro j h1 h2
      by_cases hij : i = j
      · subst hij
        simp_all
      · simp only [Array.set!_eq_setIfInBounds, Array.map_setIfInBounds,
          Array.getElem_setIfInBounds_ne h1 hij, Array.getElem_map]

/-! ## The held lazy transfer -/

/-- A held section agrees with a section of the frozen capture on all that a page reads (name,
items, parts); its frontier is the transfer's own delivery state. -/
def Captured (source : DevTransfer.ObsSource) (size : Nat) (E : DevTransfer.Section) : Prop :=
  ∃ C ∈ captureOf source size, C.name = E.name ∧ C.items = E.items ∧ C.parts = E.parts

/-- Every section of the eager transfer behind a lazy one is captured. -/
def AllCaptured (source : DevTransfer.ObsSource) (e : DevTransfer.Transfer) : Prop :=
  ∀ j (hj : j < e.sections.size), Captured source e.chunkBytes e.sections[j]

theorem allCaptured_start (source : DevTransfer.ObsSource) (e : DevTransfer.Transfer)
    (hcap : e.sections = captureOf source e.chunkBytes) : AllCaptured source e := by
  intro j hj
  refine ⟨e.sections[j], ?_, rfl, rfl, rfl⟩
  rw [← hcap]
  exact Array.getElem_mem hj

/-- A frontier update keeps every section's name, items + parts. -/
theorem setFrontier_fields (e : DevTransfer.Transfer) (i f j : Nat) (hj : j < e.sections.size)
    (hj' : j < (setFrontier e i f).sections.size) :
    (setFrontier e i f).sections[j].name = e.sections[j].name ∧
      (setFrontier e i f).sections[j].items = e.sections[j].items ∧
      (setFrontier e i f).sections[j].parts = e.sections[j].parts := by
  by_cases hij : i = j
  · subst hij
    simp_all [setFrontier]
  · have hget : (setFrontier e i f).sections[j] = e.sections[j] := by
      simp only [setFrontier, Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_ne hj hij]
    rw [hget]
    exact ⟨rfl, rfl, rfl⟩

theorem allCaptured_set (source : DevTransfer.ObsSource) (e : DevTransfer.Transfer) (i f : Nat)
    (h : AllCaptured source e) : AllCaptured source (setFrontier e i f) := by
  intro j hj
  have hj' : j < e.sections.size := by simpa [setFrontier] using hj
  obtain ⟨C, hC, hn, hi, hp⟩ := h j hj'
  obtain ⟨fn, fi, fp⟩ := setFrontier_fields e i f j hj' hj
  exact ⟨C, hC, hn.trans fn.symm, hi.trans fi.symm, hp.trans fp.symm⟩

/-- A page never reads the frontier. -/
theorem contractPage_frontier (t : DevTransfer.Transfer) (E : DevTransfer.Section)
    (f position limit : Nat) :
    contractPage t { E with frontier := f } position limit = contractPage t E position limit :=
  rfl

theorem contractPage_congr (t : DevTransfer.Transfer) {C E : DevTransfer.Section}
    (hn : C.name = E.name) (hi : C.items = E.items) (hp : C.parts = E.parts)
    (position limit : Nat) :
    contractPage t C position limit = contractPage t E position limit := by
  have hC : C = { E with frontier := C.frontier } := by
    cases C
    cases E
    simp_all
  rw [hC, contractPage_frontier]

/-- B1 + B2 for a captured section: its page from the frozen source = the contract's page. -/
theorem sourcePage_captured (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (source : DevTransfer.ObsSource) (t : DevTransfer.Transfer) (hs : 0 < t.chunkBytes)
    (hmax : t.chunkBytes ≤ maxNumber) (hsrc : SourceOK source t.chunkBytes)
    (E : DevTransfer.Section) (hE : Captured source t.chunkBytes E) (position limit : Nat) :
    sourcePage source t.id E.name t.chunkBytes E.items.size position limit =
      contractPage t E position limit := by
  obtain ⟨C, hC, hn, hi, hp⟩ := hE
  rw [← hn, ← hi, ← contractPage_congr t hn hi hp]
  exact sourcePage_frozen shape source t hs hmax hsrc C hC position limit

/-- A transfer's chunk size (E-A24b): positive, at most 65,536. -/
def ChunkOK (e : DevTransfer.Transfer) : Prop :=
  0 < e.chunkBytes ∧ e.chunkBytes ≤ DevTransfer.chunkBytes

theorem ChunkOK.wire {e : DevTransfer.Transfer} (h : ChunkOK e) : e.chunkBytes ≤ maxNumber :=
  Nat.le_trans h.2 (by decide)

/-- SW-N26b's held-transfer invariant: the lazy form of an eager transfer (no source of its own)
whose sections agree with its source's capture on all that a page reads, the source meeting
`SourceOK` at the transfer's chunk size. -/
def HeldLazy (t : DevTransfer.Transfer) : Prop :=
  ∃ e source, t = lazyOf e source ∧ e.source = none ∧ ChunkOK e ∧
    SourceOK source e.chunkBytes ∧ AllCaptured source e

/-- B1 + B2 for the shipped lazy page of a held lazy transfer: section i's page = the contract's
page over that section (`contractPage`), the held transfer staying the lazy form of the eager
transfer with section i's frontier advanced (`setFrontier`, which keeps `AllCaptured`:
`lazyPage_held`); no count fits = the rc70 refusal. -/
theorem lazyPage_lazyOf (shape : FvapiSpec.Store.Formats.Sha256Output32) (st : DevRuntime.State)
    (e : DevTransfer.Transfer) (source : DevTransfer.ObsSource) (hs : 0 < e.chunkBytes)
    (hmax : e.chunkBytes ≤ maxNumber) (hsrc : SourceOK source e.chunkBytes)
    (hcap : AllCaptured source e) (i : Nat) (hi : i < e.sections.size) (position : Nat) :
    Fvapi.Store.DevRuntime.lazyPage st (lazyOf e source) source i (lazyOf e source).sections[i]!
        position =
      match contractPage e e.sections[i] position (min DevTransfer.pageBytes e.limit) with
      | none => .error (.capability "observation_limit")
      | some p =>
        let f := max e.sections[i].frontier (position + p.1)
        .ok ⟨{ st with transfer := some (lazyOf (setFrontier e i f) source) },
          .value p.2.1 p.2.2⟩ := by
  have hpage : ObservePage.sourcePage source (lazyOf e source).id
      (lazyOf e source).sections[i]!.name (lazyOf e source).chunkBytes
      ((lazyOf e source).totals.getD i 0) position
      (min DevTransfer.pageBytes (lazyOf e source).limit) =
      contractPage e e.sections[i] position (min DevTransfer.pageBytes e.limit) := by
    rw [lazyOf_name e source i hi, lazyOf_total e source i hi]
    exact sourcePage_captured shape source e hs hmax hsrc e.sections[i] (hcap i hi) position _
  rw [lazyPage_eq, hpage]
  cases contractPage e e.sections[i] position (min DevTransfer.pageBytes e.limit) with
  | none => rfl
  | some p =>
    dsimp only
    rw [lazyOf_frontier e source i hi, ← lazyOf_set e source i _ hi]
    rfl

/-- The shipped lazy page keeps the held invariant: on a held lazy transfer, section i's reply is
the contract's page over its captured section (`lazyPage_lazyOf`) and the transfer held after it is
held again. -/
theorem lazyPage_held (shape : FvapiSpec.Store.Formats.Sha256Output32) (st : DevRuntime.State)
    (t : DevTransfer.Transfer) (source : DevTransfer.ObsSource) (ht : HeldLazy t)
    (hsrc : t.source = some source) (i : Nat) (hi : i < t.sections.size) (position : Nat)
    (r : DevRuntime.Response)
    (ran : Fvapi.Store.DevRuntime.lazyPage st t source i t.sections[i]! position = .ok r) :
    ∃ t', r.state.transfer = some t' ∧ HeldLazy t' := by
  obtain ⟨e, src, rfl, hnone, hchunk, hok, hcap⟩ := ht
  have hs : src = source := by simpa [lazyOf] using hsrc
  subst hs
  have hi' : i < e.sections.size := by simpa [lazyOf] using hi
  rw [lazyPage_lazyOf shape st e src hchunk.1 hchunk.wire hok hcap i hi' position] at ran
  cases hp : contractPage e e.sections[i] position (min DevTransfer.pageBytes e.limit) with
  | none =>
    rw [hp] at ran
    exact absurd ran (by simp)
  | some p =>
    rw [hp] at ran
    simp only [Except.ok.injEq] at ran
    subst ran
    exact ⟨_, rfl, setFrontier e i _, src, rfl, hnone, hchunk, hok, allCaptured_set src e i _ hcap⟩

end FvapiProof.Store.N26Lazy
